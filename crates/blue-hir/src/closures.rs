//! Closure support: free-variable analysis, linear-capture checks, and direct-call inlining
//! of `let`-bound lambdas (`let f = fn(x: Int) => x + k; f(1)` becomes a block expression).

use blue_syntax::walk::{free_vars_expr, rewrite_stmts, visit_expr, visit_stmts};
use blue_syntax::{Expr, Param, Stmt};
use std::collections::BTreeSet;



/// Outer variables a lambda captures: its free variables that are bound in `locals`.
pub fn lambda_captures(params: &[Param], body: &Expr, locals: &BTreeSet<String>) -> Vec<String> {
    let mut bound = BTreeSet::new();
    for p in params {
        bound.insert(p.name.clone());
    }
    let mut free = BTreeSet::new();
    free_vars_expr(body, &bound, &mut free);
    free.into_iter().filter(|n| locals.contains(n)).collect()
}

/// Does any statement (recursively) introduce a binding for a name in `names`?
fn stmts_bind_any(stmts: &[Stmt], names: &BTreeSet<String>) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { name, value, .. } => names.contains(name) || expr_binds_any(value, names),
        Stmt::LetStructDestructure {
            bindings, value, ..
        } => {
            bindings.iter().any(|(_, alias)| names.contains(alias)) || expr_binds_any(value, names)
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            expr_binds_any(cond, names)
                || stmts_bind_any(then_branch, names)
                || else_branch.as_ref().is_some_and(|eb| stmts_bind_any(eb, names))
        }
        Stmt::Prove { expr: e, .. }
        | Stmt::Emit { condition: e, .. }
        | Stmt::Assert { cond: e, .. }
        | Stmt::Expr(e)
        | Stmt::Return { value: Some(e), .. } => expr_binds_any(e, names),
        Stmt::Consume { args, .. } => args.iter().any(|a| expr_binds_any(a, names)),
        _ => false,
    })
}

fn expr_binds_any(expr: &Expr, names: &BTreeSet<String>) -> bool {
    let mut found = false;
    visit_expr(expr, &mut |e| match e {
        Expr::Block { stmts, .. } => found |= stmts_bind_any(stmts, names),
        Expr::Lambda { params, .. } => found |= params.iter().any(|p| names.contains(&p.name)),
        Expr::ForFold {
            item_var, acc_var, ..
        } => found |= names.contains(item_var) || names.contains(acc_var),
        Expr::ForMap { item_var, .. } => found |= names.contains(item_var),
        _ => {}
    });
    found
}

/// Count how `name` is used after its `let`: `(direct calls with matching arity, other uses)`.
fn classify_uses(stmts: &[Stmt], name: &str, arity: usize) -> (usize, usize) {
    let mut calls = 0usize;
    let mut other = 0usize;
    visit_stmts(stmts, &mut |e| match e {
        Expr::Call { callee, args } if callee == name => {
            if args.len() == arity {
                calls += 1;
            } else {
                other += 1;
            }
        }
        Expr::Ident(id) if id == name => other += 1,
        _ => {}
    });
    for s in stmts {
        if let Stmt::Consume { token, .. } = s {
            if token == name {
                other += 1;
            }
        }
    }
    (calls, other)
}

/// Inline `let f = fn(..) => body;` when every later use of `f` is a direct call.
/// Each call becomes `{ let __lam_a0 = arg0; ...; let p0 = __lam_a0; ...; body }`, so
/// arguments are evaluated before parameters shadow anything.
pub fn inline_direct_lambda_calls(stmts: &mut Vec<Stmt>, counter: &mut usize) {
    // Recurse into nested statement lists and expressions first.
    for s in stmts.iter_mut() {
        if let Stmt::If {
            then_branch,
            else_branch,
            ..
        } = s
        {
            inline_direct_lambda_calls(then_branch, counter);
            if let Some(eb) = else_branch {
                inline_direct_lambda_calls(eb, counter);
            }
        }
    }
    rewrite_stmts(stmts, &mut |e| {
        if let Expr::Block { stmts: inner, .. } = e {
            inline_direct_lambda_calls(inner, counter);
        }
    });

    let mut i = 0;
    while i < stmts.len() {
        let candidate = match &stmts[i] {
            Stmt::Let {
                name,
                value: Expr::Lambda { params, body, .. },
                ..
            } if params.iter().all(|p| !p.is_rest_spread) => {
                Some((name.clone(), params.clone(), (**body).clone()))
            }
            _ => None,
        };
        let Some((fname, params, body)) = candidate else {
            i += 1;
            continue;
        };
        let rest = &stmts[i + 1..];
        let (calls, other) = classify_uses(rest, &fname, params.len());
        let mut guarded: BTreeSet<String> = BTreeSet::new();
        let mut bound: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
        free_vars_expr(&body, &bound, &mut guarded);
        guarded.insert(fname.clone());
        bound.clear();
        if other > 0 || stmts_bind_any(rest, &guarded) {
            i += 1;
            continue;
        }
        if calls > 0 {
            let tail = &mut stmts[i + 1..];
            rewrite_stmts(tail, &mut |e| {
                if let Expr::Call { callee, args } = e {
                    if *callee == fname && args.len() == params.len() {
                        *counter += 1;
                        let id = *counter;
                        let mut block_stmts = Vec::with_capacity(params.len() * 2);
                        for (k, a) in args.iter().enumerate() {
                            block_stmts.push(Stmt::Let {
                                name: format!("__lam{id}_a{k}"),
                                ty: None,
                                value: a.clone(),
                                span: Default::default(),
                            });
                        }
                        for (k, p) in params.iter().enumerate() {
                            block_stmts.push(Stmt::Let {
                                name: p.name.clone(),
                                ty: Some(p.ty.clone()),
                                value: Expr::Ident(format!("__lam{id}_a{k}")),
                                span: Default::default(),
                            });
                        }
                        *e = Expr::Block {
                            stmts: block_stmts,
                            expr: Box::new(body.clone()),
                        };
                    }
                }
            });
        }
        stmts.remove(i);
    }
}
