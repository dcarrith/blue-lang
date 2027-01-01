//! Generic AST walkers shared by the compiler, type checker and tooling:
//! pre-order visitors, post-order rewriters, and scope-aware free-variable analysis.

use crate::ast::{Expr, ListItem, Stmt};
use std::collections::BTreeSet;

/// Collect identifiers referenced in `expr` that are not bound by `bound`.
pub fn free_vars_expr(expr: &Expr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Int(_)
        | Expr::BigInt { .. }
        | Expr::Bytes(_)
        | Expr::Str(_)
        | Expr::Bool(_)
        | Expr::Nil => {}
        Expr::Ident(name) => {
            if !bound.contains(name) {
                out.insert(name.clone());
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::Field { base: inner, .. }
        | Expr::IsType { expr: inner, .. }
        | Expr::Cast { expr: inner, .. } => free_vars_expr(inner, bound, out),
        Expr::Binary { left, right, .. } => {
            free_vars_expr(left, bound, out);
            free_vars_expr(right, bound, out);
        }
        Expr::Index { base, index } => {
            free_vars_expr(base, bound, out);
            free_vars_expr(index, bound, out);
        }
        Expr::Slice { base, start, end } => {
            free_vars_expr(base, bound, out);
            if let Some(s) = start {
                free_vars_expr(s, bound, out);
            }
            if let Some(e) = end {
                free_vars_expr(e, bound, out);
            }
        }
        Expr::Call { callee, args } => {
            // A call through a local closure variable references that variable.
            if !bound.contains(callee) {
                out.insert(callee.clone());
            }
            for a in args {
                free_vars_expr(a, bound, out);
            }
        }
        Expr::Invoke { callee, args } => {
            free_vars_expr(callee, bound, out);
            for it in args {
                match it {
                    ListItem::Elem(e) | ListItem::Spread(e) => free_vars_expr(e, bound, out),
                }
            }
        }
        Expr::StructInit { fields, .. } => {
            for (_, v) in fields {
                free_vars_expr(v, bound, out);
            }
        }
        Expr::ListLit(items) => {
            for it in items {
                match it {
                    ListItem::Elem(e) | ListItem::Spread(e) => free_vars_expr(e, bound, out),
                }
            }
        }
        Expr::Tuple(elems) => {
            for e in elems {
                free_vars_expr(e, bound, out);
            }
        }
        Expr::Block { stmts, expr: tail } => {
            let mut inner = bound.clone();
            free_vars_stmts(stmts, &mut inner, out);
            free_vars_expr(tail, &inner, out);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            free_vars_expr(cond, bound, out);
            free_vars_expr(then_expr, bound, out);
            free_vars_expr(else_expr, bound, out);
        }
        Expr::Lambda { params, body, .. } => {
            let mut inner = bound.clone();
            for p in params {
                inner.insert(p.name.clone());
            }
            free_vars_expr(body, &inner, out);
        }
        Expr::ForFold {
            item_var,
            list_expr,
            acc_var,
            init_expr,
            body_stmts,
            result_expr,
        } => {
            free_vars_expr(list_expr, bound, out);
            free_vars_expr(init_expr, bound, out);
            let mut inner = bound.clone();
            inner.insert(item_var.clone());
            inner.insert(acc_var.clone());
            free_vars_stmts(body_stmts, &mut inner, out);
            free_vars_expr(result_expr, &inner, out);
        }
        Expr::ForMap {
            item_var,
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
        } => {
            free_vars_expr(list_expr, bound, out);
            let mut inner = bound.clone();
            inner.insert(item_var.clone());
            if let Some(fc) = filter_cond {
                free_vars_expr(fc, &inner, out);
            }
            free_vars_stmts(body_stmts, &mut inner, out);
            free_vars_expr(result_expr, &inner, out);
        }
    }
}

/// Free variables of a statement list; `bound` grows with each `let`.
pub fn free_vars_stmts(stmts: &[Stmt], bound: &mut BTreeSet<String>, out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                free_vars_expr(value, bound, out);
                bound.insert(name.clone());
            }
            Stmt::LetStructDestructure {
                bindings, value, ..
            } => {
                free_vars_expr(value, bound, out);
                for (_, alias) in bindings {
                    bound.insert(alias.clone());
                }
            }
            Stmt::Prove { expr: e, .. }
            | Stmt::Emit { condition: e, .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return { value: Some(e), .. } => free_vars_expr(e, bound, out),
            Stmt::Return { value: None, .. } | Stmt::Fail { .. } => {}
            Stmt::Consume { token, args, .. } => {
                if !bound.contains(token) {
                    out.insert(token.clone());
                }
                for a in args {
                    free_vars_expr(a, bound, out);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                free_vars_expr(cond, bound, out);
                free_vars_stmts(then_branch, &mut bound.clone(), out);
                if let Some(eb) = else_branch {
                    free_vars_stmts(eb, &mut bound.clone(), out);
                }
            }
        }
    }
}

/// Pre-order visit of every sub-expression (statements inside blocks included).
pub fn visit_expr(expr: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(expr);
    match expr {
        Expr::Unary { expr: inner, .. }
        | Expr::Field { base: inner, .. }
        | Expr::IsType { expr: inner, .. }
        | Expr::Cast { expr: inner, .. } => visit_expr(inner, f),
        Expr::Binary { left, right, .. } => {
            visit_expr(left, f);
            visit_expr(right, f);
        }
        Expr::Index { base, index } => {
            visit_expr(base, f);
            visit_expr(index, f);
        }
        Expr::Slice { base, start, end } => {
            visit_expr(base, f);
            if let Some(s) = start {
                visit_expr(s, f);
            }
            if let Some(e) = end {
                visit_expr(e, f);
            }
        }
        Expr::Call { args, .. } | Expr::Tuple(args) => {
            for a in args {
                visit_expr(a, f);
            }
        }
        Expr::Invoke { callee, args } => {
            visit_expr(callee, f);
            for it in args {
                match it {
                    ListItem::Elem(e) | ListItem::Spread(e) => visit_expr(e, f),
                }
            }
        }
        Expr::ListLit(items) => {
            for it in items {
                match it {
                    ListItem::Elem(e) | ListItem::Spread(e) => visit_expr(e, f),
                }
            }
        }
        Expr::StructInit { fields, .. } => {
            for (_, v) in fields {
                visit_expr(v, f);
            }
        }
        Expr::Block { stmts, expr: tail } => {
            visit_stmts(stmts, f);
            visit_expr(tail, f);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            visit_expr(cond, f);
            visit_expr(then_expr, f);
            visit_expr(else_expr, f);
        }
        Expr::Lambda { body, .. } => visit_expr(body, f),
        Expr::ForFold {
            list_expr,
            init_expr,
            body_stmts,
            result_expr,
            ..
        } => {
            visit_expr(list_expr, f);
            visit_expr(init_expr, f);
            visit_stmts(body_stmts, f);
            visit_expr(result_expr, f);
        }
        Expr::ForMap {
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
            ..
        } => {
            visit_expr(list_expr, f);
            if let Some(fc) = filter_cond {
                visit_expr(fc, f);
            }
            visit_stmts(body_stmts, f);
            visit_expr(result_expr, f);
        }
        _ => {}
    }
}

pub fn visit_stmts(stmts: &[Stmt], f: &mut dyn FnMut(&Expr)) {
    for s in stmts {
        match s {
            Stmt::Let { value: e, .. }
            | Stmt::LetStructDestructure { value: e, .. }
            | Stmt::Prove { expr: e, .. }
            | Stmt::Emit { condition: e, .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return { value: Some(e), .. } => visit_expr(e, f),
            Stmt::Consume { args, .. } => {
                for a in args {
                    visit_expr(a, f);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                visit_expr(cond, f);
                visit_stmts(then_branch, f);
                if let Some(eb) = else_branch {
                    visit_stmts(eb, f);
                }
            }
            _ => {}
        }
    }
}

/// Post-order mutable rewrite of every sub-expression.
pub fn rewrite_expr(expr: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
    match expr {
        Expr::Unary { expr: inner, .. }
        | Expr::Field { base: inner, .. }
        | Expr::IsType { expr: inner, .. }
        | Expr::Cast { expr: inner, .. } => rewrite_expr(inner, f),
        Expr::Binary { left, right, .. } => {
            rewrite_expr(left, f);
            rewrite_expr(right, f);
        }
        Expr::Index { base, index } => {
            rewrite_expr(base, f);
            rewrite_expr(index, f);
        }
        Expr::Slice { base, start, end } => {
            rewrite_expr(base, f);
            if let Some(s) = start {
                rewrite_expr(s, f);
            }
            if let Some(e) = end {
                rewrite_expr(e, f);
            }
        }
        Expr::Call { args, .. } | Expr::Tuple(args) => {
            for a in args {
                rewrite_expr(a, f);
            }
        }
        Expr::Invoke { callee, args } => {
            rewrite_expr(callee, f);
            for it in args {
                match it {
                    ListItem::Elem(e) | ListItem::Spread(e) => rewrite_expr(e, f),
                }
            }
        }
        Expr::ListLit(items) => {
            for it in items {
                match it {
                    ListItem::Elem(e) | ListItem::Spread(e) => rewrite_expr(e, f),
                }
            }
        }
        Expr::StructInit { fields, .. } => {
            for (_, v) in fields {
                rewrite_expr(v, f);
            }
        }
        Expr::Block { stmts, expr: tail } => {
            rewrite_stmts(stmts, f);
            rewrite_expr(tail, f);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            rewrite_expr(cond, f);
            rewrite_expr(then_expr, f);
            rewrite_expr(else_expr, f);
        }
        Expr::Lambda { body, .. } => rewrite_expr(body, f),
        Expr::ForFold {
            list_expr,
            init_expr,
            body_stmts,
            result_expr,
            ..
        } => {
            rewrite_expr(list_expr, f);
            rewrite_expr(init_expr, f);
            rewrite_stmts(body_stmts, f);
            rewrite_expr(result_expr, f);
        }
        Expr::ForMap {
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
            ..
        } => {
            rewrite_expr(list_expr, f);
            if let Some(fc) = filter_cond {
                rewrite_expr(fc, f);
            }
            rewrite_stmts(body_stmts, f);
            rewrite_expr(result_expr, f);
        }
        _ => {}
    }
    f(expr);
}

pub fn rewrite_stmts(stmts: &mut [Stmt], f: &mut dyn FnMut(&mut Expr)) {
    for s in stmts.iter_mut() {
        match s {
            Stmt::Let { value: e, .. }
            | Stmt::LetStructDestructure { value: e, .. }
            | Stmt::Prove { expr: e, .. }
            | Stmt::Emit { condition: e, .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return { value: Some(e), .. } => rewrite_expr(e, f),
            Stmt::Consume { args, .. } => {
                for a in args.iter_mut() {
                    rewrite_expr(a, f);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                rewrite_expr(cond, f);
                rewrite_stmts(then_branch, f);
                if let Some(eb) = else_branch {
                    rewrite_stmts(eb, f);
                }
            }
            _ => {}
        }
    }
}

