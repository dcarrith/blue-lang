//! Chia Consensus Security, Capability Hygiene, & Mempool-Cliff Linter for Blue (`blue lint`, Decision D13).

use blue_syntax::{BinOp, Expr, FnDecl, Item, ListItem, Module, Span, Stmt, TypeExpr};
use blue_types::condition_capability;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum LintSeverity {
    Warning,
    Info,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LintDiagnostic {
    pub code: &'static str,
    pub severity: LintSeverity,
    pub line: usize,
    pub col: usize,
    pub message: String,
    pub help: String,
}

/// Lint a parsed (or import-resolved) Blue `Module` for consensus security, capability least-privilege,
/// Kraft Depth-6 path cliffs, and redundant CLVM opcodes.
pub fn lint_module(module: &Module) -> Vec<LintDiagnostic> {
    let mut diags = Vec::new();

    // Build function map for transitive capability/call reachability
    let mut fn_map: BTreeMap<String, &FnDecl> = BTreeMap::new();
    for item in &module.items {
        if let Item::Fn(f) = item {
            fn_map.insert(f.name.clone(), f);
        }
    }

    // Compute transitive actual `needs` capabilities used per function
    let mut direct_caps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut call_graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (name, f) in &fn_map {
        let mut caps = BTreeSet::new();
        let mut callees = BTreeSet::new();
        scan_stmts_caps_and_calls(&f.body, &mut caps, &mut callees, &mut diags);
        direct_caps.insert(name.clone(), caps);
        call_graph.insert(name.clone(), callees);
    }

    let mut changed = true;
    while changed {
        changed = false;
        let names: Vec<String> = fn_map.keys().cloned().collect();
        for n in names {
            for callee in call_graph[&n].clone() {
                if let Some(cc) = direct_caps.get(&callee).cloned() {
                    let entry = direct_caps.entry(n.clone()).or_default();
                    for cap in cc {
                        if entry.insert(cap) {
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    for item in &module.items {
        if let Item::Fn(f) = item {
            // BLUE-L001: Over-declared capability in `needs { ... }` (Least-Authority violation)
            if let Some(used_caps) = direct_caps.get(&f.name) {
                for declared in &f.needs {
                    if !used_caps.contains(declared) {
                        diags.push(LintDiagnostic {
                            code: "BLUE-L001",
                            severity: LintSeverity::Warning,
                            line: f.span.line,
                            col: f.span.col,
                            message: format!(
                                "function '{}' declares unused capability '{}' in `needs`",
                                f.name, declared
                            ),
                            help: format!(
                                "remove '{}' from `needs {{ ... }}` to enforce strict least-authority",
                                declared
                            ),
                        });
                    }
                }
            }

            // BLUE-L003: Unanchored `AggSigUnsafe` (opcode 49) without `Coin.Assert*` or `Sig.AggSigMe`
            if f.is_puzzle {
                if let Some(used_caps) = direct_caps.get(&f.name) {
                    let uses_unsafe_sig = stmts_use_struct(&f.body, "AggSigUnsafe");
                    let has_coin_anchor = used_caps
                        .iter()
                        .any(|c| c.starts_with("Coin.Assert") || c == "Sig.AggSigMe");
                    if uses_unsafe_sig && !has_coin_anchor {
                        diags.push(LintDiagnostic {
                            code: "BLUE-L003",
                            severity: LintSeverity::Warning,
                            line: f.span.line,
                            col: f.span.col,
                            message: format!(
                                "puzzle '{}' emits `AggSigUnsafe` without any coin/puzzle replay anchor",
                                f.name
                            ),
                            help: "prefer `AggSigMe` or anchor the signed message to `AssertMyCoinId` / `GENESIS_CHALLENGE`".into(),
                        });
                    }
                }
            }

            // BLUE-L005: Kraft Depth-6 64-binding 1-byte path cliff check
            let total_locals = f.params.len() + count_let_bindings(&f.body);
            if total_locals > 64 {
                diags.push(LintDiagnostic {
                    code: "BLUE-L005",
                    severity: LintSeverity::Warning,
                    line: f.span.line,
                    col: f.span.col,
                    message: format!(
                        "function '{}' has {} bindings (> 64 Kraft Depth-6 1-byte tree slots)",
                        f.name, total_locals
                    ),
                    help: "split cold branches into a helper function so hot variables stay within 1-byte CLVM paths (<= 127)".into(),
                });
            }

            // BLUE-L004: Advisory note when a top-level puzzle iterates over an uncurried solution `List<T>` without `#[max_cost(N)]`
            if f.is_puzzle && f.max_cost.is_none() {
                let sol_lists: BTreeSet<&str> = f
                    .params
                    .iter()
                    .filter(|p| !p.is_curried && matches!(p.ty, TypeExpr::List(_)))
                    .map(|p| p.name.as_str())
                    .collect();
                if !sol_lists.is_empty() && stmts_loop_over_any(&f.body, &sol_lists) {
                    diags.push(LintDiagnostic {
                        code: "BLUE-L004",
                        severity: LintSeverity::Info,
                        line: f.span.line,
                        col: f.span.col,
                        message: format!(
                            "puzzle '{}' loops over solution-supplied list parameter without explicit `#[max_cost(N)]`",
                            f.name
                        ),
                        help: "add `#[max_cost(50_000_000)]` if spend cost must be bounded against mempool griefing".into(),
                    });
                }
            }
        }
    }

    diags
}

fn count_let_bindings(stmts: &[Stmt]) -> usize {
    stmts
        .iter()
        .map(|s| match s {
            Stmt::Let { .. } => 1,
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                count_let_bindings(then_branch)
                    + else_branch
                        .as_ref()
                        .map(|b| count_let_bindings(b))
                        .unwrap_or(0)
            }
            _ => 0,
        })
        .sum()
}

fn stmts_use_struct(stmts: &[Stmt], target: &str) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { value: e, .. }
        | Stmt::Emit { condition: e, .. }
        | Stmt::Assert { cond: e, .. }
        | Stmt::Return { value: Some(e), .. }
        | Stmt::Expr(e) => expr_uses_struct(e, target),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            expr_uses_struct(cond, target)
                || stmts_use_struct(then_branch, target)
                || else_branch
                    .as_ref()
                    .is_some_and(|eb| stmts_use_struct(eb, target))
        }
        _ => false,
    })
}

fn expr_uses_struct(expr: &Expr, target: &str) -> bool {
    match expr {
        Expr::StructInit { name, fields } => {
            name == target || fields.iter().any(|(_, v)| expr_uses_struct(v, target))
        }
        Expr::ListLit(items) => items.iter().any(|i| match i {
            ListItem::Elem(e) | ListItem::Spread(e) => expr_uses_struct(e, target),
        }),
        Expr::Call { args, .. } | Expr::Tuple(args) => {
            args.iter().any(|a| expr_uses_struct(a, target))
        }
        Expr::Binary { left, right, .. } => {
            expr_uses_struct(left, target) || expr_uses_struct(right, target)
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_uses_struct(cond, target)
                || expr_uses_struct(then_expr, target)
                || expr_uses_struct(else_expr, target)
        }
        _ => false,
    }
}

fn stmts_loop_over_any(stmts: &[Stmt], vars: &BTreeSet<&str>) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { value: e, .. } | Stmt::Return { value: Some(e), .. } | Stmt::Expr(e) => {
            expr_loops_over_any(e, vars)
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            stmts_loop_over_any(then_branch, vars)
                || else_branch
                    .as_ref()
                    .is_some_and(|eb| stmts_loop_over_any(eb, vars))
        }
        _ => false,
    })
}

fn expr_loops_over_any(expr: &Expr, vars: &BTreeSet<&str>) -> bool {
    match expr {
        Expr::ForFold { list_expr, .. } | Expr::ForMap { list_expr, .. } => {
            matches!(list_expr.as_ref(), Expr::Ident(id) if vars.contains(id.as_str()))
        }
        _ => false,
    }
}

fn scan_stmts_caps_and_calls(
    stmts: &[Stmt],
    caps: &mut BTreeSet<String>,
    callees: &mut BTreeSet<String>,
    diags: &mut Vec<LintDiagnostic>,
) {
    for s in stmts {
        match s {
            Stmt::Let { value, span, .. } => {
                scan_expr_caps_and_calls(value, *span, caps, callees, diags);
            }
            Stmt::Emit {
                condition, span, ..
            } => {
                scan_expr_caps_and_calls(condition, *span, caps, callees, diags);
            }
            Stmt::Consume {
                action, args, span, ..
            } => {
                match action.as_str() {
                    "advance" | "pay_all" | "pay_change" => {
                        caps.insert("Ledger.CreateCoin".into());
                    }
                    "melt" | "run_tail" => {
                        caps.insert("Ledger.CreateCoin".into());
                        caps.insert("Cat.RunTail".into());
                    }
                    _ => {}
                }
                for a in args {
                    scan_expr_caps_and_calls(a, *span, caps, callees, diags);
                }
            }
            Stmt::Assert { cond, span, .. } => {
                scan_expr_caps_and_calls(cond, *span, caps, callees, diags);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                span,
            } => {
                scan_expr_caps_and_calls(cond, *span, caps, callees, diags);
                scan_stmts_caps_and_calls(then_branch, caps, callees, diags);
                if let Some(eb) = else_branch {
                    scan_stmts_caps_and_calls(eb, caps, callees, diags);
                }
            }
            Stmt::Return {
                value: Some(v),
                span,
            } => {
                scan_expr_caps_and_calls(v, *span, caps, callees, diags);
            }
            Stmt::Expr(e) => {
                scan_expr_caps_and_calls(e, Span::default(), caps, callees, diags);
            }
            _ => {}
        }
    }
}

fn scan_expr_caps_and_calls(
    expr: &Expr,
    span: Span,
    caps: &mut BTreeSet<String>,
    callees: &mut BTreeSet<String>,
    diags: &mut Vec<LintDiagnostic>,
) {
    match expr {
        Expr::StructInit { name, fields } => {
            if let Some(c) = condition_capability(name) {
                caps.insert(c.to_string());
            }
            if name == "RunTailCondition" {
                caps.insert("Ledger.CreateCoin".into());
                caps.insert("Cat.RunTail".into());
            }
            for (_, v) in fields {
                scan_expr_caps_and_calls(v, span, caps, callees, diags);
            }
        }
        Expr::Call { callee, args } => {
            callees.insert(callee.clone());
            for a in args {
                scan_expr_caps_and_calls(a, span, caps, callees, diags);
            }
        }
        Expr::Invoke { callee, args } => {
            if let Expr::Ident(id) = callee.as_ref() {
                callees.insert(id.clone());
            }
            scan_expr_caps_and_calls(callee, span, caps, callees, diags);
            for i in args {
                match i {
                    ListItem::Elem(e) | ListItem::Spread(e) => {
                        scan_expr_caps_and_calls(e, span, caps, callees, diags);
                    }
                }
            }
        }
        Expr::Binary { op, left, right } => {
            // BLUE-L007: Comparing against boolean literal `x == true` / `x == false`
            if matches!(op, BinOp::Eq | BinOp::Ne)
                && (matches!(left.as_ref(), Expr::Bool(_))
                    || matches!(right.as_ref(), Expr::Bool(_)))
            {
                diags.push(LintDiagnostic {
                    code: "BLUE-L007",
                    severity: LintSeverity::Warning,
                    line: span.line,
                    col: span.col,
                    message: "redundant comparison against boolean literal (`== true` / `== false`)".into(),
                    help: "use `cond` or `!cond` directly to save an on-chain `(= ...)` opcode (5 bytes)".into(),
                });
            }
            scan_expr_caps_and_calls(left, span, caps, callees, diags);
            scan_expr_caps_and_calls(right, span, caps, callees, diags);
        }
        Expr::Unary { expr: i, .. }
        | Expr::Field { base: i, .. }
        | Expr::IsType { expr: i, .. }
        | Expr::Cast { expr: i, .. } => {
            scan_expr_caps_and_calls(i, span, caps, callees, diags);
        }
        Expr::Index { base, index } => {
            scan_expr_caps_and_calls(base, span, caps, callees, diags);
            scan_expr_caps_and_calls(index, span, caps, callees, diags);
        }
        Expr::Slice { base, start, end } => {
            scan_expr_caps_and_calls(base, span, caps, callees, diags);
            if let Some(st) = start {
                scan_expr_caps_and_calls(st, span, caps, callees, diags);
            }
            if let Some(en) = end {
                scan_expr_caps_and_calls(en, span, caps, callees, diags);
            }
        }
        Expr::ListLit(items) => {
            for i in items {
                match i {
                    ListItem::Elem(e) | ListItem::Spread(e) => {
                        scan_expr_caps_and_calls(e, span, caps, callees, diags);
                    }
                }
            }
        }
        Expr::Tuple(elems) => {
            for e in elems {
                scan_expr_caps_and_calls(e, span, caps, callees, diags);
            }
        }
        Expr::Block { stmts, expr: tail } => {
            scan_stmts_caps_and_calls(stmts, caps, callees, diags);
            scan_expr_caps_and_calls(tail, span, caps, callees, diags);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_caps_and_calls(cond, span, caps, callees, diags);
            scan_expr_caps_and_calls(then_expr, span, caps, callees, diags);
            scan_expr_caps_and_calls(else_expr, span, caps, callees, diags);
        }
        Expr::ForFold {
            list_expr,
            init_expr,
            body_stmts,
            result_expr,
            ..
        } => {
            scan_expr_caps_and_calls(list_expr, span, caps, callees, diags);
            scan_expr_caps_and_calls(init_expr, span, caps, callees, diags);
            scan_stmts_caps_and_calls(body_stmts, caps, callees, diags);
            scan_expr_caps_and_calls(result_expr, span, caps, callees, diags);
        }
        Expr::ForMap {
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
            ..
        } => {
            scan_expr_caps_and_calls(list_expr, span, caps, callees, diags);
            if let Some(fc) = filter_cond {
                scan_expr_caps_and_calls(fc, span, caps, callees, diags);
            }
            scan_stmts_caps_and_calls(body_stmts, caps, callees, diags);
            scan_expr_caps_and_calls(result_expr, span, caps, callees, diags);
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blue_syntax::Parser;

    #[test]
    fn test_linter_catches_overdeclared_capability_and_unanchored_unsafe_sig() {
        let src = r#"
            #[puzzle]
            export fn risky_puzzle(pk: PublicKey, msg: Bytes32)
              needs { Sig.AggSigUnsafe, Ledger.CreateCoin } {
                emit AggSigUnsafe { public_key: pk, message: msg };
            }
        "#;
        let ast = Parser::parse_source(src).unwrap();
        let diags = lint_module(&ast);
        assert!(diags.iter().any(|d| d.code == "BLUE-L001"));
        assert!(diags.iter().any(|d| d.code == "BLUE-L003"));
    }
}
