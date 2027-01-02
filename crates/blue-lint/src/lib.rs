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
/// Kraft Depth-6 path cliffs, and redundant CLVM opcodes (plus PQC hygiene when `#![pqc_strict]` is set).
pub fn lint_module(module: &Module) -> Vec<LintDiagnostic> {
    lint_module_with_options(module, None, module.is_pqc_strict)
}

/// Lint a module while restricting reported per-function diagnostics to `only_fns` when imported
/// helper items have been merged for transitive capability/constant resolution.
pub fn lint_module_scoped(
    module: &Module,
    only_fns: Option<&BTreeSet<String>>,
) -> Vec<LintDiagnostic> {
    lint_module_with_options(module, only_fns, module.is_pqc_strict)
}

/// Lint a module with optional function scoping and opt-in post-quantum hygiene (`--pqc` or `#![pqc_strict]`).
pub fn lint_module_with_options(
    module: &Module,
    only_fns: Option<&BTreeSet<String>>,
    pqc_mode: bool,
) -> Vec<LintDiagnostic> {
    let enforce_pqc = pqc_mode || module.is_pqc_strict;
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
        let mut sink = Vec::new();
        let out_diags = if only_fns.is_none_or(|set| set.contains(name.as_str())) {
            &mut diags
        } else {
            &mut sink
        };
        scan_stmts_caps_and_calls(&f.body, &mut caps, &mut callees, out_diags);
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
            if only_fns.is_some_and(|set| !set.contains(&f.name)) {
                continue;
            }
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

            // BLUE-V001: Unverified dynamic division/modulo or negative slice in non-`#[total]` functions
            let is_total_fn = (module.is_total || f.is_total) && !f.is_partial;
            if !is_total_fn && !f.is_spec {
                let mut non_zero_consts: BTreeSet<String> = BTreeSet::new();
                non_zero_consts.insert("BPS_DENOMINATOR".into());
                for it2 in &module.items {
                    if let Item::Const(cd) = it2 {
                        if matches!(cd.value, Expr::Int(v) if v != 0) {
                            non_zero_consts.insert(cd.name.clone());
                        }
                    }
                }
                for req in &f.requires {
                    collect_nonzero_guards(req, &mut non_zero_consts);
                }
                scan_unverified_trap_ops(&f.name, &f.body, f.span, &non_zero_consts, &mut diags);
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

            // BLUE-S001: Variable-length `Bytes + Bytes` concatenation inside flat `sha256` / `keccak256`
            if f.is_puzzle {
                let any_curry = f.params.iter().any(|p| p.is_curried);
                let mut var_len_sol_bytes: BTreeSet<String> = f
                    .params
                    .iter()
                    .filter(|p| !(any_curry && p.is_curried))
                    .filter(|p| {
                        matches!(
                            &p.ty,
                            TypeExpr::Named(n) if n == "Bytes" || n == "String"
                        )
                    })
                    .map(|p| p.name.clone())
                    .collect();
                for req in &f.requires {
                    remove_length_guarded_vars(req, &mut var_len_sol_bytes);
                }
                for st in &f.body {
                    if let Stmt::Assert { cond, .. } = st {
                        remove_length_guarded_vars(cond, &mut var_len_sol_bytes);
                    }
                }
                if !var_len_sol_bytes.is_empty() {
                    scan_ambiguous_hash_concat(&f.name, &f.body, f.span, &var_len_sol_bytes, &mut diags);
                }
            }

            // BLUE-PQC001..003: Opt-in Post-Quantum Hygiene (`blue lint --pqc` or `#![pqc_strict]`)
            if enforce_pqc && f.is_puzzle {
                scan_pqc_hygiene_for_puzzle(
                    f,
                    &fn_map,
                    &call_graph,
                    direct_caps.get(&f.name),
                    &mut diags,
                );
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
            Stmt::LetStructDestructure { bindings, .. } => bindings.len(),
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
        | Stmt::LetStructDestructure { value: e, .. }
        | Stmt::Prove { expr: e, .. }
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
            Stmt::Let { value, span, .. }
            | Stmt::LetStructDestructure { value, span, .. } => {
                scan_expr_caps_and_calls(value, *span, caps, callees, diags);
            }
            Stmt::Prove { expr, span } => {
                scan_expr_caps_and_calls(expr, *span, caps, callees, diags);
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

fn scan_unverified_trap_ops(
    fn_name: &str,
    stmts: &[Stmt],
    fallback_span: Span,
    non_zero_consts: &BTreeSet<String>,
    diags: &mut Vec<LintDiagnostic>,
) {
    let mut guarded_nonzero: BTreeSet<String> = non_zero_consts.clone();
    for s in stmts {
        match s {
            Stmt::Assert { cond, span, .. } => {
                collect_nonzero_guards(cond, &mut guarded_nonzero);
                scan_expr_trap_ops(fn_name, cond, *span, &guarded_nonzero, diags);
            }
            Stmt::Let { value: e, span, .. }
            | Stmt::LetStructDestructure { value: e, span, .. }
            | Stmt::Emit { condition: e, span }
            | Stmt::Return {
                value: Some(e),
                span,
            } => {
                scan_expr_trap_ops(fn_name, e, *span, &guarded_nonzero, diags);
            }
            Stmt::Expr(e) => {
                scan_expr_trap_ops(fn_name, e, fallback_span, &guarded_nonzero, diags);
            }
            Stmt::Consume { args, span, .. } => {
                for a in args {
                    scan_expr_trap_ops(fn_name, a, *span, &guarded_nonzero, diags);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                span,
            } => {
                scan_expr_trap_ops(fn_name, cond, *span, &guarded_nonzero, diags);
                let mut then_nz = guarded_nonzero.clone();
                collect_nonzero_guards(cond, &mut then_nz);
                scan_unverified_trap_ops(fn_name, then_branch, *span, &then_nz, diags);
                if let Some(eb) = else_branch {
                    scan_unverified_trap_ops(fn_name, eb, *span, &guarded_nonzero, diags);
                }
            }
            _ => {}
        }
    }
}

fn collect_nonzero_guards(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Binary {
            op: BinOp::LogAnd | BinOp::BitAnd,
            left,
            right,
        } => {
            collect_nonzero_guards(left, out);
            collect_nonzero_guards(right, out);
        }
        Expr::Binary {
            op: BinOp::Gt | BinOp::Ne,
            left,
            right,
        } => {
            if let (Expr::Ident(v), Expr::Int(0)) = (left.as_ref(), right.as_ref()) {
                out.insert(v.clone());
            }
        }
        Expr::Binary {
            op: BinOp::Ge,
            left,
            right,
        } => {
            if let (Expr::Ident(v), Expr::Int(k)) = (left.as_ref(), right.as_ref()) {
                if *k >= 1 {
                    out.insert(v.clone());
                }
            }
        }
        _ => {}
    }
}

fn is_obviously_nonzero(expr: &Expr, guarded_nonzero: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Int(v) => *v != 0,
        Expr::BigInt { bytes, .. } => !bytes.is_empty(),
        Expr::Ident(id) => guarded_nonzero.contains(id),
        Expr::Binary {
            op: BinOp::Add,
            left,
            right,
        } => matches!(left.as_ref(), Expr::Int(v) if *v >= 1) && matches!(right.as_ref(), Expr::Binary { op: BinOp::Div, .. }),
        _ => false,
    }
}

fn scan_expr_trap_ops(
    fn_name: &str,
    expr: &Expr,
    span: Span,
    guarded_nonzero: &BTreeSet<String>,
    diags: &mut Vec<LintDiagnostic>,
) {
    blue_syntax::walk::visit_expr(expr, &mut |e| match e {
        Expr::Binary {
            op: BinOp::Div | BinOp::Mod,
            right,
            ..
        } => {
            if !is_obviously_nonzero(right, guarded_nonzero) {
                diags.push(LintDiagnostic {
                    code: "BLUE-V001",
                    severity: LintSeverity::Warning,
                    line: span.line,
                    col: span.col,
                    message: format!(
                        "unverified divisor in non-`#[total]` fn '{fn_name}' may fault (`(x)`) if zero"
                    ),
                    help: "annotate with `#[total]` and prove `requires { divisor != 0 }` in Z3 (or guard with `assert divisor != 0`)"
                        .into(),
                });
            }
        }
        Expr::Call { callee, args } if callee == "divmod" && args.len() == 2 => {
            if !is_obviously_nonzero(&args[1], guarded_nonzero) {
                diags.push(LintDiagnostic {
                    code: "BLUE-V001",
                    severity: LintSeverity::Warning,
                    line: span.line,
                    col: span.col,
                    message: format!(
                        "unverified `divmod` divisor in non-`#[total]` fn '{fn_name}' may fault if zero"
                    ),
                    help: "annotate with `#[total]` and prove `requires { divisor != 0 }` in Z3".into(),
                });
            }
        }
        Expr::Index { index, .. } => {
            if matches!(index.as_ref(), Expr::Int(v) if *v < 0) {
                diags.push(LintDiagnostic {
                    code: "BLUE-V001",
                    severity: LintSeverity::Warning,
                    line: span.line,
                    col: span.col,
                    message: format!("negative byte index in fn '{fn_name}'"),
                    help: "annotate with `#[total]` to enforce Z3 byte-slice bounds verification".into(),
                });
            }
        }
        _ => {}
    });
}

fn remove_length_guarded_vars(expr: &Expr, vars: &mut BTreeSet<String>) {
    blue_syntax::walk::visit_expr(expr, &mut |e| match e {
        Expr::Field { base, field } if field == "length" => {
            if let Expr::Ident(id) = base.as_ref() {
                vars.remove(id);
            }
        }
        Expr::Call { callee, args } if callee == "strlen" && args.len() == 1 => {
            if let Expr::Ident(id) = &args[0] {
                vars.remove(id);
            }
        }
        _ => {}
    });
}

fn flatten_hash_concat_chunks<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::Add,
        left,
        right,
    } = expr
    {
        flatten_hash_concat_chunks(left, out);
        flatten_hash_concat_chunks(right, out);
    } else {
        out.push(expr);
    }
}

fn scan_ambiguous_hash_concat(
    fn_name: &str,
    stmts: &[Stmt],
    span: Span,
    var_len_bytes: &BTreeSet<String>,
    diags: &mut Vec<LintDiagnostic>,
) {
    blue_syntax::walk::visit_stmts(stmts, &mut |e| {
        if let Expr::Call { callee, args } = e {
            if matches!(callee.as_str(), "sha256" | "keccak256" | "keccak256_verify") {
                let hash_args = if callee == "keccak256_verify" {
                    &args[..args.len().min(1)]
                } else {
                    args.as_slice()
                };
                let mut chunks = Vec::new();
                for a in hash_args {
                    flatten_hash_concat_chunks(a, &mut chunks);
                }
                let has_adjacent_var_len = chunks.windows(2).any(|w| {
                    matches!(w[0], Expr::Ident(a) if var_len_bytes.contains(a))
                        && matches!(w[1], Expr::Ident(b) if var_len_bytes.contains(b))
                });
                if has_adjacent_var_len {
                    diags.push(LintDiagnostic {
                        code: "BLUE-S001",
                        severity: LintSeverity::Warning,
                        line: span.line,
                        col: span.col,
                        message: format!(
                            "unguarded variable-length `Bytes` concatenation inside `{callee}` in puzzle '{fn_name}' risks preimage boundary collision (`(\"ab\", \"c\") == (\"a\", \"bc\")`)"
                        ),
                        help: "hash structured fields with `tree_hash([a, b])`, separate with fixed-length digests (`sha256(a) + sha256(b)`), or assert exact `.length` bounds"
                            .into(),
                    });
                }
            }
        }
    });
}

fn type_has_ecc_pubkey(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(n) => matches!(n.as_str(), "PublicKey" | "R1PublicKey" | "K1PublicKey"),
        TypeExpr::List(inner) => type_has_ecc_pubkey(inner),
        TypeExpr::Tuple(items) | TypeExpr::Union(items) => items.iter().any(type_has_ecc_pubkey),
        TypeExpr::Fn { params, ret } => {
            params.iter().any(|p| type_has_ecc_pubkey(&p.ty)) || type_has_ecc_pubkey(ret)
        }
        TypeExpr::Nil | TypeExpr::Unit => false,
    }
}

fn type_has_256bit_ecdsa(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(n) => matches!(
            n.as_str(),
            "R1PublicKey" | "K1PublicKey" | "R1Signature" | "K1Signature"
        ),
        TypeExpr::List(inner) => type_has_256bit_ecdsa(inner),
        TypeExpr::Tuple(items) | TypeExpr::Union(items) => items.iter().any(type_has_256bit_ecdsa),
        TypeExpr::Fn { params, ret } => {
            params.iter().any(|p| type_has_256bit_ecdsa(&p.ty)) || type_has_256bit_ecdsa(ret)
        }
        TypeExpr::Nil | TypeExpr::Unit => false,
    }
}

fn scan_pqc_hygiene_for_puzzle(
    f: &FnDecl,
    fn_map: &BTreeMap<String, &FnDecl>,
    call_graph: &BTreeMap<String, BTreeSet<String>>,
    used_caps_opt: Option<&BTreeSet<String>>,
    diags: &mut Vec<LintDiagnostic>,
) {
    let mut reachable = BTreeSet::new();
    let mut stack = vec![f.name.clone()];
    while let Some(cur) = stack.pop() {
        if reachable.insert(cur.clone()) {
            if let Some(callees) = call_graph.get(&cur) {
                for c in callees {
                    if !reachable.contains(c) {
                        stack.push(c.clone());
                    }
                }
            }
        }
    }

    let mut uses_pqc_hash_sig = false;
    let mut uses_256bit_ecdsa = f.params.iter().any(|p| type_has_256bit_ecdsa(&p.ty));
    let mut uses_any_ecc_sig = used_caps_opt.is_some_and(|caps| {
        caps.contains("Sig.AggSigMe") || caps.contains("Sig.AggSigUnsafe")
    });
    let mut has_relative_timelock = false;

    for rname in &reachable {
        if rname == "shrincs_verify" || rname.ends_with("__shrincs_verify") {
            uses_pqc_hash_sig = true;
        }
        if matches!(rname.as_str(), "secp256r1_verify" | "secp256k1_verify") {
            uses_256bit_ecdsa = true;
            uses_any_ecc_sig = true;
        }
        if matches!(rname.as_str(), "bls_verify" | "bls_pairing_identity") {
            uses_any_ecc_sig = true;
        }
        if let Some(rf) = fn_map.get(rname) {
            if rf.params.iter().any(|p| type_has_256bit_ecdsa(&p.ty)) {
                uses_256bit_ecdsa = true;
            }
            blue_syntax::walk::visit_stmts(&rf.body, &mut |e| match e {
                Expr::Call { callee, args } => {
                    if callee == "clvm_verify"
                        && matches!(
                            args.get(1),
                            Some(Expr::Str(s)) if s == "shrincs"
                        )
                    {
                        uses_pqc_hash_sig = true;
                    }
                    if callee == "clvm_verify"
                        && matches!(
                            args.get(1),
                            Some(Expr::Bytes(b)) if b.as_slice() == b"shrincs"
                        )
                    {
                        uses_pqc_hash_sig = true;
                    }
                }
                Expr::StructInit { name, .. } => {
                    if name.starts_with("AggSig") {
                        uses_any_ecc_sig = true;
                    }
                    if matches!(name.as_str(), "AssertHeightRelative" | "AssertSecondsRelative") {
                        has_relative_timelock = true;
                    }
                }
                _ => {}
            });
        }
    }

    let any_curry = f.params.iter().any(|p| p.is_curried);
    let curries_ecc_pk = any_curry
        && f.params
            .iter()
            .any(|p| p.is_curried && type_has_ecc_pubkey(&p.ty));
    let emits_create_coin = used_caps_opt.is_some_and(|c| c.contains("Ledger.CreateCoin"))
        || stmts_use_struct(&f.body, "CreateCoin");

    if curries_ecc_pk && emits_create_coin && !uses_pqc_hash_sig {
        diags.push(LintDiagnostic {
            code: "BLUE-PQC001",
            severity: LintSeverity::Warning,
            line: f.span.line,
            col: f.span.col,
            message: format!(
                "puzzle '{}' curries a static elliptic-curve public key in a coin-creating covenant without a post-quantum `shrincs_verify` guard",
                f.name
            ),
            help: "pair the curried key with `import std::pqc::shrincs_verify;` (`Bytes48` SHRINCS root) or rotate one-time UTXO puzzle hashes so public keys are never reused across spends".into(),
        });
    }

    if uses_256bit_ecdsa && !uses_pqc_hash_sig {
        diags.push(LintDiagnostic {
            code: "BLUE-PQC002",
            severity: LintSeverity::Warning,
            line: f.span.line,
            col: f.span.col,
            message: format!(
                "puzzle '{}' relies on standalone ~256-bit ECDSA (`R1PublicKey` P-256 or `K1PublicKey` secp256k1) without a post-quantum hash co-signer",
                f.name
            ),
            help: "require a `2-of-2` hybrid `shrincs_verify(pqc_pk, msg_hash, pqc_sig)` check alongside ECDSA per post-quantum transition guidance".into(),
        });
    }

    if curries_ecc_pk && uses_any_ecc_sig && !uses_pqc_hash_sig && !has_relative_timelock {
        diags.push(LintDiagnostic {
            code: "BLUE-PQC003",
            severity: LintSeverity::Warning,
            line: f.span.line,
            col: f.span.col,
            message: format!(
                "puzzle '{}' authorizes curried-ECC spends in a single mempool step without `shrincs_verify` or an N-block `SHA-256` precommit timelock",
                f.name
            ),
            help: "require `shrincs_verify` or gate withdrawals behind a 2-phase `std::pqc::precommit_spend_hash` + `AssertHeightRelative` timelock against mempool quantum front-running".into(),
        });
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
