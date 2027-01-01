//! Static Type Checker, Blood Typed-Effect Checker (`needs` / `fails`), and
//! Lifetime-Free Linear Capability Checker (`linear struct`, Decision D5).

use blue_syntax::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckedModuleSummary {
    pub linear_structs: BTreeSet<String>,
    pub struct_defs: BTreeMap<String, StructDecl>,
    pub fn_effects: BTreeMap<String, FnEffectSig>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FnEffectSig {
    pub needs: BTreeSet<String>,
    pub fails: BTreeSet<String>,
    pub enforces_effects: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LinearState {
    Unconsumed,
    Consumed,
}

/// Map a Chia condition struct constructor to its canonical `needs` capability name.
pub fn condition_capability(struct_name: &str) -> Option<&'static str> {
    match struct_name {
        "CreateCoin" | "ReserveCreateCoin" | "ReserveCondition" => Some("Ledger.CreateCoin"),
        "ReserveFee" => Some("Ledger.ReserveFee"),
        "TransferNft" => Some("Nft.Transfer"),
        "RunTailCondition" => Some("Cat.RunTail"),
        "Remark" => Some("Ledger.Remark"),
        "AssertMyAmount" => Some("Coin.AssertAmount"),
        "AssertMyPuzzleHash" => Some("Coin.AssertPuzzleHash"),
        "AssertMyParentId" => Some("Coin.AssertParentId"),
        "AssertMyCoinId" => Some("Coin.AssertCoinId"),
        "AssertEphemeral" => Some("Coin.AssertEphemeral"),
        "CreateCoinAnnouncement" => Some("Announce.Coin"),
        "AssertCoinAnnouncement" => Some("Announce.AssertCoin"),
        "CreatePuzzleAnnouncement" => Some("Announce.Puzzle"),
        "AssertPuzzleAnnouncement" => Some("Announce.AssertPuzzle"),
        "ReceiveMessage" => Some("Msg.Receive"),
        "SendMessage" => Some("Msg.Send"),
        "AggSigMe" => Some("Sig.AggSigMe"),
        "AggSigUnsafe" => Some("Sig.AggSigUnsafe"),
        "AssertMyBirthSeconds"
        | "AssertMyBirthHeight"
        | "AssertSecondsRelative"
        | "AssertSecondsAbsolute"
        | "AssertHeightRelative"
        | "AssertHeightAbsolute"
        | "AssertBeforeSecondsRelative"
        | "AssertBeforeSecondsAbsolute"
        | "AssertBeforeHeightRelative"
        | "AssertBeforeHeightAbsolute" => Some("Time.Assert"),
        _ => None,
    }
}

/// Map a `consume(linear_token, action, ...)` sink to the condition capability it emits.
pub fn consume_action_capability(linear_type: &str, action: &str) -> Result<&'static str, String> {
    match (linear_type, action) {
        ("SingletonLineage", "advance") | ("SingletonLineage", "melt") => Ok("Ledger.CreateCoin"),
        ("MojoBalance", "pay_all") | ("MojoBalance", "pay_change") => Ok("Ledger.CreateCoin"),
        ("MojoBalance", "burn_fee") => Ok("Coin.AssertAmount"),
        ("TailMeltAuth", "run_tail") => Ok("Cat.RunTail"),
        (_, "drop_verified") => Ok("Coin.AssertAmount"),
        _ => Err(format!(
            "unknown linear consume action '{action}' on linear capability '{linear_type}'"
        )),
    }
}

pub fn check_module(module: &Module) -> Result<CheckedModuleSummary, Vec<String>> {
    let mut errors = Vec::new();
    let mut linear_structs: BTreeSet<String> = [
        "SingletonLineage".to_string(),
        "MojoBalance".to_string(),
        "TailMeltAuth".to_string(),
    ]
    .into_iter()
    .collect();

    let mut struct_defs = BTreeMap::new();
    let mut fn_decls = BTreeMap::new();
    let mut fn_effects = BTreeMap::new();

    for item in &module.items {
        match item {
            Item::Struct(s) => {
                if s.is_linear {
                    linear_structs.insert(s.name.clone());
                }
                struct_defs.insert(s.name.clone(), s.clone());
            }
            Item::Fn(f) => {
                let enforces = !f.needs.is_empty() || !f.fails.is_empty();
                fn_effects.insert(
                    f.name.clone(),
                    FnEffectSig {
                        needs: f.needs.iter().cloned().collect(),
                        fails: f.fails.iter().cloned().collect(),
                        enforces_effects: enforces,
                    },
                );
                fn_decls.insert(f.name.clone(), f.clone());
            }
            _ => {}
        }
    }

    for f in fn_decls.values() {
        check_fn(f, &linear_structs, &fn_decls, &fn_effects, &mut errors);
    }

    if errors.is_empty() {
        Ok(CheckedModuleSummary {
            linear_structs,
            struct_defs,
            fn_effects,
        })
    } else {
        Err(errors)
    }
}

struct FnCheckCtx<'a> {
    fn_decl: &'a FnDecl,
    sig: &'a FnEffectSig,
    linear_structs: &'a BTreeSet<String>,
    fn_decls: &'a BTreeMap<String, FnDecl>,
    fn_effects: &'a BTreeMap<String, FnEffectSig>,
    var_types: BTreeMap<String, TypeExpr>,
    linear_env: BTreeMap<String, (String, LinearState)>,
    errors: &'a mut Vec<String>,
}

impl<'a> FnCheckCtx<'a> {
    fn is_linear_type(&self, ty: &TypeExpr) -> Option<String> {
        match ty {
            TypeExpr::Named(n) if self.linear_structs.contains(n) => Some(n.clone()),
            _ => None,
        }
    }

    fn require_need(&mut self, cap: &str, line: usize) {
        if self.sig.enforces_effects && !self.sig.needs.contains(cap) {
            self.errors.push(format!(
                "EffectViolation at line {line}: fn '{}' requires capability '{cap}' which is missing from `needs {{ ... }}`",
                self.fn_decl.name
            ));
        }
    }

    fn require_fail(&mut self, tag: &str, line: usize) {
        // Only enforce CamelCase identifier tags (ignore legacy Rue string messages unless fails block is non-empty)
        let is_ident_tag = tag
            .chars()
            .next()
            .map(|c| c.is_ascii_alphabetic())
            .unwrap_or(false)
            && !tag.contains(' ')
            && !tag.contains(':');
        if !self.fn_decl.fails.is_empty() && is_ident_tag && !self.sig.fails.contains(tag) {
            self.errors.push(format!(
                "UndeclaredFailureTag at line {line}: fn '{}' can fail with '{tag}', which is missing from `fails {{ ... }}`",
                self.fn_decl.name
            ));
        }
    }

    fn consume_linear_var(&mut self, var: &str, line: usize) -> Option<String> {
        if let Some((lty, state)) = self.linear_env.get_mut(var) {
            let lty_name = lty.clone();
            if *state == LinearState::Consumed {
                self.errors.push(format!(
                    "LinearDoubleSpendError at line {line}: linear capability '{var}' ({lty_name}) was already consumed"
                ));
            } else {
                *state = LinearState::Consumed;
            }
            Some(lty_name)
        } else {
            None
        }
    }
}

fn check_fn(
    f: &FnDecl,
    linear_structs: &BTreeSet<String>,
    fn_decls: &BTreeMap<String, FnDecl>,
    fn_effects: &BTreeMap<String, FnEffectSig>,
    errors: &mut Vec<String>,
) {
    let sig = &fn_effects[&f.name];
    let mut ctx = FnCheckCtx {
        fn_decl: f,
        sig,
        linear_structs,
        fn_decls,
        fn_effects,
        var_types: BTreeMap::new(),
        linear_env: BTreeMap::new(),
        errors,
    };

    for p in &f.params {
        ctx.var_types.insert(p.name.clone(), p.ty.clone());
        if let Some(lty) = ctx.is_linear_type(&p.ty) {
            ctx.linear_env
                .insert(p.name.clone(), (lty, LinearState::Unconsumed));
        }
    }

    let diverges = check_block(&f.body, &mut ctx);
    if !diverges {
        for (vname, (lty, state)) in &ctx.linear_env {
            if *state == LinearState::Unconsumed {
                ctx.errors.push(format!(
                    "LinearUnconsumedResourceError in fn '{}' (line {}): linear capability '{vname}' ({lty}) exits scope without being consumed",
                    f.name, f.span.line
                ));
            }
        }
    }
}

/// Returns `true` if block unconditionally diverges via `fail` or `return`.
fn check_block(stmts: &[Stmt], ctx: &mut FnCheckCtx<'_>) -> bool {
    for stmt in stmts {
        if check_stmt(stmt, ctx) {
            return true;
        }
    }
    false
}

fn check_stmt(stmt: &Stmt, ctx: &mut FnCheckCtx<'_>) -> bool {
    match stmt {
        Stmt::Let {
            name,
            ty,
            value,
            span,
        } => {
            check_expr(value, span.line, ctx);
            if let Some(t) = ty {
                ctx.var_types.insert(name.clone(), t.clone());
                if let Some(lty) = ctx.is_linear_type(t) {
                    ctx.linear_env
                        .insert(name.clone(), (lty, LinearState::Unconsumed));
                }
            } else if let Expr::StructInit { name: sname, .. } = value {
                let t = TypeExpr::Named(sname.clone());
                ctx.var_types.insert(name.clone(), t.clone());
                if let Some(lty) = ctx.is_linear_type(&t) {
                    ctx.linear_env
                        .insert(name.clone(), (lty, LinearState::Unconsumed));
                }
            }
            false
        }
        Stmt::Emit { condition, span } => {
            check_expr(condition, span.line, ctx);
            if let Expr::StructInit { name, .. } = condition {
                if let Some(cap) = condition_capability(name) {
                    ctx.require_need(cap, span.line);
                }
            }
            false
        }
        Stmt::Consume {
            token,
            action,
            args,
            span,
        } => {
            for a in args {
                check_expr(a, span.line, ctx);
            }
            match ctx.consume_linear_var(token, span.line) {
                Some(lty) => match consume_action_capability(&lty, action) {
                    Ok(cap) => ctx.require_need(cap, span.line),
                    Err(msg) => ctx.errors.push(format!("Line {}: {msg}", span.line)),
                },
                None => ctx.errors.push(format!(
                    "Line {}: `consume({token}, ...)` called on non-linear or unknown variable '{token}'",
                    span.line
                )),
            }
            false
        }
        Stmt::Assert {
            cond,
            fail_tag,
            span,
        } => {
            check_expr(cond, span.line, ctx);
            if let Some(tag) = fail_tag {
                ctx.require_fail(tag, span.line);
            }
            false
        }
        Stmt::Fail { tag, span } => {
            ctx.require_fail(tag, span.line);
            true
        }
        Stmt::Return { value, span } => {
            if let Some(v) = value {
                check_expr(v, span.line, ctx);
            }
            for (vname, (lty, state)) in &ctx.linear_env {
                if *state == LinearState::Unconsumed {
                    ctx.errors.push(format!(
                        "LinearUnconsumedResourceError at return (line {}): linear capability '{vname}' ({lty}) not consumed before return",
                        span.line
                    ));
                }
            }
            true
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
            span,
        } => {
            check_expr(cond, span.line, ctx);
            let saved = ctx.linear_env.clone();

            let then_div = check_block(then_branch, ctx);
            let then_env = ctx.linear_env.clone();

            ctx.linear_env = saved;
            let else_div = if let Some(eb) = else_branch {
                check_block(eb, ctx)
            } else {
                false
            };
            let else_env = ctx.linear_env.clone();

            match (then_div, else_div) {
                (true, true) => true,
                (true, false) => {
                    ctx.linear_env = else_env;
                    false
                }
                (false, true) => {
                    ctx.linear_env = then_env;
                    false
                }
                (false, false) => {
                    for (vname, (lty, t_state)) in &then_env {
                        if let Some((_, e_state)) = else_env.get(vname) {
                            if t_state != e_state {
                                ctx.errors.push(format!(
                                    "LinearBranchMismatchError at line {}: linear capability '{vname}' ({lty}) is {:?} in `then` branch but {:?} in `else` branch",
                                    span.line, t_state, e_state
                                ));
                            }
                        }
                    }
                    ctx.linear_env = then_env;
                    false
                }
            }
        }
        Stmt::Expr(e) => {
            check_expr(e, ctx.fn_decl.span.line, ctx);
            false
        }
    }
}

fn check_expr(expr: &Expr, line: usize, ctx: &mut FnCheckCtx<'_>) {
    match expr {
        Expr::Ident(name) => {
            // Referencing a linear capability directly as an expression consumes/moves it!
            if ctx.linear_env.contains_key(name) {
                ctx.consume_linear_var(name, line);
            }
        }
        Expr::Unary { expr: inner, .. } => check_expr(inner, line, ctx),
        Expr::Binary { left, right, .. } => {
            check_expr(left, line, ctx);
            check_expr(right, line, ctx);
        }
        Expr::Field { base, .. } => {
            // Field projection borrows/reads metadata (like `lineage.launcher_id`) without moving the linear handle!
            if !matches!(base.as_ref(), Expr::Ident(_)) {
                check_expr(base, line, ctx);
            }
        }
        Expr::Index { base, index } => {
            check_expr(base, line, ctx);
            check_expr(index, line, ctx);
        }
        Expr::Slice { base, start, end } => {
            check_expr(base, line, ctx);
            if let Some(s) = start {
                check_expr(s, line, ctx);
            }
            if let Some(e) = end {
                check_expr(e, line, ctx);
            }
        }
        Expr::IsType { expr: inner, .. } | Expr::Cast { expr: inner, .. } => {
            check_expr(inner, line, ctx)
        }
        Expr::Invoke { callee, args } => {
            check_expr(callee, line, ctx);
            for item in args {
                match item {
                    ListItem::Elem(e) | ListItem::Spread(e) => check_expr(e, line, ctx),
                }
            }
        }
        Expr::Call { callee, args } => {
            for a in args {
                check_expr(a, line, ctx);
            }
            if let Some(callee_sig) = ctx.fn_effects.get(callee) {
                for cap in &callee_sig.needs {
                    ctx.require_need(cap, line);
                }
                for tag in &callee_sig.fails {
                    ctx.require_fail(tag, line);
                }
            }
            let _ = ctx.fn_decls.get(callee);
        }
        Expr::StructInit { name, fields } => {
            if let Some(cap) = condition_capability(name) {
                ctx.require_need(cap, line);
            }
            for (_, v) in fields {
                check_expr(v, line, ctx);
            }
        }
        Expr::ListLit(items) => {
            for item in items {
                match item {
                    ListItem::Elem(e) | ListItem::Spread(e) => check_expr(e, line, ctx),
                }
            }
        }
        Expr::Tuple(elems) => {
            for e in elems {
                check_expr(e, line, ctx);
            }
        }
        Expr::Block { stmts, expr: tail } => {
            let _ = check_block(stmts, ctx);
            check_expr(tail, line, ctx);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            check_expr(cond, line, ctx);
            check_expr(then_expr, line, ctx);
            check_expr(else_expr, line, ctx);
        }
        Expr::ForFold {
            list_expr,
            init_expr,
            body_stmts,
            result_expr,
            ..
        } => {
            check_expr(list_expr, line, ctx);
            check_expr(init_expr, line, ctx);
            let _ = check_block(body_stmts, ctx);
            check_expr(result_expr, line, ctx);
        }
        Expr::ForMap {
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
            ..
        } => {
            check_expr(list_expr, line, ctx);
            if let Some(fc) = filter_cond {
                check_expr(fc, line, ctx);
            }
            let _ = check_block(body_stmts, ctx);
            check_expr(result_expr, line, ctx);
        }
        Expr::Lambda { params, body, .. } => {
            let bound: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
            let mut free = BTreeSet::new();
            blue_syntax::walk::free_vars_expr(body, &bound, &mut free);
            for name in &free {
                if let Some((lty, _)) = ctx.linear_env.get(name) {
                    ctx.errors.push(format!(
                        "LinearCaptureError at line {line}: closure captures linear capability '{name}' ({lty}); pass it as a parameter and consume it exactly once instead"
                    ));
                }
            }
            let saved_types = ctx.var_types.clone();
            let saved_linear = ctx.linear_env.clone();
            for p in params {
                ctx.var_types.insert(p.name.clone(), p.ty.clone());
                ctx.linear_env.remove(&p.name);
            }
            check_expr(body, line, ctx);
            ctx.var_types = saved_types;
            ctx.linear_env = saved_linear;
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_effect_checker_catches_undeclared_create_coin_capability() {
        let src = r#"
            #[puzzle]
            export fn rogue_puzzle(ph: Bytes32, amt: Int)
              needs { Coin.AssertAmount }
              fails { BadAmt } {
                assert amt > 0, BadAmt;
                emit CreateCoin { puzzle_hash: ph, amount: amt, memos: nil };
            }
        "#;
        let m = Parser::parse_source(src).unwrap();
        let err = check_module(&m).unwrap_err();
        assert!(
            err.iter()
                .any(|e| e.contains("EffectViolation") && e.contains("Ledger.CreateCoin")),
            "Expected EffectViolation for Ledger.CreateCoin, got {err:?}"
        );
    }

    #[test]
    fn test_linear_checker_catches_dropped_and_double_spent_singleton_lineage() {
        let dropped_src = r#"
            #[puzzle]
            export fn leak_singleton(ph: Bytes32, lin: SingletonLineage)
              needs { Coin.AssertAmount } {
                emit AssertMyAmount { amount: 1 };
            }
        "#;
        let m1 = Parser::parse_source(dropped_src).unwrap();
        let err1 = check_module(&m1).unwrap_err();
        assert!(err1
            .iter()
            .any(|e| e.contains("LinearUnconsumedResourceError")));

        let double_src = r#"
            #[puzzle]
            export fn clone_singleton(ph: Bytes32, lin: SingletonLineage)
              needs { Ledger.CreateCoin } {
                consume(lin, advance, ph);
                consume(lin, melt);
            }
        "#;
        let m2 = Parser::parse_source(double_src).unwrap();
        let err2 = check_module(&m2).unwrap_err();
        assert!(err2.iter().any(|e| e.contains("LinearDoubleSpendError")));
    }

    #[test]
    fn test_linear_checker_allows_advance_or_cat_melt_across_branches() {
        let valid_src = r#"
            #[puzzle]
            export fn rotate_or_melt(mode: Int, next_ph: Bytes32, lin: SingletonLineage)
              needs { Ledger.CreateCoin }
              fails { InvalidMode } {
                if mode == 1 {
                    consume(lin, advance, next_ph);
                } else if mode == 2 {
                    consume(lin, melt);
                } else {
                    fail InvalidMode;
                }
            }
        "#;
        let m = Parser::parse_source(valid_src).unwrap();
        assert!(check_module(&m).is_ok());
    }
}
