//! Stage 2: Chialisp-to-Blue HIR Idiom Lifter & Control-Flow Unnester (`chialisp_lift.rs`).
//!
//! Lifts an [`ExpandedClspModule`] into an untyped/partially-typed Blue [`Module`]:
//! - Resolves mutual recursion cycles (`A <-> B`) among Chialisp `defun` helpers via cycle-breaking inlining.
//! - Infers `#[curried]` parameters on `#[puzzle]` from `UPPER_SNAKE_CASE`, `; Curried:` doc headers,
//!   and explicit CLI `--curried` overrides.
//! - Lifts nested parameter & `assign`/`let`/`let*` destructuring patterns (`(a b . c)`, `#(a b c)`,
//!   `(@ alias pat)`, `_`) into minimal `.first`/`.rest` bindings with alpha-renaming on shadowed names.
//! - Normalizes variadic internal `(defun f (a . rest) ...)` helpers and `&rest` call sites.
//! - Unnests right-leaning `(if cond body (x "err"))` validation pyramids into flat `assert cond, Err;` guards.
//! - Lifts all 32 Chia consensus condition opcodes, CHIP-0050 `-42` `ReserveCreateCoin`, CAT2 `-113`
//!   `RunTailCondition`, `sha256tree` / `curry_hashes` / `puzzle-hash-of-curried-function`,
//!   void crypto verifiers (`secp256k1_verify`, `secp256r1_verify`, `bls_verify`, `bls_pairing_identity`),
//!   mainnet EIP-712 `softfork` `keccak256_verify`, and Chialisp 23/26 `(lambda ...)` closures.

use crate::chialisp_expand::{
    canonical_condition_code_constants, ClspConstDef, ClspFnDef, ExpandedClspModule,
};
use crate::chialisp_reader::{is_all_caps_ident, ClspAtom, ClspNode, ClspSpan};
use blue_clvm::decode_clvm_int;
use blue_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Default)]
pub struct LiftOptions {
    pub module_name: String,
    pub doc_curried_hints: BTreeSet<String>,
    pub explicit_curried: Option<Vec<String>>,
}

#[derive(Debug, Clone)]
struct FnParamSig {
    blue_name: String,
    fixed_count: usize,
    has_rest_tail: bool,
    trap_tag: Option<String>,
}

pub fn lift_expanded_chialisp(
    expanded: &ExpandedClspModule,
    opts: &LiftOptions,
) -> Result<Module, String> {
    let mut fns = expanded.fns.clone();
    break_mutual_recursion_cycles(&mut fns);

    // Map known integer constants (built-in condition codes + module `defconstant`s)
    let mut known_int_consts: BTreeMap<String, i128> = canonical_condition_code_constants()
        .iter()
        .map(|(k, v)| ((*k).to_string(), *v))
        .collect();
    known_int_consts.insert("RESERVE_COND_TAG".to_string(), -42);
    known_int_consts.insert("RESERVE_CREATE_COIN".to_string(), -42);
    for c in &expanded.consts {
        if let Some(iv) = eval_simple_clsp_int(&c.value, &known_int_consts) {
            known_int_consts.insert(c.name.clone(), iv);
        }
    }

    // Assign canonical Blue identifiers to module constants and helper functions
    let mut used_top_names = BTreeSet::new();
    let puzzle_fn_name = sanitize_fn_ident(if opts.module_name.is_empty() {
        "main"
    } else {
        &opts.module_name
    });
    if !expanded.is_library {
        used_top_names.insert(puzzle_fn_name.clone());
    }

    let mut const_name_map: BTreeMap<String, String> = BTreeMap::new();
    for (k, _) in canonical_condition_code_constants() {
        const_name_map.insert((*k).to_string(), (*k).to_string());
        used_top_names.insert((*k).to_string());
    }
    for builtin_c in [
        "MSG_COIN_TO_COIN",
        "MSG_PUZZLE_TO_COIN",
        "MSG_PUZZLE_TO_PUZZLE",
        "H_NIL",
    ] {
        used_top_names.insert(builtin_c.to_string());
    }

    let mut kept_consts: Vec<&ClspConstDef> = Vec::new();
    for c in &expanded.consts {
        // Skip duplicate definitions of built-in Blue constants with identical values
        if matches!(
            c.name.as_str(),
            "MSG_COIN_TO_COIN" | "MSG_PUZZLE_TO_COIN" | "MSG_PUZZLE_TO_PUZZLE" | "BPS_DENOMINATOR"
        ) {
            const_name_map.insert(c.name.clone(), c.name.clone());
            continue;
        }
        let mut candidate = sanitize_const_ident(&c.name);
        if used_top_names.contains(&candidate) {
            let mut n = 2usize;
            while used_top_names.contains(&format!("{candidate}_{n}")) {
                n += 1;
            }
            candidate = format!("{candidate}_{n}");
        }
        used_top_names.insert(candidate.clone());
        const_name_map.insert(c.name.clone(), candidate);
        kept_consts.push(c);
    }

    let mut fn_sigs: BTreeMap<String, FnParamSig> = BTreeMap::new();
    for f in &fns {
        let mut candidate = sanitize_fn_ident(&f.name);
        if used_top_names.contains(&candidate) {
            let mut n = 2usize;
            while used_top_names.contains(&format!("{candidate}_{n}")) {
                n += 1;
            }
            candidate = format!("{candidate}_{n}");
        }
        used_top_names.insert(candidate.clone());
        let (fixed_pats, tail_pat) = unpack_param_patterns(&f.params);
        let trap_tag = detect_unconditional_trap_fn_tag(&f.body);
        fn_sigs.insert(
            f.name.clone(),
            FnParamSig {
                blue_name: candidate,
                fixed_count: fixed_pats.len(),
                has_rest_tail: tail_pat.is_some(),
                trap_tag,
            },
        );
    }

    let mut items = Vec::new();

    // 1. Lift module `const` declarations
    let base_ctx = GlobalLiftCtx {
        known_int_consts: &known_int_consts,
        const_name_map: &const_name_map,
        fn_sigs: &fn_sigs,
    };
    for c in kept_consts {
        let bname = const_name_map[&c.name].clone();
        let mut scope = FnLiftScope::new(&base_ctx, &used_top_names);
        let (val_expr, const_ty) = lift_const_value(&c.value, &mut scope)?;
        items.push(Item::Const(ConstDecl {
            exported: expanded.is_library,
            is_inline: !expanded.is_library,
            name: bname,
            ty: const_ty,
            value: val_expr,
            span: to_blue_span(c.span),
        }));
    }

    // 2. Lift helper `defun` / `defun-inline` declarations (skipping pure 0-arg `err_*` trap shims
    //    when all call sites inline directly to `fail Tag;` — unless migrating a standalone `.clib`!)
    for f in &fns {
        let sig = &fn_sigs[&f.name];
        if !expanded.is_library && sig.trap_tag.is_some() && f.from_include.is_some() {
            continue;
        }
        let fn_decl = lift_fn_decl(
            &sig.blue_name,
            &f.params,
            &f.body,
            false,
            expanded.is_library,
            f.is_inline && sig.trap_tag.is_none() && !clsp_expr_calls_fn(&f.body, &f.name),
            f.span,
            opts,
            &base_ctx,
            &used_top_names,
        )?;
        items.push(Item::Fn(fn_decl));
    }

    // 3. Lift top-level `(mod PARAMS ... BODY)` entrypoint into `#[puzzle] export fn <name>`
    if !expanded.is_library {
        let params_node = expanded
            .params
            .as_ref()
            .ok_or_else(|| "Chialisp puzzle missing `(mod PARAMS ...)`".to_string())?;
        let body_node = expanded
            .body
            .as_ref()
            .ok_or_else(|| "Chialisp puzzle missing body expression".to_string())?;
        let puzzle_decl = lift_fn_decl(
            &puzzle_fn_name,
            params_node,
            body_node,
            true,
            true,
            false,
            body_node.span(),
            opts,
            &base_ctx,
            &used_top_names,
        )?;
        items.push(Item::Fn(puzzle_decl));
    }

    Ok(Module {
        is_total: false,
        is_pqc_strict: false,
        imports: expanded.external_imports.clone(),
        items,
    })
}

struct GlobalLiftCtx<'a> {
    known_int_consts: &'a BTreeMap<String, i128>,
    const_name_map: &'a BTreeMap<String, String>,
    fn_sigs: &'a BTreeMap<String, FnParamSig>,
}

struct FnLiftScope<'a> {
    g: &'a GlobalLiftCtx<'a>,
    env: BTreeMap<String, String>,
    used: BTreeSet<String>,
    synth_counter: usize,
}

impl<'a> FnLiftScope<'a> {
    fn new(g: &'a GlobalLiftCtx<'a>, reserved: &BTreeSet<String>) -> Self {
        Self {
            g,
            env: BTreeMap::new(),
            used: reserved.clone(),
            synth_counter: 0,
        }
    }

    fn fresh_synth(&mut self, prefix: &str) -> String {
        loop {
            self.synth_counter += 1;
            let cand = format!("{prefix}_{}", self.synth_counter);
            if self.used.insert(cand.clone()) {
                return cand;
            }
        }
    }

    fn bind_var(&mut self, raw_clsp: &str) -> String {
        let base = sanitize_var_ident(raw_clsp);
        let chosen = if !self.used.contains(&base) {
            base
        } else {
            let mut idx = 2usize;
            while self.used.contains(&format!("{base}_{idx}")) {
                idx += 1;
            }
            format!("{base}_{idx}")
        };
        self.used.insert(chosen.clone());
        self.env.insert(raw_clsp.to_string(), chosen.clone());
        chosen
    }

    fn child_scope(&self) -> Self {
        Self {
            g: self.g,
            env: self.env.clone(),
            used: self.used.clone(),
            synth_counter: self.synth_counter,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lift_fn_decl(
    blue_fn_name: &str,
    params_node: &ClspNode,
    body_node: &ClspNode,
    is_puzzle: bool,
    exported: bool,
    is_inline: bool,
    sp: ClspSpan,
    opts: &LiftOptions,
    g: &GlobalLiftCtx<'_>,
    reserved_top: &BTreeSet<String>,
) -> Result<FnDecl, String> {
    let mut scope = FnLiftScope::new(g, reserved_top);
    let (fixed_pats, tail_pat) = unpack_param_patterns(params_node);

    let mut params = Vec::new();
    let mut prefix_stmts = Vec::new();

    // Determine curried parameter prefix on `#[puzzle]`
    let mut curried_prefix_active = is_puzzle;
    for (idx, pat) in fixed_pats.iter().enumerate() {
        let primary_raw = primary_pattern_raw_name(pat);
        let is_curried = if is_puzzle && curried_prefix_active {
            let cur = should_mark_param_curried(primary_raw.as_deref(), idx, opts);
            if !cur {
                curried_prefix_active = false;
            }
            cur
        } else {
            false
        };

        let param_blue_name = match pat {
            ClspNode::Atom(ClspAtom::Sym(raw), _) if raw != "_" => scope.bind_var(raw),
            ClspNode::Pair(h, r, _) if h.as_sym() == Some("@") => {
                let (at_args, _) = r.unpack_list();
                if at_args.len() == 2 {
                    if let Some(alias_raw) = at_args[0].as_sym() {
                        let bname = scope.bind_var(alias_raw);
                        emit_pattern_destructure(
                            at_args[1],
                            Expr::Ident(bname.clone()),
                            &mut prefix_stmts,
                            &mut scope,
                            pat.span(),
                        );
                        params.push(Param {
                            is_curried,
                            is_rest_spread: false,
                            name: bname,
                            ty: TypeExpr::Named("Any".into()),
                        });
                        continue;
                    }
                }
                let s = scope.fresh_synth("arg");
                emit_pattern_destructure(
                    pat,
                    Expr::Ident(s.clone()),
                    &mut prefix_stmts,
                    &mut scope,
                    pat.span(),
                );
                s
            }
            ClspNode::Atom(ClspAtom::Sym(_), _) | ClspNode::Atom(ClspAtom::Nil, _) => {
                scope.fresh_synth("_unused")
            }
            _ => {
                let s = scope.fresh_synth("arg");
                emit_pattern_destructure(
                    pat,
                    Expr::Ident(s.clone()),
                    &mut prefix_stmts,
                    &mut scope,
                    pat.span(),
                );
                s
            }
        };

        params.push(Param {
            is_curried,
            is_rest_spread: false,
            name: param_blue_name,
            ty: TypeExpr::Named("Any".into()),
        });
    }

    if let Some(tpat) = tail_pat {
        // On `#[puzzle]`, improper tail uses `...rest` (`is_rest_spread = true`) so it binds
        // directly to the remaining CLVM solution spine! On helper `fn`s, it is a regular
        // final list parameter packed at call sites.
        let tail_blue_name = match tpat {
            ClspNode::Atom(ClspAtom::Sym(raw), _) if raw != "_" => scope.bind_var(raw),
            _ => {
                let s = scope.fresh_synth("rest_args");
                emit_pattern_destructure(
                    tpat,
                    Expr::Ident(s.clone()),
                    &mut prefix_stmts,
                    &mut scope,
                    tpat.span(),
                );
                s
            }
        };
        params.push(Param {
            is_curried: false,
            is_rest_spread: is_puzzle,
            name: tail_blue_name,
            ty: TypeExpr::Named("Any".into()),
        });
    }

    let mut body_stmts = prefix_stmts;
    lift_tail_into_stmts(body_node, &mut body_stmts, &mut scope)?;

    Ok(FnDecl {
        exported,
        is_inline,
        is_puzzle,
        is_spec: false,
        is_total: false,
        is_partial: false,
        abi: PuzzleAbi::ChiaStandard,
        name: blue_fn_name.to_string(),
        params,
        ret_ty: Some(TypeExpr::Named("Any".into())),
        needs: Vec::new(),
        fails: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        max_cost: None,
        body: body_stmts,
        span: to_blue_span(sp),
    })
}

fn unpack_param_patterns(params_node: &ClspNode) -> (Vec<&ClspNode>, Option<&ClspNode>) {
    match params_node {
        ClspNode::Atom(ClspAtom::Nil, _) => (Vec::new(), None),
        ClspNode::Atom(ClspAtom::Sym(_), _) => (Vec::new(), Some(params_node)),
        ClspNode::Pair(_, _, _) => params_node.unpack_list(),
        _ => (Vec::new(), None),
    }
}

fn primary_pattern_raw_name(pat: &ClspNode) -> Option<String> {
    match pat {
        ClspNode::Atom(ClspAtom::Sym(s), _) if s != "_" => Some(s.clone()),
        ClspNode::Pair(h, r, _) if h.as_sym() == Some("@") => {
            let (args, _) = r.unpack_list();
            args.first().and_then(|a| a.as_sym()).map(str::to_string)
        }
        _ => None,
    }
}

fn should_mark_param_curried(raw_name: Option<&str>, _idx: usize, opts: &LiftOptions) -> bool {
    let Some(name) = raw_name else {
        return false;
    };
    if let Some(explicit) = &opts.explicit_curried {
        let lower = name.to_ascii_lowercase();
        return explicit
            .iter()
            .any(|c| c == name || c.to_ascii_lowercase() == lower);
    }
    opts.doc_curried_hints.contains(name) || is_all_caps_ident(name)
}

fn pattern_has_live_bindings(pat: &ClspNode) -> bool {
    match pat {
        ClspNode::Atom(ClspAtom::Sym(s), _) => s != "_",
        ClspNode::Pair(h, r, _) => {
            if h.as_sym() == Some("@") {
                let (args, _) = r.unpack_list();
                return args.iter().any(|a| pattern_has_live_bindings(a));
            }
            pattern_has_live_bindings(h) || pattern_has_live_bindings(r)
        }
        _ => false,
    }
}

fn emit_pattern_destructure(
    pat: &ClspNode,
    val_expr: Expr,
    stmts: &mut Vec<Stmt>,
    scope: &mut FnLiftScope<'_>,
    sp: ClspSpan,
) {
    let bsp = to_blue_span(sp);
    match pat {
        ClspNode::Atom(ClspAtom::Nil, _) => {}
        ClspNode::Atom(ClspAtom::Sym(s), _) if s == "_" => {}
        ClspNode::Atom(ClspAtom::Sym(raw), _) => {
            let bname = scope.bind_var(raw);
            stmts.push(Stmt::Let {
                name: bname,
                ty: None,
                value: val_expr,
                span: bsp,
            });
        }
        ClspNode::Pair(h, r, _) if h.as_sym() == Some("@") => {
            let (args, _) = r.unpack_list();
            if args.len() == 2 {
                if let Some(alias_raw) = args[0].as_sym() {
                    if alias_raw != "_" {
                        let bname = scope.bind_var(alias_raw);
                        stmts.push(Stmt::Let {
                            name: bname.clone(),
                            ty: None,
                            value: val_expr,
                            span: bsp,
                        });
                        if pattern_has_live_bindings(args[1]) {
                            emit_pattern_destructure(
                                args[1],
                                Expr::Ident(bname),
                                stmts,
                                scope,
                                sp,
                            );
                        }
                        return;
                    }
                }
                emit_pattern_destructure(args[1], val_expr, stmts, scope, sp);
            }
        }
        ClspNode::Pair(l, r, _) => {
            let left_live = pattern_has_live_bindings(l);
            let right_live = pattern_has_live_bindings(r);
            if !left_live && !right_live {
                return;
            }
            let base_expr = if left_live && right_live && !is_cheap_repeatable_path(&val_expr) {
                let tmp = scope.fresh_synth("pair");
                stmts.push(Stmt::Let {
                    name: tmp.clone(),
                    ty: None,
                    value: val_expr,
                    span: bsp,
                });
                Expr::Ident(tmp)
            } else {
                val_expr
            };
            if left_live {
                let f_expr = Expr::Field {
                    base: Box::new(base_expr.clone()),
                    field: "first".to_string(),
                };
                emit_pattern_destructure(l, f_expr, stmts, scope, l.span());
            }
            if right_live {
                let r_expr = Expr::Field {
                    base: Box::new(base_expr),
                    field: "rest".to_string(),
                };
                emit_pattern_destructure(r, r_expr, stmts, scope, r.span());
            }
        }
        _ => {}
    }
}

fn is_cheap_repeatable_path(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) => true,
        Expr::Field { base, field } if field == "first" || field == "rest" => {
            is_cheap_repeatable_path(base)
        }
        _ => false,
    }
}

/// Lift a Chialisp tail expression into flat Blue statements (`let`, `assert`, `if`, `fail`, `return`).
fn lift_tail_into_stmts(
    node: &ClspNode,
    stmts: &mut Vec<Stmt>,
    scope: &mut FnLiftScope<'_>,
) -> Result<(), String> {
    let sp = to_blue_span(node.span());

    // Unconditional trap `(x ...)` or `(err_helper ...)` -> `fail Tag;`
    if let Some(tag) = match_trap_call(node, scope.g) {
        stmts.push(Stmt::Fail { tag, span: sp });
        return Ok(());
    }

    if let ClspNode::Pair(head, rest, _) = node {
        let (args, tail) = rest.unpack_list();
        if tail.is_none() {
            match head.as_sym() {
                Some("assign") if args.len() >= 3 && args.len() % 2 == 1 => {
                    let mut idx = 0usize;
                    while idx + 1 < args.len() {
                        let val = lift_expr(args[idx + 1], scope)?;
                        bind_value_or_unused(args[idx], val, stmts, scope)?;
                        idx += 2;
                    }
                    return lift_tail_into_stmts(args[args.len() - 1], stmts, scope);
                }

                Some("let*") if args.len() == 2 => {
                    if let Some(bindings) = args[0].into_proper_list() {
                        for b in &bindings {
                            let Some(kv) = b.into_proper_list() else {
                                return Err("malformed `let*` binding pair".to_string());
                            };
                            if kv.len() != 2 {
                                return Err("`let*` binding expects `(pattern value)`".to_string());
                            }
                            let val = lift_expr(&kv[1], scope)?;
                            bind_value_or_unused(&kv[0], val, stmts, scope)?;
                        }
                        return lift_tail_into_stmts(args[1], stmts, scope);
                    }
                }

                Some("let") if args.len() == 2 => {
                    if let Some(bindings) = args[0].into_proper_list() {
                        // Evaluate all RHS expressions in the pre-`let` environment!
                        let mut evaluated = Vec::with_capacity(bindings.len());
                        for b in &bindings {
                            let Some(kv) = b.into_proper_list() else {
                                return Err("malformed `let` binding pair".to_string());
                            };
                            if kv.len() != 2 {
                                return Err("`let` binding expects `(pattern value)`".to_string());
                            }
                            evaluated.push((kv[0].clone(), lift_expr(&kv[1], scope)?));
                        }
                        for (pat, val) in evaluated {
                            bind_value_or_unused(&pat, val, stmts, scope)?;
                        }
                        return lift_tail_into_stmts(args[1], stmts, scope);
                    }
                }

                Some("if") if args.len() == 3 => {
                    let raw_cond = args[0];
                    let then_n = args[1];
                    let else_n = args[2];

                    // 1. Validation guard unnesting: `(if cond body (x "err"))` -> `assert cond, Err; body`
                    if let Some(tag) = match_trap_call(else_n, scope.g) {
                        let cond_bool = lift_bool_expr(raw_cond, scope)?;
                        emit_flattened_assert(cond_bool, tag, sp, stmts);
                        return lift_tail_into_stmts(then_n, stmts, scope);
                    }
                    // 2. Inverted validation guard: `(if bad_cond (x "err") body)` -> `assert !bad_cond, Err; body`
                    if let Some(tag) = match_trap_call(then_n, scope.g) {
                        let neg_bool = negate_bool_expr(lift_bool_expr(raw_cond, scope)?);
                        emit_flattened_assert(neg_bool, tag, sp, stmts);
                        return lift_tail_into_stmts(else_n, stmts, scope);
                    }

                    // 3. Structural list/option base-case inversion:
                    //    `(if xs recursive_branch base_branch)` where `xs` is a variable symbol ->
                    //    `if xs is nil { base_branch } recursive_branch`
                    //    so `blue-types` narrows `xs` and `infer_structural_list_decreases` / VCGen
                    //    detect the `if xs is nil` base guard automatically!
                    if let Some(raw_sym) = raw_cond.as_sym() {
                        if let Some(blue_var) = scope.env.get(raw_sym).cloned() {
                            let nil_cond = Expr::IsType {
                                expr: Box::new(Expr::Ident(blue_var)),
                                ty: TypeExpr::Nil,
                            };
                            let mut base_stmts = Vec::new();
                            let mut base_scope = scope.child_scope();
                            lift_tail_into_stmts(else_n, &mut base_stmts, &mut base_scope)?;
                            stmts.push(Stmt::If {
                                cond: nil_cond,
                                then_branch: base_stmts,
                                else_branch: None,
                                span: sp,
                            });
                            return lift_tail_into_stmts(then_n, stmts, scope);
                        }
                    }

                    let cond_expr = lift_bool_expr(raw_cond, scope)?;
                    let mut then_stmts = Vec::new();
                    let mut then_scope = scope.child_scope();
                    lift_tail_into_stmts(then_n, &mut then_stmts, &mut then_scope)?;

                    let mut else_stmts = Vec::new();
                    let mut else_scope = scope.child_scope();
                    lift_tail_into_stmts(else_n, &mut else_stmts, &mut else_scope)?;

                    stmts.push(Stmt::If {
                        cond: cond_expr,
                        then_branch: then_stmts,
                        else_branch: Some(else_stmts),
                        span: sp,
                    });
                    return Ok(());
                }

                _ => {}
            }
        }
    }

    let val = lift_expr(node, scope)?;
    // Unwrap trailing `Expr::Block { stmts: b_stmts, expr: tail }` cleanly into flat statements!
    if let Expr::Block {
        stmts: b_stmts,
        expr: tail,
    } = val
    {
        stmts.extend(b_stmts);
        stmts.push(Stmt::Return {
            value: Some(*tail),
            span: sp,
        });
    } else {
        stmts.push(Stmt::Return {
            value: Some(val),
            span: sp,
        });
    }
    Ok(())
}

fn bind_value_or_unused(
    pat: &ClspNode,
    val: Expr,
    stmts: &mut Vec<Stmt>,
    scope: &mut FnLiftScope<'_>,
) -> Result<(), String> {
    if pattern_has_live_bindings(pat) {
        emit_pattern_destructure(pat, val, stmts, scope, pat.span());
    } else {
        // Side-effecting void expression bound to `_` or `()` (e.g. `(assign _ (secp256k1_verify ...) ...)`)
        stmts.push(Stmt::Expr(val));
    }
    Ok(())
}

fn emit_flattened_assert(cond: Expr, tag: String, sp: Span, stmts: &mut Vec<Stmt>) {
    match cond {
        Expr::Binary {
            op: BinOp::LogAnd,
            left,
            right,
        } => {
            emit_flattened_assert(*left, tag.clone(), sp, stmts);
            emit_flattened_assert(*right, tag, sp, stmts);
        }
        Expr::Block {
            stmts: inner_stmts,
            expr: tail,
        } if matches!(tail.as_ref(), Expr::Bool(true)) => {
            stmts.extend(inner_stmts);
        }
        other => {
            stmts.push(Stmt::Assert {
                cond: other,
                fail_tag: Some(tag),
                span: sp,
            });
        }
    }
}

fn lift_bool_expr(node: &ClspNode, scope: &mut FnLiftScope<'_>) -> Result<Expr, String> {
    if let ClspNode::Pair(head, rest, _) = node {
        let (args, tail) = rest.unpack_list();
        if tail.is_none() {
            match head.as_sym() {
                Some("not") if args.len() == 1 => {
                    // `(not (secp256k1_verify|secp256r1_verify|bls_verify|bls_pairing_identity ...))`
                    if let Some(void_stmts) = try_lift_void_verifier_stmts(args[0], scope)? {
                        return Ok(Expr::Block {
                            stmts: void_stmts,
                            expr: Box::new(Expr::Bool(true)),
                        });
                    }
                    // `(not (l x))` -> `x is Bytes` (`!listp(x)` in 3 bytes!)
                    if let ClspNode::Pair(lh, lr, _) = args[0] {
                        let (largs, ltail) = lr.unpack_list();
                        if lh.as_sym() == Some("l") && ltail.is_none() && largs.len() == 1 {
                            let inner = lift_expr(largs[0], scope)?;
                            return Ok(Expr::IsType {
                                expr: Box::new(inner),
                                ty: TypeExpr::Named("Bytes".into()),
                            });
                        }
                    }
                    let inner_bool = lift_bool_expr(args[0], scope)?;
                    return Ok(negate_bool_expr(inner_bool));
                }
                Some("all") => {
                    if args.is_empty() {
                        return Ok(Expr::Bool(true));
                    }
                    let mut iter = args.iter();
                    let mut acc = lift_bool_expr(iter.next().unwrap(), scope)?;
                    for a in iter {
                        let rhs = lift_bool_expr(a, scope)?;
                        acc = Expr::Binary {
                            op: BinOp::LogAnd,
                            left: Box::new(acc),
                            right: Box::new(rhs),
                        };
                    }
                    return Ok(acc);
                }
                Some("any") => {
                    if args.is_empty() {
                        return Ok(Expr::Bool(false));
                    }
                    let mut iter = args.iter();
                    let mut acc = lift_bool_expr(iter.next().unwrap(), scope)?;
                    for a in iter {
                        let rhs = lift_bool_expr(a, scope)?;
                        acc = Expr::Binary {
                            op: BinOp::LogOr,
                            left: Box::new(acc),
                            right: Box::new(rhs),
                        };
                    }
                    return Ok(acc);
                }
                Some("l") if args.len() == 1 => {
                    // `(l x)` -> `!(x is Bytes)` (which `blue-hir` lowers directly to `(l x)` in 2 bytes!)
                    let inner = lift_expr(args[0], scope)?;
                    return Ok(Expr::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(Expr::IsType {
                            expr: Box::new(inner),
                            ty: TypeExpr::Named("Bytes".into()),
                        }),
                    });
                }
                Some("if") if args.len() == 3 => {
                    let c = lift_bool_expr(args[0], scope)?;
                    // Idiomatic Chialisp short-circuit `&&`: `(if cond rhs ())` -> `cond && rhs`!
                    if args[2].is_nil() {
                        let rhs = lift_bool_expr(args[1], scope)?;
                        return Ok(Expr::Binary {
                            op: BinOp::LogAnd,
                            left: Box::new(c),
                            right: Box::new(rhs),
                        });
                    }
                    // Idiomatic Chialisp short-circuit `||`: `(if cond 1 rhs)` -> `cond || rhs`!
                    if args[1].as_int() == Some(1) {
                        let rhs = lift_bool_expr(args[2], scope)?;
                        return Ok(Expr::Binary {
                            op: BinOp::LogOr,
                            left: Box::new(c),
                            right: Box::new(rhs),
                        });
                    }
                    let t = lift_bool_expr(args[1], scope)?;
                    let e = lift_bool_expr(args[2], scope)?;
                    return Ok(Expr::IfExpr {
                        cond: Box::new(c),
                        then_expr: Box::new(t),
                        else_expr: Box::new(e),
                    });
                }
                Some("=") | Some(">") | Some(">s") | Some("__blue_is_b32")
                | Some("__blue_is_int") => {
                    return lift_expr(node, scope);
                }
                _ => {}
            }
        }
    }

    let e = lift_expr(node, scope)?;
    Ok(ensure_bool_expr(e))
}

fn ensure_bool_expr(e: Expr) -> Expr {
    if is_syntactically_bool(&e) {
        e
    } else if matches!(e, Expr::Nil | Expr::Int(0)) {
        Expr::Bool(false)
    } else if matches!(e, Expr::Int(_)) {
        Expr::Bool(true)
    } else {
        // In `blue-hir`, `!(e is nil)` lowers directly to `e` with ZERO extra opcodes
        // while giving `blue-types` flow-sensitive non-nil narrowing!
        Expr::Unary {
            op: UnaryOp::Not,
            expr: Box::new(Expr::IsType {
                expr: Box::new(e),
                ty: TypeExpr::Nil,
            }),
        }
    }
}

fn is_syntactically_bool(e: &Expr) -> bool {
    match e {
        Expr::Bool(_) | Expr::IsType { .. } => true,
        Expr::Unary {
            op: UnaryOp::Not, ..
        } => true,
        Expr::Binary { op, .. } => matches!(
            op,
            BinOp::Eq
                | BinOp::Ne
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::Lt
                | BinOp::Le
                | BinOp::LogAnd
                | BinOp::LogOr
        ),
        Expr::Call { callee, .. } => matches!(callee.as_str(), "gt_bytes" | "deep_equal"),
        Expr::Block { expr, .. } => is_syntactically_bool(expr),
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => is_syntactically_bool(then_expr) && is_syntactically_bool(else_expr),
        _ => false,
    }
}

fn negate_bool_expr(e: Expr) -> Expr {
    match e {
        Expr::Bool(b) => Expr::Bool(!b),
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => *inner,
        Expr::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => Expr::Binary {
            op: BinOp::Ne,
            left,
            right,
        },
        Expr::Binary {
            op: BinOp::Ne,
            left,
            right,
        } => Expr::Binary {
            op: BinOp::Eq,
            left,
            right,
        },
        Expr::Binary {
            op: BinOp::Gt,
            left,
            right,
        } => Expr::Binary {
            op: BinOp::Le,
            left,
            right,
        },
        Expr::Binary {
            op: BinOp::Lt,
            left,
            right,
        } => Expr::Binary {
            op: BinOp::Ge,
            left,
            right,
        },
        other => Expr::Unary {
            op: UnaryOp::Not,
            expr: Box::new(other),
        },
    }
}

fn try_lift_void_verifier_stmts(
    node: &ClspNode,
    scope: &mut FnLiftScope<'_>,
) -> Result<Option<Vec<Stmt>>, String> {
    let ClspNode::Pair(head, rest, _) = node else {
        return Ok(None);
    };
    let (args, tail) = rest.unpack_list();
    if tail.is_some() {
        return Ok(None);
    }
    match head.as_sym() {
        Some(
            v @ ("secp256k1_verify" | "secp256r1_verify" | "bls_verify" | "bls_pairing_identity"),
        ) => {
            let mut largs = Vec::with_capacity(args.len());
            for a in args {
                largs.push(lift_expr(a, scope)?);
            }
            Ok(Some(vec![Stmt::Expr(Expr::Call {
                callee: v.to_string(),
                args: largs,
            })]))
        }
        Some("verify") if args.len() >= 2 => {
            let mut largs = Vec::with_capacity(args.len());
            for a in args {
                largs.push(lift_expr(a, scope)?);
            }
            Ok(Some(vec![Stmt::Expr(Expr::Call {
                callee: "clvm_verify".to_string(),
                args: largs,
            })]))
        }
        Some("softfork") if args.len() == 4 => try_lift_eip712_keccak_softfork(&args, scope),
        _ => Ok(None),
    }
}

/// Recognize mainnet EIP-712 `keccak256` softfork guard:
/// `(softfork cost (q . 1) (mod (p1 ... pk) (if <keccak_checks> () (x))) (list a1 ... ak))`
/// and lift directly into `keccak256_verify(preimage, expected);` statements!
fn try_lift_eip712_keccak_softfork(
    args: &[&ClspNode],
    scope: &mut FnLiftScope<'_>,
) -> Result<Option<Vec<Stmt>>, String> {
    let Some(mod_items) = args[2].into_proper_list() else {
        return Ok(None);
    };
    if mod_items.len() != 3 || mod_items[0].as_sym() != Some("mod") {
        return Ok(None);
    }
    let Some(param_nodes) = mod_items[1].into_proper_list() else {
        return Ok(None);
    };
    let Some(arg_list_items) = args[3].into_proper_list() else {
        return Ok(None);
    };
    if arg_list_items.is_empty() || arg_list_items[0].as_sym() != Some("list") {
        return Ok(None);
    }
    let actual_args = &arg_list_items[1..];
    if param_nodes.len() != actual_args.len() {
        return Ok(None);
    }

    let Some(if_items) = mod_items[2].into_proper_list() else {
        return Ok(None);
    };
    if if_items.len() != 4 || if_items[0].as_sym() != Some("if") || !if_items[2].is_nil() {
        return Ok(None);
    }

    let mut sub_map: BTreeMap<String, ClspNode> = BTreeMap::new();
    for (p, a) in param_nodes.iter().zip(actual_args.iter()) {
        let Some(pname) = p.as_sym() else {
            return Ok(None);
        };
        sub_map.insert(pname.to_string(), a.clone());
    }

    let mut checks = Vec::new();
    if !collect_keccak_eq_checks(&if_items[1], &sub_map, &mut checks) || checks.is_empty() {
        return Ok(None);
    }

    let mut out_stmts = Vec::with_capacity(checks.len());
    for (preimage_parts, expected_node) in checks {
        let preimage_expr = if preimage_parts.len() == 1 {
            lift_expr(&preimage_parts[0], scope)?
        } else {
            let mut lifted_parts = Vec::with_capacity(preimage_parts.len());
            for p in &preimage_parts {
                lifted_parts.push(lift_expr(p, scope)?);
            }
            Expr::Call {
                callee: "concat".to_string(),
                args: lifted_parts,
            }
        };
        let expected_expr = lift_expr(&expected_node, scope)?;
        out_stmts.push(Stmt::Expr(Expr::Call {
            callee: "keccak256_verify".to_string(),
            args: vec![preimage_expr, expected_expr],
        }));
    }
    Ok(Some(out_stmts))
}

fn collect_keccak_eq_checks(
    cond: &ClspNode,
    sub_map: &BTreeMap<String, ClspNode>,
    out: &mut Vec<(Vec<ClspNode>, ClspNode)>,
) -> bool {
    let Some(items) = cond.into_proper_list() else {
        return false;
    };
    if items.is_empty() {
        return false;
    }
    match items[0].as_sym() {
        Some("all") => items[1..]
            .iter()
            .all(|c| collect_keccak_eq_checks(c, sub_map, out)),
        Some("=") if items.len() == 3 => {
            if let Some(kargs) = extract_keccak_args(&items[1], sub_map) {
                out.push((kargs, subst_clsp_syms(&items[2], sub_map)));
                true
            } else if let Some(kargs) = extract_keccak_args(&items[2], sub_map) {
                out.push((kargs, subst_clsp_syms(&items[1], sub_map)));
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

fn extract_keccak_args(
    node: &ClspNode,
    sub_map: &BTreeMap<String, ClspNode>,
) -> Option<Vec<ClspNode>> {
    let items = node.into_proper_list()?;
    if items.len() >= 2 && items[0].as_sym() == Some("keccak256") {
        Some(
            items[1..]
                .iter()
                .map(|a| subst_clsp_syms(a, sub_map))
                .collect(),
        )
    } else {
        None
    }
}

fn subst_clsp_syms(node: &ClspNode, sub_map: &BTreeMap<String, ClspNode>) -> ClspNode {
    match node {
        ClspNode::Atom(ClspAtom::Sym(s), _) => {
            sub_map.get(s).cloned().unwrap_or_else(|| node.clone())
        }
        ClspNode::Pair(h, r, sp) => {
            if h.as_sym() == Some("q") {
                return node.clone();
            }
            ClspNode::pair(
                subst_clsp_syms(h, sub_map),
                subst_clsp_syms(r, sub_map),
                *sp,
            )
        }
        _ => node.clone(),
    }
}

fn lift_const_value(
    node: &ClspNode,
    scope: &mut FnLiftScope<'_>,
) -> Result<(Expr, TypeExpr), String> {
    match node {
        ClspNode::Atom(ClspAtom::Hex(bytes), _) => {
            if bytes.is_empty() {
                return Ok((Expr::Str(String::new()), TypeExpr::Named("Bytes".into())));
            }
            if bytes.len() == 32 {
                return Ok((
                    Expr::Bytes(bytes.clone()),
                    TypeExpr::Named("Bytes32".into()),
                ));
            }
            if bytes.len() == 48 {
                return Ok((
                    Expr::Bytes(bytes.clone()),
                    TypeExpr::Named("Bytes48".into()),
                ));
            }
            if bytes.len() >= 8 || bytes.starts_with(&[0x00]) {
                return Ok((Expr::Bytes(bytes.clone()), TypeExpr::Named("Bytes".into())));
            }
            // Short non-`00` hex literal (`0xcb`, `0x13`):
            // If MSB >= 0x80 (like `0xcb`), it is an unsigned byte constant (`const X: Bytes = 203;`);
            // if MSB < 0x80 (like `0x13`), its signed & unsigned CLVM encodings are identical (`Int`).
            let mut u = 0i128;
            for &b in bytes {
                u = (u << 8) | (b as i128);
            }
            if bytes[0] >= 0x80 {
                Ok((Expr::Int(u), TypeExpr::Named("Bytes".into())))
            } else {
                Ok((Expr::Int(u), TypeExpr::Named("Int".into())))
            }
        }
        ClspNode::Atom(ClspAtom::Str(_), _) => {
            let e = lift_expr(node, scope)?;
            Ok((e, TypeExpr::Named("Bytes".into())))
        }
        _ => {
            let e = lift_expr(node, scope)?;
            let ty = match &e {
                Expr::Int(_) | Expr::BigInt { .. } => TypeExpr::Named("Int".into()),
                Expr::Bytes(b) if b.len() == 32 => TypeExpr::Named("Bytes32".into()),
                Expr::Bytes(b) if b.len() == 48 => TypeExpr::Named("Bytes48".into()),
                Expr::Bytes(_) | Expr::Str(_) => TypeExpr::Named("Bytes".into()),
                Expr::Bool(_) => TypeExpr::Named("Bool".into()),
                Expr::Nil => TypeExpr::Nil,
                _ => TypeExpr::Named("Any".into()),
            };
            Ok((e, ty))
        }
    }
}

fn lift_expr(node: &ClspNode, scope: &mut FnLiftScope<'_>) -> Result<Expr, String> {
    let sp = to_blue_span(node.span());

    // 1. Check if `node` constructs a Chia consensus condition `(list OP ...)` / `(c OP ...)`!
    if let Some(cond_expr) = try_lift_condition_struct(node, scope)? {
        return Ok(cond_expr);
    }

    // 2. Unconditional trap `(x ...)` or `(err_helper ...)` in expression position -> `{ fail Tag; }`
    if let Some(tag) = match_trap_call(node, scope.g) {
        return Ok(Expr::Block {
            stmts: vec![Stmt::Fail { tag, span: sp }],
            expr: Box::new(Expr::Nil),
        });
    }

    // 3. Void crypto verifier / EIP-712 softfork in value position -> `{ verifier(...); nil }`
    if let Some(mut vstmts) = try_lift_void_verifier_stmts(node, scope)? {
        return Ok(Expr::Block {
            stmts: std::mem::take(&mut vstmts),
            expr: Box::new(Expr::Nil),
        });
    }

    match node {
        ClspNode::Atom(ClspAtom::Nil, _) => Ok(Expr::Nil),
        ClspNode::Atom(ClspAtom::Int(v), _) => Ok(Expr::Int(*v)),
        ClspNode::Atom(ClspAtom::BigInt { bytes, text }, _) => Ok(Expr::BigInt {
            bytes: bytes.clone(),
            text: text.clone(),
        }),
        ClspNode::Atom(ClspAtom::Hex(bytes), _) => Ok(lift_hex_atom_expr(bytes)),
        ClspNode::Atom(ClspAtom::Str(s), _) => Ok(lift_string_atom_expr(s)),
        ClspNode::Atom(ClspAtom::Sym(raw), _) => {
            if raw == "nil" {
                return Ok(Expr::Nil);
            }
            if let Some(local) = scope.env.get(raw) {
                return Ok(Expr::Ident(local.clone()));
            }
            if let Some(cname) = scope.g.const_name_map.get(raw) {
                return Ok(Expr::Ident(cname.clone()));
            }
            if let Some(fsig) = scope.g.fn_sigs.get(raw) {
                return Ok(Expr::Ident(fsig.blue_name.clone()));
            }
            if matches!(
                raw.as_str(),
                "MSG_COIN_TO_COIN"
                    | "MSG_PUZZLE_TO_COIN"
                    | "MSG_PUZZLE_TO_PUZZLE"
                    | "H_NIL"
                    | "SINGLETON_MOD_HASH"
                    | "SINGLETON_LAUNCHER_HASH"
                    | "CAT_MOD_HASH"
            ) {
                return Ok(Expr::Ident(raw.clone()));
            }
            Err(format!(
                "unbound Chialisp symbol '{raw}' at {}:{}",
                node.span().line,
                node.span().col
            ))
        }

        ClspNode::Pair(head, rest, _) => {
            // Quoted literal `(q . X)`
            if head.as_sym() == Some("q") {
                return Ok(lift_quoted_datum(rest));
            }

            let (raw_args, improper_tail) = rest.unpack_list();
            if improper_tail.is_some() {
                return Err(format!(
                    "improper operator call at {}:{}",
                    node.span().line,
                    node.span().col
                ));
            }

            // First-class expression in operator position: `((f pair) a b)`
            let Some(op_name) = head.as_sym() else {
                let callee_e = lift_expr(head, scope)?;
                let mut call_items = Vec::with_capacity(raw_args.len());
                for a in raw_args {
                    call_items.push(ListItem::Elem(lift_expr(a, scope)?));
                }
                return Ok(Expr::Invoke {
                    callee: Box::new(callee_e),
                    args: call_items,
                });
            };

            lift_operator_or_call(op_name, &raw_args, node, scope)
        }
    }
}

fn lift_hex_atom_expr(bytes: &[u8]) -> Expr {
    if bytes.is_empty() {
        return Expr::Nil;
    }
    if bytes.len() >= 8 || bytes.starts_with(&[0x00]) {
        return Expr::Bytes(bytes.to_vec());
    }
    // Short non-`00`-prefixed hex literal (`< 8` bytes):
    // In `blue-syntax`'s lexer, `0x...` with `< 16` hex digits and no leading `00` lexes as `IntLit`.
    // Using `decode_clvm_int(bytes)` guarantees the exact minimal CLVM atom bytes!
    let signed_v = decode_clvm_int(bytes);
    if bytes[0] >= 0x80 {
        Expr::Cast {
            expr: Box::new(Expr::Int(signed_v)),
            ty: TypeExpr::Named("Bytes".into()),
        }
    } else {
        Expr::Int(signed_v)
    }
}

fn lift_string_atom_expr(s: &str) -> Expr {
    let all_safe_ascii = s
        .chars()
        .all(|c| matches!(c, '\n' | '\t') || (' '..='~').contains(&c));
    if all_safe_ascii {
        Expr::Str(s.to_string())
    } else {
        lift_hex_atom_expr(s.as_bytes())
    }
}

fn lift_quoted_datum(datum: &ClspNode) -> Expr {
    match datum {
        ClspNode::Atom(ClspAtom::Nil, _) => Expr::Nil,
        ClspNode::Atom(ClspAtom::Int(v), _) => Expr::Int(*v),
        ClspNode::Atom(ClspAtom::BigInt { bytes, text }, _) => Expr::BigInt {
            bytes: bytes.clone(),
            text: text.clone(),
        },
        ClspNode::Atom(ClspAtom::Hex(bytes), _) => lift_hex_atom_expr(bytes),
        ClspNode::Atom(ClspAtom::Str(s), _) | ClspNode::Atom(ClspAtom::Sym(s), _) => {
            lift_string_atom_expr(s)
        }
        ClspNode::Pair(_, _, _) => {
            let (items, tail) = datum.unpack_list();
            if tail.is_none() {
                Expr::ListLit(
                    items
                        .into_iter()
                        .map(|it| ListItem::Elem(lift_quoted_datum(it)))
                        .collect(),
                )
            } else {
                let ClspNode::Pair(l, r, _) = datum else {
                    unreachable!()
                };
                Expr::Tuple(vec![lift_quoted_datum(l), lift_quoted_datum(r)])
            }
        }
    }
}

fn lift_operator_or_call(
    op_name: &str,
    raw_args: &[&ClspNode],
    full_node: &ClspNode,
    scope: &mut FnLiftScope<'_>,
) -> Result<Expr, String> {
    let sp = to_blue_span(full_node.span());

    // Split `&rest` call suffix if present: `(callee a0 ... aj &rest tail_expr)`
    let (pos_args, amp_rest) = split_amp_rest_args(raw_args)?;

    // Check if `op_name` is a local bound variable (e.g. closure or program param called directly!)
    if scope.env.contains_key(op_name) {
        let blue_callee = scope.env[op_name].clone();
        let mut items = Vec::with_capacity(pos_args.len() + usize::from(amp_rest.is_some()));
        for a in &pos_args {
            items.push(ListItem::Elem(lift_expr(a, scope)?));
        }
        if let Some(re) = amp_rest {
            items.push(ListItem::Spread(lift_expr(re, scope)?));
        }
        return Ok(Expr::Invoke {
            callee: Box::new(Expr::Ident(blue_callee)),
            args: items,
        });
    }

    // Check if `op_name` is a module `defun` helper
    if let Some(fsig) = scope.g.fn_sigs.get(op_name).cloned() {
        return lift_module_fn_call(&fsig, &pos_args, amp_rest, sp, scope);
    }

    match op_name {
        // Scoped bindings & conditionals in expression context -> `Expr::Block` / `Expr::IfExpr` (NEVER `Stmt::Return`!)
        "assign" if pos_args.len() >= 3 && pos_args.len() % 2 == 1 && amp_rest.is_none() => {
            let mut sub_scope = scope.child_scope();
            let mut b_stmts = Vec::new();
            let mut idx = 0usize;
            while idx + 1 < pos_args.len() {
                let val = lift_expr(pos_args[idx + 1], &mut sub_scope)?;
                bind_value_or_unused(pos_args[idx], val, &mut b_stmts, &mut sub_scope)?;
                idx += 2;
            }
            let tail = lift_expr(pos_args[pos_args.len() - 1], &mut sub_scope)?;
            scope.synth_counter = sub_scope.synth_counter;
            Ok(wrap_stmts_and_tail(b_stmts, tail))
        }
        "let*" if pos_args.len() == 2 && amp_rest.is_none() => {
            let bindings = pos_args[0]
                .into_proper_list()
                .ok_or_else(|| "malformed `let*` bindings".to_string())?;
            let mut sub_scope = scope.child_scope();
            let mut b_stmts = Vec::new();
            for b in &bindings {
                let kv = b
                    .into_proper_list()
                    .ok_or_else(|| "malformed `let*` pair".to_string())?;
                if kv.len() != 2 {
                    return Err("`let*` binding expects `(pattern value)`".to_string());
                }
                let val = lift_expr(&kv[1], &mut sub_scope)?;
                bind_value_or_unused(&kv[0], val, &mut b_stmts, &mut sub_scope)?;
            }
            let tail = lift_expr(pos_args[1], &mut sub_scope)?;
            scope.synth_counter = sub_scope.synth_counter;
            Ok(wrap_stmts_and_tail(b_stmts, tail))
        }
        "let" if pos_args.len() == 2 && amp_rest.is_none() => {
            let bindings = pos_args[0]
                .into_proper_list()
                .ok_or_else(|| "malformed `let` bindings".to_string())?;
            let mut sub_scope = scope.child_scope();
            let mut evaluated = Vec::with_capacity(bindings.len());
            for b in &bindings {
                let kv = b
                    .into_proper_list()
                    .ok_or_else(|| "malformed `let` pair".to_string())?;
                if kv.len() != 2 {
                    return Err("`let` binding expects `(pattern value)`".to_string());
                }
                evaluated.push((kv[0].clone(), lift_expr(&kv[1], &mut sub_scope)?));
            }
            let mut b_stmts = Vec::new();
            for (pat, val) in evaluated {
                bind_value_or_unused(&pat, val, &mut b_stmts, &mut sub_scope)?;
            }
            let tail = lift_expr(pos_args[1], &mut sub_scope)?;
            scope.synth_counter = sub_scope.synth_counter;
            Ok(wrap_stmts_and_tail(b_stmts, tail))
        }
        "if" if pos_args.len() == 3 && amp_rest.is_none() => {
            if let Some(tag) = match_trap_call(pos_args[2], scope.g) {
                let cond_bool = lift_bool_expr(pos_args[0], scope)?;
                let mut b_stmts = Vec::new();
                emit_flattened_assert(cond_bool, tag, sp, &mut b_stmts);
                let tail = lift_expr(pos_args[1], scope)?;
                return Ok(wrap_stmts_and_tail(b_stmts, tail));
            }
            if let Some(tag) = match_trap_call(pos_args[1], scope.g) {
                let neg_bool = negate_bool_expr(lift_bool_expr(pos_args[0], scope)?);
                let mut b_stmts = Vec::new();
                emit_flattened_assert(neg_bool, tag, sp, &mut b_stmts);
                let tail = lift_expr(pos_args[2], scope)?;
                return Ok(wrap_stmts_and_tail(b_stmts, tail));
            }
            let cond = lift_bool_expr(pos_args[0], scope)?;
            let mut t_scope = scope.child_scope();
            let t = lift_expr(pos_args[1], &mut t_scope)?;
            scope.synth_counter = t_scope.synth_counter;
            let mut e_scope = scope.child_scope();
            let e = lift_expr(pos_args[2], &mut e_scope)?;
            scope.synth_counter = e_scope.synth_counter;
            Ok(Expr::IfExpr {
                cond: Box::new(cond),
                then_expr: Box::new(t),
                else_expr: Box::new(e),
            })
        }

        // Canonical pre-recognized stdlib predicates (`b32`, `canon_int`)
        "__blue_is_b32" if pos_args.len() == 1 => Ok(Expr::IsType {
            expr: Box::new(lift_expr(pos_args[0], scope)?),
            ty: TypeExpr::Named("Bytes32".into()),
        }),
        "__blue_is_int" if pos_args.len() == 1 => Ok(Expr::IsType {
            expr: Box::new(lift_expr(pos_args[0], scope)?),
            ty: TypeExpr::Named("Int".into()),
        }),

        // Pair / list projections (`(f (divmod a b))` -> `a / b`, `(r (divmod a b))` -> `a % b`)
        "f" if pos_args.len() == 1 => {
            if let Some((num, den)) = match_divmod_call(pos_args[0]) {
                return Ok(Expr::Binary {
                    op: BinOp::Div,
                    left: Box::new(lift_expr(num, scope)?),
                    right: Box::new(lift_expr(den, scope)?),
                });
            }
            Ok(Expr::Field {
                base: Box::new(lift_expr(pos_args[0], scope)?),
                field: "first".to_string(),
            })
        }
        "r" if pos_args.len() == 1 => {
            if let Some((num, den)) = match_divmod_call(pos_args[0]) {
                return Ok(Expr::Binary {
                    op: BinOp::Mod,
                    left: Box::new(lift_expr(num, scope)?),
                    right: Box::new(lift_expr(den, scope)?),
                });
            }
            Ok(Expr::Field {
                base: Box::new(lift_expr(pos_args[0], scope)?),
                field: "rest".to_string(),
            })
        }

        // Cons & list constructors
        "list" => {
            let mut items = Vec::with_capacity(pos_args.len() + usize::from(amp_rest.is_some()));
            for a in &pos_args {
                items.push(ListItem::Elem(lift_expr(a, scope)?));
            }
            if let Some(re) = amp_rest {
                items.push(ListItem::Spread(lift_expr(re, scope)?));
            }
            Ok(Expr::ListLit(items))
        }
        "c" if pos_args.len() == 2 => {
            if pos_args[1].is_nil() {
                return Ok(Expr::ListLit(vec![ListItem::Elem(lift_expr(
                    pos_args[0],
                    scope,
                )?)]));
            }
            let head_e = lift_expr(pos_args[0], scope)?;
            let tail_e = lift_expr(pos_args[1], scope)?;
            match tail_e {
                Expr::ListLit(mut items) => {
                    items.insert(0, ListItem::Elem(head_e));
                    Ok(Expr::ListLit(items))
                }
                Expr::Nil => Ok(Expr::ListLit(vec![ListItem::Elem(head_e)])),
                other => {
                    // When `head_e` is a Chia condition struct (`CreateCoin`, `AssertMyAmount`, etc.),
                    // `(c cond rest_conds)` is idiomatic `[cond, ...rest_conds]`; otherwise `(head_e, other)`
                    // (`Expr::Tuple`) supports both `(T, List<T>)` AND improper pairs `(Bytes32, Bytes32)`!
                    let head_is_cond = matches!(
                        &head_e,
                        Expr::StructInit { name, .. } if blue_types::condition_capability(name).is_some()
                    );
                    if head_is_cond {
                        Ok(Expr::ListLit(vec![
                            ListItem::Elem(head_e),
                            ListItem::Spread(other),
                        ]))
                    } else {
                        Ok(Expr::Tuple(vec![head_e, other]))
                    }
                }
            }
        }

        // Dynamic program application `(a PROG ENV)`
        "a" if pos_args.len() == 2 => {
            let prog = lift_expr(pos_args[0], scope)?;
            let call_items = unpack_clvm_apply_args(pos_args[1], scope)?;
            Ok(Expr::Invoke {
                callee: Box::new(prog),
                args: call_items,
            })
        }

        // Closures: Chialisp 23/26 `(lambda ...)` and inline `(mod (p1 ...) body)`
        "lambda" if pos_args.len() == 2 => lift_lambda_expr(pos_args[0], pos_args[1], scope),
        "mod" if pos_args.len() >= 2 && !(pos_args.len() == 2 && looks_like_numeric_mod(&pos_args)) => {
            lift_lambda_expr(pos_args[0], pos_args[pos_args.len() - 1], scope)
        }

        // Arithmetic & Bitwise operators
        "+" => {
            if pos_args.is_empty() {
                return Ok(Expr::Int(0));
            }
            let mut acc = lift_expr(pos_args[0], scope)?;
            for a in &pos_args[1..] {
                acc = Expr::Binary {
                    op: BinOp::Add,
                    left: Box::new(acc),
                    right: Box::new(lift_expr(a, scope)?),
                };
            }
            Ok(acc)
        }
        "-" if !pos_args.is_empty() => {
            if pos_args.len() == 1 {
                if let Some(iv) = pos_args[0].as_int() {
                    return Ok(Expr::Int(-iv));
                }
                return Ok(Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(lift_expr(pos_args[0], scope)?),
                });
            }
            let mut acc = lift_expr(pos_args[0], scope)?;
            for a in &pos_args[1..] {
                acc = Expr::Binary {
                    op: BinOp::Sub,
                    left: Box::new(acc),
                    right: Box::new(lift_expr(a, scope)?),
                };
            }
            Ok(acc)
        }
        "*" => {
            if pos_args.is_empty() {
                return Ok(Expr::Int(1));
            }
            let mut acc = lift_expr(pos_args[0], scope)?;
            for a in &pos_args[1..] {
                acc = Expr::Binary {
                    op: BinOp::Mul,
                    left: Box::new(acc),
                    right: Box::new(lift_expr(a, scope)?),
                };
            }
            Ok(acc)
        }
        "/" if pos_args.len() == 2 => Ok(Expr::Binary {
            op: BinOp::Div,
            left: Box::new(lift_expr(pos_args[0], scope)?),
            right: Box::new(lift_expr(pos_args[1], scope)?),
        }),
        "%" | "mod" if pos_args.len() == 2 => Ok(Expr::Binary {
            op: BinOp::Mod,
            left: Box::new(lift_expr(pos_args[0], scope)?),
            right: Box::new(lift_expr(pos_args[1], scope)?),
        }),
        "ash" if pos_args.len() == 2 => {
            let lhs = lift_expr(pos_args[0], scope)?;
            if let Some(shift) = eval_simple_clsp_int(pos_args[1], scope.g.known_int_consts) {
                if shift < 0 {
                    return Ok(Expr::Binary {
                        op: BinOp::Shr,
                        left: Box::new(lhs),
                        right: Box::new(Expr::Int(-shift)),
                    });
                }
            }
            Ok(Expr::Binary {
                op: BinOp::Shl,
                left: Box::new(lhs),
                right: Box::new(lift_expr(pos_args[1], scope)?),
            })
        }
        "lsh" if pos_args.len() == 2 => {
            let lhs = lift_expr(pos_args[0], scope)?;
            if let Some(shift) = eval_simple_clsp_int(pos_args[1], scope.g.known_int_consts) {
                if shift <= 0 {
                    return Ok(Expr::Binary {
                        op: BinOp::UShr,
                        left: Box::new(lhs),
                        right: Box::new(Expr::Int(-shift)),
                    });
                }
            }
            let rhs = lift_expr(pos_args[1], scope)?;
            Ok(Expr::Binary {
                op: BinOp::UShr,
                left: Box::new(lhs),
                right: Box::new(Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(rhs),
                }),
            })
        }
        "logand" => {
            if pos_args.is_empty() {
                return Ok(Expr::Int(-1));
            }
            let mut acc = lift_expr(pos_args[0], scope)?;
            for a in &pos_args[1..] {
                acc = Expr::Binary {
                    op: BinOp::BitAnd,
                    left: Box::new(acc),
                    right: Box::new(lift_expr(a, scope)?),
                };
            }
            Ok(acc)
        }
        "logior" => {
            if pos_args.is_empty() {
                return Ok(Expr::Int(0));
            }
            let mut acc = lift_expr(pos_args[0], scope)?;
            for a in &pos_args[1..] {
                acc = Expr::Binary {
                    op: BinOp::BitOr,
                    left: Box::new(acc),
                    right: Box::new(lift_expr(a, scope)?),
                };
            }
            Ok(acc)
        }
        "logxor" => {
            if pos_args.is_empty() {
                return Ok(Expr::Int(0));
            }
            let mut acc = lift_expr(pos_args[0], scope)?;
            for a in &pos_args[1..] {
                acc = Expr::Binary {
                    op: BinOp::BitXor,
                    left: Box::new(acc),
                    right: Box::new(lift_expr(a, scope)?),
                };
            }
            Ok(acc)
        }
        "lognot" if pos_args.len() == 1 => Ok(Expr::Call {
            callee: "lognot".to_string(),
            args: vec![lift_expr(pos_args[0], scope)?],
        }),

        // Comparisons & Boolean predicates
        "=" if pos_args.len() == 2 => Ok(Expr::Binary {
            op: BinOp::Eq,
            left: Box::new(lift_expr(pos_args[0], scope)?),
            right: Box::new(lift_expr(pos_args[1], scope)?),
        }),
        ">" if pos_args.len() == 2 => Ok(Expr::Binary {
            op: BinOp::Gt,
            left: Box::new(lift_expr(pos_args[0], scope)?),
            right: Box::new(lift_expr(pos_args[1], scope)?),
        }),
        ">s" if pos_args.len() == 2 => Ok(Expr::Call {
            callee: "gt_bytes".to_string(),
            args: vec![
                lift_expr(pos_args[0], scope)?,
                lift_expr(pos_args[1], scope)?,
            ],
        }),
        "not" | "all" | "any" | "l" => lift_bool_expr(full_node, scope),

        // Canonical Chia tree-hashing & currying idioms
        "sha256tree" | "sha256tree1" if pos_args.len() == 1 => Ok(Expr::Call {
            callee: "tree_hash".to_string(),
            args: vec![lift_expr(pos_args[0], scope)?],
        }),
        "sha256tree_atom" if pos_args.len() == 1 => Ok(Expr::Call {
            callee: "tree_hash_atom".to_string(),
            args: vec![lift_expr(pos_args[0], scope)?],
        }),
        "sha256tree_pair" if pos_args.len() == 2 => Ok(Expr::Call {
            callee: "tree_hash_pair".to_string(),
            args: vec![
                lift_expr(pos_args[0], scope)?,
                lift_expr(pos_args[1], scope)?,
            ],
        }),
        "sha256" => {
            // `(sha256 1 x)` -> `tree_hash_atom(x)`!
            if pos_args.len() == 2
                && eval_simple_clsp_int(pos_args[0], scope.g.known_int_consts) == Some(1)
            {
                return Ok(Expr::Call {
                    callee: "tree_hash_atom".to_string(),
                    args: vec![lift_expr(pos_args[1], scope)?],
                });
            }
            // `(sha256 2 l r)` -> `tree_hash_pair(l, r)`!
            if pos_args.len() == 3
                && eval_simple_clsp_int(pos_args[0], scope.g.known_int_consts) == Some(2)
            {
                return Ok(Expr::Call {
                    callee: "tree_hash_pair".to_string(),
                    args: vec![
                        lift_expr(pos_args[1], scope)?,
                        lift_expr(pos_args[2], scope)?,
                    ],
                });
            }
            if pos_args.is_empty() {
                return Ok(Expr::Call {
                    callee: "sha256".to_string(),
                    args: vec![Expr::Str(String::new())],
                });
            }
            let mut largs = Vec::with_capacity(pos_args.len());
            for a in &pos_args {
                largs.push(lift_expr(a, scope)?);
            }
            Ok(Expr::Call {
                callee: "sha256".to_string(),
                args: largs,
            })
        }
        "curry_hashes" if !pos_args.is_empty() => {
            let mod_h = lift_expr(pos_args[0], scope)?;
            let mut hashes = Vec::with_capacity(pos_args.len() - 1 + usize::from(amp_rest.is_some()));
            for h in &pos_args[1..] {
                hashes.push(ListItem::Elem(lift_expr(h, scope)?));
            }
            if let Some(re) = amp_rest {
                hashes.push(ListItem::Spread(lift_expr(re, scope)?));
            }
            Ok(Expr::Call {
                callee: "curry_tree_hash".to_string(),
                args: vec![mod_h, Expr::ListLit(hashes)],
            })
        }
        "curry_hashes_inline" if pos_args.len() == 2 => {
            let mod_h = lift_expr(pos_args[0], scope)?;
            let hashes = lift_expr(pos_args[1], scope)?;
            Ok(Expr::Call {
                callee: "curry_tree_hash".to_string(),
                args: vec![mod_h, hashes],
            })
        }
        "puzzle-hash-of-curried-function" if !pos_args.is_empty() => {
            // Classic `curry-and-treehash.clinc` takes curried parameter hashes in REVERSE order!
            let mod_h = lift_expr(pos_args[0], scope)?;
            let mut hashes = Vec::with_capacity(pos_args.len() - 1);
            for h in pos_args[1..].iter().rev() {
                hashes.push(ListItem::Elem(lift_expr(h, scope)?));
            }
            Ok(Expr::Call {
                callee: "curry_tree_hash".to_string(),
                args: vec![mod_h, Expr::ListLit(hashes)],
            })
        }
        "concat" => {
            if pos_args.is_empty() {
                return Ok(Expr::Str(String::new()));
            }
            let mut largs = Vec::with_capacity(pos_args.len());
            for a in &pos_args {
                largs.push(lift_expr(a, scope)?);
            }
            Ok(Expr::Call {
                callee: "concat".to_string(),
                args: largs,
            })
        }

        "verify" if pos_args.len() >= 2 => {
            let mut largs = Vec::with_capacity(pos_args.len());
            for a in &pos_args {
                largs.push(lift_expr(a, scope)?);
            }
            Ok(Expr::Call {
                callee: "clvm_verify".to_string(),
                args: largs,
            })
        }

        // Standard Blue intrinsics (`coinid`, `strlen`, `substr`, `divmod`, `modpow`, `point_add`, `pubkey_for_exp`, `g1_*`, `g2_*`, `curry`, etc.)
        other if lookup_builtin(other).is_some() => {
            let mut largs = Vec::with_capacity(pos_args.len());
            for a in &pos_args {
                largs.push(lift_expr(a, scope)?);
            }
            Ok(Expr::Call {
                callee: other.to_string(),
                args: largs,
            })
        }

        // External (unbundled) library helper call when `--bundle-includes` is disabled
        other => {
            let clean_callee = sanitize_fn_ident(other);
            let mut largs = Vec::with_capacity(pos_args.len());
            for a in &pos_args {
                largs.push(lift_expr(a, scope)?);
            }
            Ok(Expr::Call {
                callee: clean_callee,
                args: largs,
            })
        }
    }
}

fn lift_module_fn_call(
    fsig: &FnParamSig,
    pos_args: &[&ClspNode],
    amp_rest: Option<&ClspNode>,
    _sp: Span,
    scope: &mut FnLiftScope<'_>,
) -> Result<Expr, String> {
    let mut lifted_pos = Vec::with_capacity(pos_args.len());
    for a in pos_args {
        lifted_pos.push(lift_expr(a, scope)?);
    }

    match (fsig.has_rest_tail, amp_rest) {
        (false, None) => Ok(Expr::Call {
            callee: fsig.blue_name.clone(),
            args: lifted_pos,
        }),
        (true, None) => {
            // Pack trailing extra arguments into a list for the variadic helper's `rest` parameter!
            let fixed_n = fsig.fixed_count.min(lifted_pos.len());
            let mut final_args: Vec<Expr> = lifted_pos[..fixed_n].to_vec();
            let rest_items: Vec<ListItem> = lifted_pos[fixed_n..]
                .iter()
                .cloned()
                .map(ListItem::Elem)
                .collect();
            let tail_arg = if rest_items.is_empty() {
                Expr::Nil
            } else {
                Expr::ListLit(rest_items)
            };
            final_args.push(tail_arg);
            Ok(Expr::Call {
                callee: fsig.blue_name.clone(),
                args: final_args,
            })
        }
        (true, Some(re)) => {
            let re_expr = lift_expr(re, scope)?;
            let fixed_n = fsig.fixed_count.min(lifted_pos.len());
            let mut final_args: Vec<Expr> = lifted_pos[..fixed_n].to_vec();
            if lifted_pos.len() > fixed_n {
                let mut items: Vec<ListItem> = lifted_pos[fixed_n..]
                    .iter()
                    .cloned()
                    .map(ListItem::Elem)
                    .collect();
                items.push(ListItem::Spread(re_expr));
                final_args.push(Expr::ListLit(items));
            } else {
                final_args.push(re_expr);
            }
            Ok(Expr::Call {
                callee: fsig.blue_name.clone(),
                args: final_args,
            })
        }
        (false, Some(re)) => {
            // E.g. `(governance_execute MOD_HASH PARAMS MODULES QUORUM_BPS SUPPLY_LOG &rest args)`
            // where `governance_execute` takes `M` fixed positional parameters!
            let re_expr = lift_expr(re, scope)?;
            let needed = fsig.fixed_count.saturating_sub(lifted_pos.len());
            if needed == 0 {
                return Ok(Expr::Call {
                    callee: fsig.blue_name.clone(),
                    args: lifted_pos,
                });
            }
            let mut stmts = Vec::new();
            let base_expr = if needed > 1 && !is_cheap_repeatable_path(&re_expr) {
                let tmp = scope.fresh_synth("rest_call");
                stmts.push(Stmt::Let {
                    name: tmp.clone(),
                    ty: None,
                    value: re_expr,
                    span: Span::default(),
                });
                Expr::Ident(tmp)
            } else {
                re_expr
            };
            for i in 0..needed {
                let mut cur = base_expr.clone();
                for _ in 0..i {
                    cur = Expr::Field {
                        base: Box::new(cur),
                        field: "rest".to_string(),
                    };
                }
                cur = Expr::Field {
                    base: Box::new(cur),
                    field: "first".to_string(),
                };
                lifted_pos.push(cur);
            }
            let call = Expr::Call {
                callee: fsig.blue_name.clone(),
                args: lifted_pos,
            };
            if stmts.is_empty() {
                Ok(call)
            } else {
                Ok(Expr::Block {
                    stmts,
                    expr: Box::new(call),
                })
            }
        }
    }
}

fn lift_lambda_expr(
    params_node: &ClspNode,
    body_node: &ClspNode,
    scope: &mut FnLiftScope<'_>,
) -> Result<Expr, String> {
    let mut lam_scope = scope.child_scope();
    let (raw_pats, _tail) = unpack_param_patterns(params_node);

    // Skip optional Chialisp 23/26 explicit capture spec `(& cap1 cap2 ...)`
    let start_idx = if let Some(ClspNode::Pair(h, _, _)) = raw_pats.first() {
        usize::from(h.as_sym() == Some("&"))
    } else {
        0
    };

    let mut params = Vec::new();
    let mut prefix_stmts = Vec::new();
    for pat in &raw_pats[start_idx..] {
        let pname = match pat {
            ClspNode::Atom(ClspAtom::Sym(raw), _) if raw != "_" => lam_scope.bind_var(raw),
            _ => {
                let s = lam_scope.fresh_synth("lam_arg");
                emit_pattern_destructure(
                    pat,
                    Expr::Ident(s.clone()),
                    &mut prefix_stmts,
                    &mut lam_scope,
                    pat.span(),
                );
                s
            }
        };
        params.push(Param {
            is_curried: false,
            is_rest_spread: false,
            name: pname,
            ty: TypeExpr::Named("Any".into()),
        });
    }

    let body_e = lift_expr(body_node, &mut lam_scope)?;
    scope.synth_counter = lam_scope.synth_counter;
    let full_body = if prefix_stmts.is_empty() {
        body_e
    } else {
        Expr::Block {
            stmts: prefix_stmts,
            expr: Box::new(body_e),
        }
    };
    Ok(Expr::Lambda {
        params,
        ret_ty: None,
        body: Box::new(full_body),
    })
}

fn split_amp_rest_args<'a>(
    raw_args: &[&'a ClspNode],
) -> Result<(Vec<&'a ClspNode>, Option<&'a ClspNode>), String> {
    if let Some(pos) = raw_args.iter().position(|n| n.as_sym() == Some("&rest")) {
        if pos + 2 != raw_args.len() {
            return Err("`&rest` must be followed by exactly one tail expression".to_string());
        }
        Ok((raw_args[..pos].to_vec(), Some(raw_args[pos + 1])))
    } else {
        Ok((raw_args.to_vec(), None))
    }
}

fn unpack_clvm_apply_args(
    env_node: &ClspNode,
    scope: &mut FnLiftScope<'_>,
) -> Result<Vec<ListItem>, String> {
    if env_node.is_nil() {
        return Ok(Vec::new());
    }
    if let ClspNode::Pair(h, r, _) = env_node {
        let (args, tail) = r.unpack_list();
        if tail.is_none() {
            match h.as_sym() {
                Some("list") => {
                    let mut out = Vec::with_capacity(args.len());
                    for a in args {
                        out.push(ListItem::Elem(lift_expr(a, scope)?));
                    }
                    return Ok(out);
                }
                Some("c") if args.len() == 2 => {
                    let first = ListItem::Elem(lift_expr(args[0], scope)?);
                    let mut rest = unpack_clvm_apply_args(args[1], scope)?;
                    rest.insert(0, first);
                    return Ok(rest);
                }
                Some("q") => {
                    if let Expr::ListLit(items) = lift_quoted_datum(r) {
                        return Ok(items);
                    }
                }
                _ => {}
            }
        }
    }
    Ok(vec![ListItem::Spread(lift_expr(env_node, scope)?)])
}

/// Recognize Chia consensus condition constructors written as:
/// - `(list OP a1 a2 ...)`
/// - `(c OP (c a1 ...))`
/// - `(c OP (q . (a1 ...)))`
fn try_lift_condition_struct(
    node: &ClspNode,
    scope: &mut FnLiftScope<'_>,
) -> Result<Option<Expr>, String> {
    let Some((elems, improper_tail)) = extract_constructed_list_spine(node) else {
        return Ok(None);
    };
    if elems.is_empty() {
        return Ok(None);
    }
    let Some(opcode) = eval_simple_clsp_int(&elems[0], scope.g.known_int_consts) else {
        return Ok(None);
    };

    let args = &elems[1..];

    // CHIP-0050 Action Layer ReserveCreateCoin: `(list -42 CREATE_COIN ph amt [memos])`
    if opcode == -42
        && improper_tail.is_none()
        && (3..=4).contains(&args.len())
        && eval_simple_clsp_int(&args[0], scope.g.known_int_consts) == Some(51)
    {
        let ph = lift_expr(&args[1], scope)?;
        let amt = lift_expr(&args[2], scope)?;
        let mut fields = vec![
            ("puzzle_hash".to_string(), ph),
            ("amount".to_string(), amt),
        ];
        if args.len() == 4 {
            let m = lift_expr(&args[3], scope)?;
            fields.push((
                "memos".to_string(),
                Expr::StructInit {
                    name: "Memos".to_string(),
                    fields: vec![("value".to_string(), m)],
                },
            ));
        }
        return Ok(Some(Expr::StructInit {
            name: "ReserveCreateCoin".to_string(),
            fields,
        }));
    }

    match opcode {
        51 => {
            // CAT2 RunTailCondition: `(list CREATE_COIN () -113 tail_reveal tail_solution)`
            if improper_tail.is_none()
                && args.len() == 4
                && eval_simple_clsp_int(&args[1], scope.g.known_int_consts) == Some(-113)
            {
                let rev = lift_expr(&args[2], scope)?;
                let sol = lift_expr(&args[3], scope)?;
                return Ok(Some(Expr::StructInit {
                    name: "RunTailCondition".to_string(),
                    fields: vec![
                        ("tail_reveal".to_string(), rev),
                        ("tail_solution".to_string(), sol),
                    ],
                }));
            }
            if improper_tail.is_none() && (args.len() == 2 || args.len() == 3) {
                let ph = lift_expr(&args[0], scope)?;
                let amt = lift_expr(&args[1], scope)?;
                let mut fields = vec![
                    ("puzzle_hash".to_string(), ph),
                    ("amount".to_string(), amt),
                ];
                if args.len() == 3 {
                    let m = lift_expr(&args[2], scope)?;
                    fields.push((
                        "memos".to_string(),
                        Expr::StructInit {
                            name: "Memos".to_string(),
                            fields: vec![("value".to_string(), m)],
                        },
                    ));
                }
                return Ok(Some(Expr::StructInit {
                    name: "CreateCoin".to_string(),
                    fields,
                }));
            }
            Ok(None)
        }

        43..=50 if improper_tail.is_none() && args.len() == 2 => {
            let cname = match opcode {
                43 => "AggSigParent",
                44 => "AggSigPuzzle",
                45 => "AggSigAmount",
                46 => "AggSigPuzzleAmount",
                47 => "AggSigParentAmount",
                48 => "AggSigParentPuzzle",
                49 => "AggSigUnsafe",
                _ => "AggSigMe",
            };
            let pk = lift_expr(&args[0], scope)?;
            let msg = lift_expr(&args[1], scope)?;
            Ok(Some(Expr::StructInit {
                name: cname.to_string(),
                fields: vec![
                    ("public_key".to_string(), pk),
                    ("message".to_string(), msg),
                ],
            }))
        }

        52 if improper_tail.is_none() && args.len() == 1 => Ok(Some(Expr::StructInit {
            name: "ReserveFee".to_string(),
            fields: vec![("amount".to_string(), lift_expr(&args[0], scope)?)],
        })),

        60 | 62 if improper_tail.is_none() && args.len() == 1 => {
            let cname = if opcode == 60 {
                "CreateCoinAnnouncement"
            } else {
                "CreatePuzzleAnnouncement"
            };
            Ok(Some(Expr::StructInit {
                name: cname.to_string(),
                fields: vec![("message".to_string(), lift_expr(&args[0], scope)?)],
            }))
        }

        61 | 63 if improper_tail.is_none() && args.len() == 1 => {
            let cname = if opcode == 61 {
                "AssertCoinAnnouncement"
            } else {
                "AssertPuzzleAnnouncement"
            };
            Ok(Some(Expr::StructInit {
                name: cname.to_string(),
                fields: vec![("id".to_string(), lift_expr(&args[0], scope)?)],
            }))
        }

        64 if improper_tail.is_none() && args.len() == 1 => Ok(Some(Expr::StructInit {
            name: "AssertConcurrentSpend".to_string(),
            fields: vec![("coin_id".to_string(), lift_expr(&args[0], scope)?)],
        })),

        65 if improper_tail.is_none() && args.len() == 1 => Ok(Some(Expr::StructInit {
            name: "AssertConcurrentPuzzle".to_string(),
            fields: vec![("puzzle_hash".to_string(), lift_expr(&args[0], scope)?)],
        })),

        66 | 67 if args.len() >= 2 => {
            let (cname, party_field) = if opcode == 66 {
                ("SendMessage", "receiver")
            } else {
                ("ReceiveMessage", "sender")
            };
            let mode = lift_expr(&args[0], scope)?;
            let msg = lift_expr(&args[1], scope)?;
            let mut fields = vec![("mode".to_string(), mode), ("message".to_string(), msg)];
            let mut party_items = Vec::new();
            for p in &args[2..] {
                party_items.push(ListItem::Elem(lift_expr(p, scope)?));
            }
            if let Some(tail_n) = improper_tail {
                if party_items.is_empty() {
                    fields.push((party_field.to_string(), lift_expr(&tail_n, scope)?));
                    return Ok(Some(Expr::StructInit {
                        name: cname.to_string(),
                        fields,
                    }));
                }
                party_items.push(ListItem::Spread(lift_expr(&tail_n, scope)?));
            }
            if !party_items.is_empty() {
                fields.push((party_field.to_string(), Expr::ListLit(party_items)));
            }
            Ok(Some(Expr::StructInit {
                name: cname.to_string(),
                fields,
            }))
        }

        70..=75 | 80..=87 if improper_tail.is_none() && args.len() == 1 => {
            let (cname, fname) = match opcode {
                70 => ("AssertMyCoinId", "coin_id"),
                71 => ("AssertMyParentId", "parent_id"),
                72 => ("AssertMyPuzzleHash", "puzzle_hash"),
                73 => ("AssertMyAmount", "amount"),
                74 => ("AssertMyBirthSeconds", "seconds"),
                75 => ("AssertMyBirthHeight", "height"),
                80 => ("AssertSecondsRelative", "seconds"),
                81 => ("AssertSecondsAbsolute", "seconds"),
                82 => ("AssertHeightRelative", "height"),
                83 => ("AssertHeightAbsolute", "height"),
                84 => ("AssertBeforeSecondsRelative", "seconds"),
                85 => ("AssertBeforeSecondsAbsolute", "seconds"),
                86 => ("AssertBeforeHeightRelative", "height"),
                _ => ("AssertBeforeHeightAbsolute", "height"),
            };
            Ok(Some(Expr::StructInit {
                name: cname.to_string(),
                fields: vec![(fname.to_string(), lift_expr(&args[0], scope)?)],
            }))
        }

        76 if improper_tail.is_none() && args.is_empty() => Ok(Some(Expr::StructInit {
            name: "AssertEphemeral".to_string(),
            fields: Vec::new(),
        })),

        1 if elems[0].as_sym() == Some("REMARK") => {
            let mut rest_items = Vec::new();
            for a in args {
                rest_items.push(ListItem::Elem(lift_expr(a, scope)?));
            }
            let mut fields = Vec::new();
            if let Some(tail_n) = improper_tail {
                if rest_items.is_empty() {
                    fields.push(("rest".to_string(), lift_expr(&tail_n, scope)?));
                } else {
                    rest_items.push(ListItem::Spread(lift_expr(&tail_n, scope)?));
                    fields.push(("rest".to_string(), Expr::ListLit(rest_items)));
                }
            } else if !rest_items.is_empty() {
                fields.push(("rest".to_string(), Expr::ListLit(rest_items)));
            }
            Ok(Some(Expr::StructInit {
                name: "Remark".to_string(),
                fields,
            }))
        }

        90 if !args.is_empty() => {
            let cost = lift_expr(&args[0], scope)?;
            let mut fields = vec![("cost".to_string(), cost)];
            let mut rest_items = Vec::new();
            for a in &args[1..] {
                rest_items.push(ListItem::Elem(lift_expr(a, scope)?));
            }
            if let Some(tail_n) = improper_tail {
                if rest_items.is_empty() {
                    fields.push(("rest".to_string(), lift_expr(&tail_n, scope)?));
                } else {
                    rest_items.push(ListItem::Spread(lift_expr(&tail_n, scope)?));
                    fields.push(("rest".to_string(), Expr::ListLit(rest_items)));
                }
            } else if !rest_items.is_empty() {
                fields.push(("rest".to_string(), Expr::ListLit(rest_items)));
            }
            Ok(Some(Expr::StructInit {
                name: "Softfork".to_string(),
                fields,
            }))
        }

        _ => Ok(None),
    }
}

fn extract_constructed_list_spine(node: &ClspNode) -> Option<(Vec<ClspNode>, Option<ClspNode>)> {
    let ClspNode::Pair(h, r, sp) = node else {
        return None;
    };
    let (args, tail) = r.unpack_list();
    if tail.is_some() {
        return None;
    }
    match h.as_sym() {
        Some("list") => Some((args.into_iter().cloned().collect(), None)),
        Some("c") if args.len() == 2 => {
            let first = args[0].clone();
            if args[1].is_nil() {
                return Some((vec![first], None));
            }
            if let Some((mut sub_elems, sub_tail)) = extract_constructed_list_spine(args[1]) {
                sub_elems.insert(0, first);
                return Some((sub_elems, sub_tail));
            }
            // Handle `(c ASSERT_MY_AMOUNT (q . (1)))`!
            if let ClspNode::Pair(qh, qr, _) = args[1] {
                if qh.as_sym() == Some("q") {
                    let (qitems, qtail) = qr.unpack_list();
                    let mut out = Vec::with_capacity(1 + qitems.len());
                    out.push(first);
                    for qi in qitems {
                        out.push(ClspNode::pair(ClspNode::sym("q", *sp), qi.clone(), *sp));
                    }
                    let improper = qtail
                        .map(|qt| ClspNode::pair(ClspNode::sym("q", *sp), qt.clone(), *sp));
                    return Some((out, improper));
                }
            }
            Some((vec![first], Some(args[1].clone())))
        }
        _ => None,
    }
}

fn wrap_stmts_and_tail(mut stmts: Vec<Stmt>, tail: Expr) -> Expr {
    if let Expr::Block {
        stmts: inner_stmts,
        expr: inner_tail,
    } = tail
    {
        stmts.extend(inner_stmts);
        if stmts.is_empty() {
            return *inner_tail;
        }
        return Expr::Block {
            stmts,
            expr: inner_tail,
        };
    }
    if stmts.is_empty() {
        tail
    } else {
        Expr::Block {
            stmts,
            expr: Box::new(tail),
        }
    }
}

fn match_divmod_call(node: &ClspNode) -> Option<(&ClspNode, &ClspNode)> {
    let ClspNode::Pair(h, r, _) = node else {
        return None;
    };
    let (args, tail) = r.unpack_list();
    if h.as_sym() == Some("divmod") && tail.is_none() && args.len() == 2 {
        Some((args[0], args[1]))
    } else {
        None
    }
}

fn looks_like_numeric_mod(args: &[&ClspNode]) -> bool {
    args.len() == 2 && !matches!(args[0], ClspNode::Pair(_, _, _) | ClspNode::Atom(ClspAtom::Nil, _))
}

fn eval_simple_clsp_int(node: &ClspNode, consts: &BTreeMap<String, i128>) -> Option<i128> {
    match node {
        ClspNode::Atom(ClspAtom::Int(v), _) => Some(*v),
        ClspNode::Atom(ClspAtom::Hex(b), _) if !b.is_empty() && b.len() < 8 && b[0] < 0x80 => {
            Some(decode_clvm_int(b))
        }
        ClspNode::Atom(ClspAtom::Sym(s), _) => consts.get(s).copied(),
        ClspNode::Pair(h, r, _) => {
            if h.as_sym() == Some("q") {
                return eval_simple_clsp_int(r, consts);
            }
            let (args, tail) = r.unpack_list();
            if tail.is_none() && h.as_sym() == Some("-") && args.len() == 1 {
                return eval_simple_clsp_int(args[0], consts).map(|v| -v);
            }
            None
        }
        _ => None,
    }
}

fn detect_unconditional_trap_fn_tag(body: &ClspNode) -> Option<String> {
    let ClspNode::Pair(h, r, _) = body else {
        return None;
    };
    if h.as_sym() != Some("x") {
        return None;
    }
    let (args, _) = r.unpack_list();
    Some(extract_trap_args_tag(&args))
}

fn match_trap_call(node: &ClspNode, g: &GlobalLiftCtx<'_>) -> Option<String> {
    let ClspNode::Pair(h, r, _) = node else {
        return None;
    };
    let sym = h.as_sym()?;
    let (args, _) = r.unpack_list();
    if sym == "x" {
        return Some(extract_trap_args_tag(&args));
    }
    g.fn_sigs.get(sym).and_then(|sig| sig.trap_tag.clone())
}

fn extract_trap_args_tag(args: &[&ClspNode]) -> String {
    for a in args {
        match a {
            ClspNode::Atom(ClspAtom::Str(s), _) | ClspNode::Atom(ClspAtom::Sym(s), _) => {
                return msg_to_camel_tag(s);
            }
            ClspNode::Atom(ClspAtom::Hex(bytes), _) => {
                if let Ok(s) = std::str::from_utf8(bytes) {
                    if s.chars().any(|c| c.is_ascii_alphabetic()) {
                        return msg_to_camel_tag(s);
                    }
                }
            }
            ClspNode::Pair(qh, qr, _) if qh.as_sym() == Some("q") => {
                match qr.as_ref() {
                    ClspNode::Atom(ClspAtom::Str(s), _) | ClspNode::Atom(ClspAtom::Sym(s), _) => {
                        return msg_to_camel_tag(s);
                    }
                    ClspNode::Atom(ClspAtom::Hex(bytes), _) => {
                        if let Ok(s) = std::str::from_utf8(bytes) {
                            if s.chars().any(|c| c.is_ascii_alphabetic()) {
                                return msg_to_camel_tag(s);
                            }
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    "ClvmRaise".to_string()
}

pub fn msg_to_camel_tag(msg: &str) -> String {
    let mut out = String::new();
    for part in msg.split(|c: char| !c.is_ascii_alphanumeric()) {
        if part.is_empty() {
            continue;
        }
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            for ch in chars {
                out.push(ch);
            }
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("Err{out}")
    } else {
        out
    }
}

/// Break mutual recursion cycles (`A -> ... -> B -> A`, `A != B`) among `ClspFnDef`s by inlining
/// a non-self-recursive cycle participant into its callers within the cycle.
fn break_mutual_recursion_cycles(fns: &mut [ClspFnDef]) {
    for _ in 0..32 {
        let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let fn_names: BTreeSet<String> = fns.iter().map(|f| f.name.clone()).collect();
        for f in fns.iter() {
            let mut calls = BTreeSet::new();
            collect_clsp_callees(&f.body, &fn_names, &mut calls);
            adj.insert(f.name.clone(), calls);
        }

        // Find any pair `(u, v)` with `u != v` where `u` reaches `v` AND `v` reaches `u`
        let mut cycle_victim: Option<String> = None;
        for f in fns.iter() {
            let u = &f.name;
            let reachable_from_u = transitive_reach(u, &adj);
            let mut scc_peers: Vec<&String> = reachable_from_u
                .iter()
                .filter(|&v| v != u && transitive_reach(v, &adj).contains(u))
                .collect();
            if !scc_peers.is_empty() {
                scc_peers.push(u);
                // Prefer a function in the SCC that does NOT call itself directly AND has the smallest body!
                let body_size_map: BTreeMap<&str, usize> = fns
                    .iter()
                    .map(|fd| (fd.name.as_str(), count_clsp_nodes(&fd.body)))
                    .collect();
                let chosen = scc_peers
                    .iter()
                    .copied()
                    .filter(|name| !adj[*name].contains(*name))
                    .min_by_key(|name| body_size_map.get(name.as_str()).copied().unwrap_or(usize::MAX))
                    .unwrap_or(u)
                    .clone();
                cycle_victim = Some(chosen);
                break;
            }
        }

        let Some(victim_name) = cycle_victim else {
            break;
        };
        let Some(victim_def) = fns.iter().find(|f| f.name == victim_name).cloned() else {
            break;
        };
        if adj[&victim_name].contains(&victim_name) {
            break;
        }

        for f in fns.iter_mut() {
            if f.name != victim_name && adj[&f.name].contains(&victim_name) {
                f.body = inline_clsp_helper_calls(&f.body, &victim_def);
            }
        }
    }
}

fn count_clsp_nodes(node: &ClspNode) -> usize {
    match node {
        ClspNode::Atom(_, _) => 1,
        ClspNode::Pair(l, r, _) => 1 + count_clsp_nodes(l) + count_clsp_nodes(r),
    }
}

fn transitive_reach(start: &str, adj: &BTreeMap<String, BTreeSet<String>>) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut stack = vec![start.to_string()];
    while let Some(cur) = stack.pop() {
        if let Some(nexts) = adj.get(&cur) {
            for n in nexts {
                if seen.insert(n.clone()) {
                    stack.push(n.clone());
                }
            }
        }
    }
    seen
}

fn collect_clsp_callees(
    node: &ClspNode,
    known_fns: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    if let ClspNode::Pair(h, r, _) = node {
        if h.as_sym() == Some("q") {
            return;
        }
        if let Some(s) = h.as_sym() {
            if known_fns.contains(s) {
                out.insert(s.to_string());
            }
        }
        collect_clsp_callees(h, known_fns, out);
        collect_clsp_callees(r, known_fns, out);
    }
}

fn clsp_expr_calls_fn(node: &ClspNode, target: &str) -> bool {
    let mut s = BTreeSet::new();
    let mut k = BTreeSet::new();
    k.insert(target.to_string());
    collect_clsp_callees(node, &k, &mut s);
    s.contains(target)
}

fn inline_clsp_helper_calls(node: &ClspNode, victim: &ClspFnDef) -> ClspNode {
    let ClspNode::Pair(h, r, sp) = node else {
        return node.clone();
    };
    if h.as_sym() == Some("q") {
        return node.clone();
    }
    let (args, tail) = r.unpack_list();
    if h.as_sym() == Some(victim.name.as_str()) && tail.is_none() {
        let (vpats, vtail) = unpack_param_patterns(&victim.params);
        if vtail.is_none() && vpats.len() == args.len() {
            let mut assign_items = vec![ClspNode::sym("assign", *sp)];
            for (pat, arg) in vpats.iter().zip(args.iter()) {
                assign_items.push((*pat).clone());
                assign_items.push(inline_clsp_helper_calls(arg, victim));
            }
            assign_items.push(victim.body.clone());
            return ClspNode::list(assign_items, *sp);
        }
    }
    let new_h = inline_clsp_helper_calls(h, victim);
    let new_args: Vec<ClspNode> = args
        .into_iter()
        .map(|a| inline_clsp_helper_calls(a, victim))
        .collect();
    let new_tail = match tail {
        Some(t) => inline_clsp_helper_calls(t, victim),
        None => ClspNode::nil(*sp),
    };
    ClspNode::pair(new_h, ClspNode::improper_list(new_args, new_tail, *sp), *sp)
}

fn to_blue_span(sp: ClspSpan) -> Span {
    Span {
        start: 0,
        end: 0,
        line: sp.line,
        col: sp.col,
    }
}

fn is_blue_reserved_word(w: &str) -> bool {
    matches!(
        w,
        "import"
            | "export"
            | "inline"
            | "const"
            | "struct"
            | "linear"
            | "type"
            | "fn"
            | "needs"
            | "fails"
            | "verify"
            | "assume"
            | "test"
            | "let"
            | "emit"
            | "consume"
            | "assert"
            | "fail"
            | "raise"
            | "if"
            | "else"
            | "for"
            | "in"
            | "fold"
            | "return"
            | "is"
            | "as"
            | "nil"
            | "true"
            | "false"
            | "spec"
            | "ghost"
            | "requires"
            | "ensures"
            | "decreases"
            | "result"
            | "emitted"
            | "prove"
    )
}

fn normalize_ident_chars(raw: &str, to_upper: bool) -> String {
    let mut out = String::new();
    let mut prev_underscore = false;
    let chars: Vec<char> = raw.chars().collect();
    for (idx, &ch) in chars.iter().enumerate() {
        if ch.is_ascii_alphanumeric() {
            if !to_upper
                && ch.is_ascii_uppercase()
                && idx > 0
                && chars[idx - 1].is_ascii_lowercase()
                && !prev_underscore
            {
                out.push('_');
            }
            out.push(if to_upper {
                ch.to_ascii_uppercase()
            } else {
                ch.to_ascii_lowercase()
            });
            prev_underscore = false;
        } else if !prev_underscore && !out.is_empty() {
            out.push('_');
            prev_underscore = true;
        }
    }
    let trimmed = out.trim_matches('_').to_string();
    if trimmed.is_empty() {
        if to_upper {
            "CONST_VAL".to_string()
        } else {
            "val".to_string()
        }
    } else if trimmed.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        if to_upper {
            format!("C_{trimmed}")
        } else {
            format!("v_{trimmed}")
        }
    } else {
        trimmed
    }
}

pub fn sanitize_const_ident(raw: &str) -> String {
    let up = normalize_ident_chars(raw, true);
    if is_blue_reserved_word(&up.to_ascii_lowercase()) {
        format!("{up}_CONST")
    } else {
        up
    }
}

pub fn sanitize_fn_ident(raw: &str) -> String {
    let lo = normalize_ident_chars(raw, false);
    if is_blue_reserved_word(&lo) || lookup_builtin(&lo).is_some() {
        format!("{lo}_fn")
    } else {
        lo
    }
}

pub fn sanitize_var_ident(raw: &str) -> String {
    let lo = normalize_ident_chars(raw, false);
    if is_blue_reserved_word(&lo) || lookup_builtin(&lo).is_some() {
        format!("{lo}_val")
    } else {
        lo
    }
}
