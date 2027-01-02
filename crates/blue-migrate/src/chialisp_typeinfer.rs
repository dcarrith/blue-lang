//! Stage 3: Chia-Domain Hindley-Milner Type, Union, `decreases`, & `#![total]` Inference.
//!
//! Solves whole-module type constraints across lifted Chialisp modules:
//! 1. Propagates domain-exact Chia types (`Int`, `Bool`, `Bytes`, `Bytes32`, `Bytes48`,
//!    `PublicKey`, `Signature`, `K1PublicKey`, `R1PublicKey`, `K1Signature`, `R1Signature`,
//!    `Program`, `Condition`, `List<Condition>`, `List<T>`, `(T1, T2)`, `T | nil`, `Any`)
//!    bidirectionally across helper calls, recursion, and consensus condition sinks.
//! 2. Inserts zero-cost compile-time `as Int` / `as Bytes` coercions where untyped Chialisp
//!    puns across `Bytes` and `Int` (e.g. `(+ (concat 0x00 b) 0)` or `(sha256 "tag" int_val)`),
//!    and rewrites `(if cond bool_expr ())` -> `if cond { bool_expr } else { false }`.
//! 3. Infers structural `decreases { xs.length }`, `decreases { tree_size(node) }`, and
//!    bounded counter `decreases { limit - idx }` measures on self-recursive functions.
//! 4. Automatically promotes the migrated module to `#![total]` (or marks individual proven
//!    functions `#[total]`) when Z3 / algebraic VCGen proves trap-freedom and termination!

use blue_hir::check_module_totality;
use blue_syntax::*;
use blue_types::{check_module, condition_capability};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Default)]
struct VarConstraint {
    sinks: Vec<TypeExpr>,
    has_pair_proj: bool,
    has_tree_hash: bool,
    has_nil_guard: bool,
    steps_rest_in_rec: bool,
    assigned_values: Vec<TypeExpr>,
}

pub fn infer_types_and_totality(
    module: &mut Module,
     run_totality_probe: bool,
) -> Result<(), String> {
    // Build known constant types (builtins + module `ConstDecl`s)
    let mut const_types = base_builtin_const_types();
    for item in &module.items {
        if let Item::Const(c) = item {
            const_types.insert(c.name.clone(), c.ty.clone());
        }
    }

    // Initialize function parameter and return types to unconstrained (`None`)
    let mut fn_param_types: BTreeMap<String, Vec<Option<TypeExpr>>> = BTreeMap::new();
    let mut fn_ret_types: BTreeMap<String, Option<TypeExpr>> = BTreeMap::new();
    for item in &module.items {
        if let Item::Fn(f) = item {
            fn_param_types.insert(f.name.clone(), vec![None; f.params.len()]);
            fn_ret_types.insert(
                f.name.clone(),
                if f.is_puzzle {
                    // Wait: puzzles usually return `List<Condition>`, unless a test/library
                    // puzzle returns an arithmetic/data value — infer from actual return branches!
                    None
                } else {
                    None
                },
            );
        }
    }

    // Fixed-point whole-module bidirectional constraint propagation (4 rounds)
    for _round in 0..4 {
        for item in &mut module.items {
            let Item::Fn(f) = item else {
                continue;
            };

            let mut var_constraints: BTreeMap<String, VarConstraint> = BTreeMap::new();
            let mut local_env: BTreeMap<String, TypeExpr> = const_types.clone();

            for (idx, p) in f.params.iter().enumerate() {
                var_constraints.entry(p.name.clone()).or_default();
                if let Some(Some(known)) = fn_param_types.get(&f.name).and_then(|v| v.get(idx)) {
                    local_env.insert(p.name.clone(), known.clone());
                } else {
                    local_env.insert(p.name.clone(), TypeExpr::Named("Any".into()));
                }
            }

            // Rewrite `(if c bool_e ())` -> `(if c bool_e false)` and collect constraints + return types
            let mut ret_branches: Vec<TypeExpr> = Vec::new();
            analyze_stmts(
                &f.name,
                &mut f.body,
                &mut local_env,
                &mut var_constraints,
                &fn_param_types,
                &fn_ret_types,
                &mut ret_branches,
            );

            // Solve parameter types for `f`
            let mut solved_params = Vec::with_capacity(f.params.len());
            for p in &f.params {
                if p.is_rest_spread {
                    solved_params.push(Some(TypeExpr::Named("Any".into())));
                    continue;
                }
                let vc = var_constraints.get(&p.name).cloned().unwrap_or_default();
                solved_params.push(Some(solve_var_constraint(&vc)));
            }
            fn_param_types.insert(f.name.clone(), solved_params);

            // Solve return type for `f`
            let solved_ret = if ret_branches.is_empty() {
                if f.is_puzzle {
                    TypeExpr::List(Box::new(TypeExpr::Named("Condition".into())))
                } else {
                    TypeExpr::Nil
                }
            } else {
                join_value_types(&ret_branches)
            };
            fn_ret_types.insert(f.name.clone(), Some(solved_ret));
        }
    }

    // Apply solved parameter and return types onto `FnDecl`s
    for item in &mut module.items {
        if let Item::Fn(f) = item {
            if let Some(ptys) = fn_param_types.get(&f.name) {
                for (p, opt_t) in f.params.iter_mut().zip(ptys.iter()) {
                    p.ty = opt_t
                        .clone()
                        .unwrap_or_else(|| TypeExpr::Named("Any".into()));
                }
            }
            let rt = fn_ret_types
                .get(&f.name)
                .and_then(|o| o.clone())
                .unwrap_or_else(|| TypeExpr::Named("Any".into()));
            f.ret_ty = Some(rt);
        }
    }

    // Pass B: Insert zero-cost domain coercions (`as Int` / `as Bytes`) across expressions
    apply_domain_coercions(module, &const_types);

    // Recompute Blood `needs` & `fails` capabilities before running `blue_types::check_module`
    populate_effects(module);

    // Self-healing `blue_types::check_module` verification loop (guarantees 0 type errors!)
    let filter_errs = |errs: Vec<String>, has_imports: bool| -> Vec<String> {
        if !has_imports {
            return errs;
        }
        errs.into_iter()
            .filter(|e| {
                !e.starts_with("UnknownFunctionError") && !e.starts_with("UnknownIdentifierError")
            })
            .collect()
    };
    let has_imports = !module.imports.is_empty();
    for _attempt in 0..8 {
        match check_module(module).map_err(|e| filter_errs(e, has_imports)) {
            Ok(_) => break,
            Err(errs) if errs.is_empty() => break,
            Err(errs) => {
                if !relax_conflicting_signatures(module, &errs) {
                    // Last-resort fallback: widen non-linear helper parameter/return types to `Any`
                    widen_all_signatures_to_any(module);
                    apply_domain_coercions(module, &const_types);
                    let rem = match check_module(module) {
                        Ok(_) => Vec::new(),
                        Err(e) => filter_errs(e, has_imports),
                    };
                    if !rem.is_empty() {
                        return Err(rem.join("\n"));
                    }
                    break;
                }
                apply_domain_coercions(module, &const_types);
            }
        }
    }

    // Pass C: Infer `decreases` termination measures on self-recursive functions
    for item in &mut module.items {
        if let Item::Fn(f) = item {
            if f.decreases.is_none() {
                f.decreases = infer_decreases_measure(f);
            }
        }
    }

    // Pass D: Automatic `#![total]` / `#[total]` promotion probe
    if run_totality_probe {
        probe_and_apply_totality(module);
    }

    Ok(())
}

fn base_builtin_const_types() -> BTreeMap<String, TypeExpr> {
    let mut m = BTreeMap::new();
    for int_c in [
        "REMARK",
        "AGG_SIG_PARENT",
        "AGG_SIG_PUZZLE",
        "AGG_SIG_AMOUNT",
        "AGG_SIG_PUZZLE_AMOUNT",
        "AGG_SIG_PARENT_AMOUNT",
        "AGG_SIG_PARENT_PUZZLE",
        "AGG_SIG_UNSAFE",
        "AGG_SIG_ME",
        "CREATE_COIN",
        "RESERVE_FEE",
        "CREATE_COIN_ANNOUNCEMENT",
        "ASSERT_COIN_ANNOUNCEMENT",
        "CREATE_PUZZLE_ANNOUNCEMENT",
        "ASSERT_PUZZLE_ANNOUNCEMENT",
        "ASSERT_CONCURRENT_SPEND",
        "ASSERT_CONCURRENT_PUZZLE",
        "SEND_MESSAGE",
        "RECEIVE_MESSAGE",
        "ASSERT_MY_COIN_ID",
        "ASSERT_MY_PARENT_ID",
        "ASSERT_MY_PUZZLEHASH",
        "ASSERT_MY_AMOUNT",
        "ASSERT_MY_BIRTH_SECONDS",
        "ASSERT_MY_BIRTH_HEIGHT",
        "ASSERT_EPHEMERAL",
        "ASSERT_SECONDS_RELATIVE",
        "ASSERT_SECONDS_ABSOLUTE",
        "ASSERT_HEIGHT_RELATIVE",
        "ASSERT_HEIGHT_ABSOLUTE",
        "ASSERT_BEFORE_SECONDS_RELATIVE",
        "ASSERT_BEFORE_SECONDS_ABSOLUTE",
        "ASSERT_BEFORE_HEIGHT_RELATIVE",
        "ASSERT_BEFORE_HEIGHT_ABSOLUTE",
        "SOFTFORK",
        "MSG_COIN_TO_COIN",
        "MSG_PUZZLE_TO_COIN",
        "MSG_PUZZLE_TO_PUZZLE",
        "SINGLETON_MELT_AMOUNT",
        "CAT_TAIL_MAGIC",
        "BPS_DENOMINATOR",
    ] {
        m.insert(int_c.to_string(), TypeExpr::Named("Int".into()));
    }
    for b32_c in [
        "SINGLETON_MOD_HASH",
        "SINGLETON_LAUNCHER_HASH",
        "CAT_MOD_HASH",
        "H_NIL",
    ] {
        m.insert(b32_c.to_string(), TypeExpr::Named("Bytes32".into()));
    }
    m
}

#[allow(clippy::too_many_arguments)]
fn analyze_stmts(
    fn_name: &str,
    stmts: &mut [Stmt],
    env: &mut BTreeMap<String, TypeExpr>,
    vc: &mut BTreeMap<String, VarConstraint>,
    fn_param_types: &BTreeMap<String, Vec<Option<TypeExpr>>>,
    fn_ret_types: &BTreeMap<String, Option<TypeExpr>>,
    ret_branches: &mut Vec<TypeExpr>,
) {
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::Let { name, value, .. } => {
                let vty = analyze_expr(
                    fn_name,
                    value,
                    None,
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
                vc.entry(name.clone())
                    .or_default()
                    .assigned_values
                    .push(vty.clone());
                env.insert(name.clone(), vty);
            }
            Stmt::Assert { cond, .. } => {
                if let Expr::IsType { expr: inner, ty } = cond {
                    if let Expr::Ident(vname) = inner.as_ref() {
                        if matches!(ty, TypeExpr::Named(n) if n == "Bytes32" || n == "Int") {
                            vc.entry(vname.clone()).or_default().sinks.push(ty.clone());
                        }
                    }
                }
                let bool_ty = TypeExpr::Named("Bool".into());
                let _ = analyze_expr(
                    fn_name,
                    cond,
                    Some(&bool_ty),
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                if let Expr::IsType {
                    expr: inner,
                    ty: TypeExpr::Nil,
                } = cond
                {
                    if let Expr::Ident(vname) = inner.as_ref() {
                        vc.entry(vname.clone()).or_default().has_nil_guard = true;
                    }
                }
                let bool_ty = TypeExpr::Named("Bool".into());
                let _ = analyze_expr(
                    fn_name,
                    cond,
                    Some(&bool_ty),
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
                let mut t_env = env.clone();
                analyze_stmts(
                    fn_name,
                    then_branch,
                    &mut t_env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                    ret_branches,
                );
                if let Some(eb) = else_branch {
                    let mut e_env = env.clone();
                    analyze_stmts(
                        fn_name,
                        eb,
                        &mut e_env,
                        vc,
                        fn_param_types,
                        fn_ret_types,
                        ret_branches,
                    );
                }
            }
            Stmt::Return {
                value: Some(expr), ..
            } => {
                let rty = analyze_expr(
                    fn_name,
                    expr,
                    None,
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
                ret_branches.push(rty);
            }
            Stmt::Emit { condition, .. } => {
                let cty = TypeExpr::Named("Condition".into());
                let _ = analyze_expr(
                    fn_name,
                    condition,
                    Some(&cty),
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
            }
            Stmt::Expr(expr) | Stmt::Prove { expr, .. } => {
                let _ = analyze_expr(
                    fn_name,
                    expr,
                    None,
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
            }
            Stmt::Fail { .. }
            | Stmt::Return { value: None, .. }
            | Stmt::Consume { .. }
            | Stmt::LetStructDestructure { .. } => {}
        }
    }
}

fn record_sink(expr: &Expr, sink_ty: TypeExpr, vc: &mut BTreeMap<String, VarConstraint>) {
    if matches!(&sink_ty, TypeExpr::Named(n) if n == "Any") {
        return;
    }
    if let Expr::Ident(vname) = expr {
        vc.entry(vname.clone()).or_default().sinks.push(sink_ty);
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_expr(
    fn_name: &str,
    expr: &mut Expr,
    expected: Option<&TypeExpr>,
    env: &mut BTreeMap<String, TypeExpr>,
    vc: &mut BTreeMap<String, VarConstraint>,
    fn_param_types: &BTreeMap<String, Vec<Option<TypeExpr>>>,
    fn_ret_types: &BTreeMap<String, Option<TypeExpr>>,
) -> TypeExpr {
    if let Some(exp) = expected {
        record_sink(expr, exp.clone(), vc);
    }

    match expr {
        Expr::Int(_) | Expr::BigInt { .. } => TypeExpr::Named("Int".into()),
        Expr::Bytes(b) => match b.len() {
            32 => TypeExpr::Named("Bytes32".into()),
            48 => TypeExpr::Named("Bytes48".into()),
            _ => TypeExpr::Named("Bytes".into()),
        },
        Expr::Str(_) => TypeExpr::Named("Bytes".into()),
        Expr::Bool(_) => TypeExpr::Named("Bool".into()),
        Expr::Nil => TypeExpr::Nil,
        Expr::Ident(name) => env
            .get(name)
            .cloned()
            .unwrap_or_else(|| TypeExpr::Named("Any".into())),

        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Neg => {
                let int_ty = TypeExpr::Named("Int".into());
                let _ = analyze_expr(
                    fn_name,
                    inner,
                    Some(&int_ty),
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
                int_ty
            }
            UnaryOp::Not => {
                if let Expr::IsType {
                    expr: target,
                    ty: TypeExpr::Nil,
                } = inner.as_ref()
                {
                    if let Expr::Ident(vname) = target.as_ref() {
                        vc.entry(vname.clone()).or_default().has_nil_guard = true;
                    }
                }
                let bool_ty = TypeExpr::Named("Bool".into());
                let _ = analyze_expr(
                    fn_name,
                    inner,
                    Some(&bool_ty),
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
                bool_ty
            }
        },

        Expr::Binary { op, left, right } => {
            let int_ty = TypeExpr::Named("Int".into());
            let bool_ty = TypeExpr::Named("Bool".into());
            match op {
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Mod
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::UShr
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor => {
                    let _ = analyze_expr(
                        fn_name,
                        left,
                        Some(&int_ty),
                        env,
                        vc,
                        fn_param_types,
                        fn_ret_types,
                    );
                    let _ = analyze_expr(
                        fn_name,
                        right,
                        Some(&int_ty),
                        env,
                        vc,
                        fn_param_types,
                        fn_ret_types,
                    );
                    int_ty
                }
                BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le => {
                    let _ = analyze_expr(
                        fn_name,
                        left,
                        Some(&int_ty),
                        env,
                        vc,
                        fn_param_types,
                        fn_ret_types,
                    );
                    let _ = analyze_expr(
                        fn_name,
                        right,
                        Some(&int_ty),
                        env,
                        vc,
                        fn_param_types,
                        fn_ret_types,
                    );
                    bool_ty
                }
                BinOp::LogAnd | BinOp::LogOr => {
                    let _ = analyze_expr(
                        fn_name,
                        left,
                        Some(&bool_ty),
                        env,
                        vc,
                        fn_param_types,
                        fn_ret_types,
                    );
                    let _ = analyze_expr(
                        fn_name,
                        right,
                        Some(&bool_ty),
                        env,
                        vc,
                        fn_param_types,
                        fn_ret_types,
                    );
                    bool_ty
                }
                BinOp::Eq | BinOp::Ne => {
                    let lt = analyze_expr(fn_name, left, None, env, vc, fn_param_types, fn_ret_types);
                    let rt = analyze_expr(fn_name, right, None, env, vc, fn_param_types, fn_ret_types);
                    if !is_any_or_nil(&rt) {
                        record_sink(left, rt, vc);
                    }
                    if !is_any_or_nil(&lt) {
                        record_sink(right, lt, vc);
                    }
                    bool_ty
                }
            }
        }

        Expr::Field { base, field } => {
            if let Expr::Ident(vname) = base.as_ref() {
                if field == "first" || field == "rest" {
                    vc.entry(vname.clone()).or_default().has_pair_proj = true;
                }
            }
            let bty = analyze_expr(fn_name, base, None, env, vc, fn_param_types, fn_ret_types);
            match (field.as_str(), bty) {
                ("first", TypeExpr::List(inner)) => *inner,
                ("rest", TypeExpr::List(inner)) => TypeExpr::List(inner),
                ("first", TypeExpr::Tuple(ts)) if !ts.is_empty() => ts[0].clone(),
                ("rest", TypeExpr::Tuple(ts)) if ts.len() == 2 => ts[1].clone(),
                ("length", _) => TypeExpr::Named("Int".into()),
                _ => TypeExpr::Named("Any".into()),
            }
        }

        Expr::Index { base, index } => {
            let bytes_ty = TypeExpr::Named("Bytes".into());
            let int_ty = TypeExpr::Named("Int".into());
            let _ = analyze_expr(
                fn_name,
                base,
                Some(&bytes_ty),
                env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            let _ = analyze_expr(
                fn_name,
                index,
                Some(&int_ty),
                env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            bytes_ty
        }

        Expr::Slice { base, start, end } => {
            let bytes_ty = TypeExpr::Named("Bytes".into());
            let int_ty = TypeExpr::Named("Int".into());
            let _ = analyze_expr(
                fn_name,
                base,
                Some(&bytes_ty),
                env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            if let Some(s) = start {
                let _ = analyze_expr(
                    fn_name,
                    s,
                    Some(&int_ty),
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
            }
            if let Some(e) = end {
                let _ = analyze_expr(
                    fn_name,
                    e,
                    Some(&int_ty),
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
            }
            bytes_ty
        }

        Expr::IsType { expr: inner, .. } => {
            let _ = analyze_expr(fn_name, inner, None, env, vc, fn_param_types, fn_ret_types);
            TypeExpr::Named("Bool".into())
        }

        Expr::Cast { expr: inner, ty } => {
            let _ = analyze_expr(fn_name, inner, None, env, vc, fn_param_types, fn_ret_types);
            ty.clone()
        }

        Expr::Invoke { callee, args } => {
            let prog_ty = TypeExpr::Named("Program".into());
            let _ = analyze_expr(
                fn_name,
                callee,
                Some(&prog_ty),
                env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            for item in args {
                let (ListItem::Elem(e) | ListItem::Spread(e)) = item;
                let _ = analyze_expr(fn_name, e, None, env, vc, fn_param_types, fn_ret_types);
            }
            TypeExpr::Named("Any".into())
        }

        Expr::Call { callee, args } => {
            if callee == "tree_hash" || callee == "sha256tree" {
                if let Some(Expr::Ident(vname)) = args.first() {
                    vc.entry(vname.clone()).or_default().has_tree_hash = true;
                }
            }
            // Detect structural `f(..., param.rest, ...)` self-recursion
            if callee == fn_name {
                for a in args.iter() {
                    if let Expr::Field { base, field } = a {
                        if field == "rest" {
                            if let Expr::Ident(vname) = base.as_ref() {
                                vc.entry(vname.clone()).or_default().steps_rest_in_rec = true;
                            }
                        }
                    }
                }
            }

            if let Some(param_tys) = fn_param_types.get(callee) {
                for (idx, a) in args.iter_mut().enumerate() {
                    let exp = param_tys.get(idx).and_then(|o| o.as_ref());
                    let _ = analyze_expr(fn_name, a, exp, env, vc, fn_param_types, fn_ret_types);
                }
                return fn_ret_types
                    .get(callee)
                    .and_then(|o| o.clone())
                    .unwrap_or_else(|| TypeExpr::Named("Any".into()));
            }

            analyze_builtin_call(fn_name, callee, args, env, vc, fn_param_types, fn_ret_types)
        }

        Expr::StructInit { name, fields } => {
            for (fname, fval) in fields.iter_mut() {
                let exp = builtin_condition_field_type(name, fname);
                let _ = analyze_expr(
                    fn_name,
                    fval,
                    exp.as_ref(),
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                );
            }
            if condition_capability(name).is_some() {
                TypeExpr::Named("Condition".into())
            } else {
                TypeExpr::Named(name.clone())
            }
        }

        Expr::ListLit(items) => {
            let mut elem_tys = Vec::new();
            for item in items.iter_mut() {
                match item {
                    ListItem::Elem(e) => {
                        let t =
                            analyze_expr(fn_name, e, None, env, vc, fn_param_types, fn_ret_types);
                        elem_tys.push(t);
                    }
                    ListItem::Spread(e) => {
                        let st =
                            analyze_expr(fn_name, e, None, env, vc, fn_param_types, fn_ret_types);
                        if let TypeExpr::List(inner) = st {
                            elem_tys.push(*inner);
                        } else if !matches!(st, TypeExpr::Nil) {
                            elem_tys.push(TypeExpr::Named("Any".into()));
                        }
                    }
                }
            }
            let elem = if elem_tys.is_empty() {
                TypeExpr::Named("Any".into())
            } else {
                join_value_types(&elem_tys)
            };
            // If `items` is a heterogeneous Chialisp tuple-as-list (e.g. `(list hash conds count)`),
            // `blue-types` would otherwise construct `List<Bytes32 | List<Condition> | Int>`.
            // Widening one concrete element with zero-cost `as Any` makes `blue-types` infer `List<Any>`!
            let any_ty = TypeExpr::Named("Any".into());
            let has_explicit_any = elem_tys.contains(&any_ty);
            if elem == any_ty && !elem_tys.is_empty() && !has_explicit_any {
                for item in items.iter_mut() {
                    if let ListItem::Elem(e) = item {
                        if !matches!(e, Expr::Nil) {
                            wrap_cast(e, any_ty.clone());
                            break;
                        }
                    }
                }
            }
            TypeExpr::List(Box::new(elem))
        }

        Expr::Tuple(elems) => {
            let mut ts = Vec::with_capacity(elems.len());
            for e in elems.iter_mut() {
                ts.push(analyze_expr(
                    fn_name,
                    e,
                    None,
                    env,
                    vc,
                    fn_param_types,
                    fn_ret_types,
                ));
            }
            if ts.len() == 2 {
                // `(elem, nil)` -> `List<elem>`!
                if matches!(ts[1], TypeExpr::Nil) {
                    return TypeExpr::List(Box::new(ts[0].clone()));
                }
                // `(elem, List<elem>)` is a cons onto a typed list -> `List<elem>`!
                if let TypeExpr::List(ref inner) = ts[1] {
                    return TypeExpr::List(Box::new(join_two_non_nil(&ts[0], inner)));
                }
            }
            TypeExpr::Tuple(ts)
        }

        Expr::Block { stmts, expr: tail } => {
            let mut sub_env = env.clone();
            let mut ignored_rets = Vec::new();
            analyze_stmts(
                fn_name,
                stmts,
                &mut sub_env,
                vc,
                fn_param_types,
                fn_ret_types,
                &mut ignored_rets,
            );
            analyze_expr(
                fn_name,
                tail,
                expected,
                &mut sub_env,
                vc,
                fn_param_types,
                fn_ret_types,
            )
        }

        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let bool_ty = TypeExpr::Named("Bool".into());
            let _ = analyze_expr(
                fn_name,
                cond,
                Some(&bool_ty),
                env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            let tt = analyze_expr(
                fn_name,
                then_expr,
                expected,
                env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            let et = analyze_expr(
                fn_name,
                else_expr,
                expected,
                env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            // In Chialisp, `()` is `false`! Rewrite `(if c bool_expr ())` -> `if c { bool_expr } else { false }`!
            if tt == bool_ty && matches!(else_expr.as_ref(), Expr::Nil) {
                **else_expr = Expr::Bool(false);
                return bool_ty;
            }
            if et == bool_ty && matches!(then_expr.as_ref(), Expr::Nil) {
                **then_expr = Expr::Bool(false);
                return bool_ty;
            }
            join_value_types(&[tt, et])
        }

        Expr::Lambda { params, body, .. } => {
            let mut sub_env = env.clone();
            for p in params.iter() {
                sub_env.insert(p.name.clone(), p.ty.clone());
            }
            let bt = analyze_expr(
                fn_name,
                body,
                None,
                &mut sub_env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            TypeExpr::Fn {
                params: params.clone(),
                ret: Box::new(bt),
            }
        }

        Expr::ForFold {
            init_expr,
            result_expr,
            ..
        } => {
            let it = analyze_expr(
                fn_name,
                init_expr,
                expected,
                env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            let rt = analyze_expr(
                fn_name,
                result_expr,
                expected,
                env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            join_value_types(&[it, rt])
        }

        Expr::ForMap { result_expr, .. } => {
            let rt = analyze_expr(
                fn_name,
                result_expr,
                None,
                env,
                vc,
                fn_param_types,
                fn_ret_types,
            );
            TypeExpr::List(Box::new(rt))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_builtin_call(
    fn_name: &str,
    callee: &str,
    args: &mut [Expr],
    env: &mut BTreeMap<String, TypeExpr>,
    vc: &mut BTreeMap<String, VarConstraint>,
    fn_param_types: &BTreeMap<String, Vec<Option<TypeExpr>>>,
    fn_ret_types: &BTreeMap<String, Option<TypeExpr>>,
) -> TypeExpr {
    let t = |n: &str| TypeExpr::Named(n.into());
    match callee {
        "sha256" | "keccak256" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, Some(&t("Bytes")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Bytes32")
        }
        "concat" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, Some(&t("Bytes")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Bytes")
        }
        "strlen" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("Bytes")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Int")
        }
        "substr" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("Bytes")), env, vc, fn_param_types, fn_ret_types);
            }
            for a in args.iter_mut().skip(1) {
                let _ = analyze_expr(fn_name, a, Some(&t("Int")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Bytes")
        }
        "gt_bytes" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, Some(&t("Bytes")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Bool")
        }
        "tree_hash" | "sha256tree" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, None, env, vc, fn_param_types, fn_ret_types);
            }
            t("Bytes32")
        }
        "tree_hash_atom" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, None, env, vc, fn_param_types, fn_ret_types);
            }
            t("Bytes32")
        }
        "tree_hash_pair" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, Some(&t("Bytes32")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Bytes32")
        }
        "curry_tree_hash" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("Bytes32")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a1) = args.get_mut(1) {
                let list_b32 = TypeExpr::List(Box::new(t("Bytes32")));
                let _ = analyze_expr(fn_name, a1, Some(&list_b32), env, vc, fn_param_types, fn_ret_types);
            }
            t("Bytes32")
        }
        "coinid" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("Bytes32")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = analyze_expr(fn_name, a1, Some(&t("Bytes32")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a2) = args.get_mut(2) {
                let _ = analyze_expr(fn_name, a2, Some(&t("Int")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Bytes32")
        }
        "divmod" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, Some(&t("Int")), env, vc, fn_param_types, fn_ret_types);
            }
            TypeExpr::Tuple(vec![t("Int"), t("Int")])
        }
        "modpow" | "lognot" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, Some(&t("Int")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Int")
        }
        "clvm_verify" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("Int")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a1) = args.get_mut(1) {
                let exp_idx = if matches!(a1, Expr::Int(_) | Expr::BigInt { .. }) {
                    t("Int")
                } else {
                    t("Bytes")
                };
                let _ = analyze_expr(fn_name, a1, Some(&exp_idx), env, vc, fn_param_types, fn_ret_types);
            }
            for a in args.iter_mut().skip(2) {
                let _ = analyze_expr(fn_name, a, None, env, vc, fn_param_types, fn_ret_types);
            }
            TypeExpr::Unit
        }
        "keccak256_verify" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("Bytes")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = analyze_expr(fn_name, a1, Some(&t("Bytes32")), env, vc, fn_param_types, fn_ret_types);
            }
            TypeExpr::Unit
        }
        "secp256k1_verify" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("K1PublicKey")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = analyze_expr(fn_name, a1, Some(&t("Bytes32")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a2) = args.get_mut(2) {
                let _ = analyze_expr(fn_name, a2, Some(&t("K1Signature")), env, vc, fn_param_types, fn_ret_types);
            }
            TypeExpr::Unit
        }
        "secp256r1_verify" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("R1PublicKey")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = analyze_expr(fn_name, a1, Some(&t("Bytes32")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a2) = args.get_mut(2) {
                let _ = analyze_expr(fn_name, a2, Some(&t("R1Signature")), env, vc, fn_param_types, fn_ret_types);
            }
            TypeExpr::Unit
        }
        "point_add" | "g1_add" | "g1_subtract" | "g1_negate" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, Some(&t("PublicKey")), env, vc, fn_param_types, fn_ret_types);
            }
            t("PublicKey")
        }
        "g1_multiply" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("PublicKey")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = analyze_expr(fn_name, a1, Some(&t("Int")), env, vc, fn_param_types, fn_ret_types);
            }
            t("PublicKey")
        }
        "pubkey_for_exp" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("Int")), env, vc, fn_param_types, fn_ret_types);
            }
            t("PublicKey")
        }
        "g2_add" | "g2_subtract" | "g2_negate" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, Some(&t("Signature")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Signature")
        }
        "g2_multiply" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = analyze_expr(fn_name, a0, Some(&t("Signature")), env, vc, fn_param_types, fn_ret_types);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = analyze_expr(fn_name, a1, Some(&t("Int")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Signature")
        }
        "g1_map" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, Some(&t("Bytes")), env, vc, fn_param_types, fn_ret_types);
            }
            t("PublicKey")
        }
        "g2_map" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, Some(&t("Bytes")), env, vc, fn_param_types, fn_ret_types);
            }
            t("Signature")
        }
        "bls_pairing_identity" => {
            for (idx, a) in args.iter_mut().enumerate() {
                let exp = if idx % 2 == 0 {
                    t("PublicKey")
                } else {
                    t("Signature")
                };
                let _ = analyze_expr(fn_name, a, Some(&exp), env, vc, fn_param_types, fn_ret_types);
            }
            TypeExpr::Unit
        }
        "bls_verify" => {
            for (idx, a) in args.iter_mut().enumerate() {
                let exp = if idx == 0 {
                    t("Signature")
                } else if idx % 2 == 1 {
                    t("PublicKey")
                } else {
                    t("Bytes")
                };
                let _ = analyze_expr(fn_name, a, Some(&exp), env, vc, fn_param_types, fn_ret_types);
            }
            TypeExpr::Unit
        }
        "deep_equal" => {
            for a in args {
                let _ = analyze_expr(fn_name, a, None, env, vc, fn_param_types, fn_ret_types);
            }
            t("Bool")
        }
        _ => {
            for a in args {
                let _ = analyze_expr(fn_name, a, None, env, vc, fn_param_types, fn_ret_types);
            }
            t("Any")
        }
    }
}

fn builtin_condition_field_type(cond_name: &str, field_name: &str) -> Option<TypeExpr> {
    let t = |n: &str| TypeExpr::Named(n.into());
    match (cond_name, field_name) {
        ("CreateCoin" | "ReserveCreateCoin", "puzzle_hash")
        | ("AssertCoinAnnouncement" | "AssertPuzzleAnnouncement", "id")
        | ("AssertConcurrentSpend" | "AssertMyCoinId", "coin_id")
        | ("AssertConcurrentPuzzle" | "AssertMyPuzzleHash", "puzzle_hash")
        | ("AssertMyParentId", "parent_id") => Some(t("Bytes32")),

        ("CreateCoin" | "ReserveCreateCoin" | "ReserveFee" | "AssertMyAmount", "amount")
        | ("SendMessage" | "ReceiveMessage", "mode")
        | ("Softfork", "cost")
        | (
            "AssertMyBirthSeconds"
            | "AssertSecondsRelative"
            | "AssertSecondsAbsolute"
            | "AssertBeforeSecondsRelative"
            | "AssertBeforeSecondsAbsolute",
            "seconds",
        )
        | (
            "AssertMyBirthHeight"
            | "AssertHeightRelative"
            | "AssertHeightAbsolute"
            | "AssertBeforeHeightRelative"
            | "AssertBeforeHeightAbsolute",
            "height",
        ) => Some(t("Int")),

        (
            "AggSigParent"
            | "AggSigPuzzle"
            | "AggSigAmount"
            | "AggSigPuzzleAmount"
            | "AggSigParentAmount"
            | "AggSigParentPuzzle"
            | "AggSigUnsafe"
            | "AggSigMe",
            "public_key" | "pubkey",
        ) => Some(t("PublicKey")),

        (
            "AggSigParent"
            | "AggSigPuzzle"
            | "AggSigAmount"
            | "AggSigPuzzleAmount"
            | "AggSigParentAmount"
            | "AggSigParentPuzzle"
            | "AggSigUnsafe"
            | "AggSigMe"
            | "CreateCoinAnnouncement"
            | "CreatePuzzleAnnouncement"
            | "SendMessage"
            | "ReceiveMessage",
            "message",
        ) => Some(t("Bytes")),

        _ => None,
    }
}

fn solve_var_constraint(vc: &VarConstraint) -> TypeExpr {
    let any = TypeExpr::Named("Any".into());

    let non_trivial_sinks: Vec<&TypeExpr> = vc
        .sinks
        .iter()
        .filter(|t| !is_any_or_nil(t))
        .collect();

    // If projected via `.first`/`.rest` AND also fed into an atom/callable sink -> recursive S-expr (`Any`)!
    if vc.has_pair_proj {
        let has_atom_or_prog_sink = non_trivial_sinks
            .iter()
            .any(|t| !matches!(t, TypeExpr::List(_) | TypeExpr::Tuple(_)));
        if has_atom_or_prog_sink {
            return any;
        }
        // Structural list recursion parameter (`if xs is nil` + `f(..., xs.rest, ...)`) -> `List<Any>` (or refined `List<T>`)!
        if vc.has_nil_guard && vc.steps_rest_in_rec {
            for s in &non_trivial_sinks {
                if let TypeExpr::List(inner) = s {
                    return TypeExpr::List(inner.clone());
                }
            }
            return TypeExpr::List(Box::new(any));
        }
        for s in &non_trivial_sinks {
            if matches!(s, TypeExpr::List(_) | TypeExpr::Tuple(_)) {
                return (*s).clone();
            }
        }
        return any;
    }

    if non_trivial_sinks.is_empty() {
        return any;
    }

    // If `tree_hash(x)` was called on `x`, keep `x` as `Program` (if invoked) or `Any` unless
    // `x` has an explicit fixed-atom constraint (`Bytes32`, `PublicKey`, `Int`, etc.)
    if vc.has_tree_hash {
        let has_prog = non_trivial_sinks
            .iter()
            .any(|t| matches!(t, TypeExpr::Named(n) if n == "Program"));
        if has_prog {
            return TypeExpr::Named("Program".into());
        }
        let all_generic_bytes = non_trivial_sinks
            .iter()
            .all(|t| matches!(t, TypeExpr::Named(n) if n == "Bytes"));
        if all_generic_bytes {
            return any;
        }
    }

    // Intersect sink requirements: pick the most specific subtype when all sinks lie in one domain,
    // or widen to `Any` when untyped Chialisp puns the same variable across incompatible domains!
    let mut current = non_trivial_sinks[0].clone();
    for s in &non_trivial_sinks[1..] {
        let Some(refined) = intersect_sink_types(&current, s) else {
            return any;
        };
        current = refined;
    }

    // Note: if `vc.has_nil_guard` on a non-`List`, non-`Bytes`, non-`Any` type (e.g. `Bytes32` or `Int`),
    // wait: for `Int`, `(if x ...)` in Chialisp tests `x != 0`, NOT `Int | nil`, so keep `Int`!
    // For `Tuple` / `Bytes32` / `PublicKey` tested for `nil`, widen to `T | nil`!
    if vc.has_nil_guard
        && !matches!(&current, TypeExpr::List(_) | TypeExpr::Nil)
        && !matches!(&current, TypeExpr::Named(n) if n == "Int" || n == "Bool" || n == "Bytes" || n == "Any")
    {
        return TypeExpr::Union(vec![current, TypeExpr::Nil]);
    }

    current
}

fn intersect_sink_types(a: &TypeExpr, b: &TypeExpr) -> Option<TypeExpr> {
    if a == b {
        return Some(a.clone());
    }
    match (a, b) {
        (TypeExpr::Named(na), TypeExpr::Named(nb)) => {
            if na == "Any" {
                return Some(b.clone());
            }
            if nb == "Any" {
                return Some(a.clone());
            }
            if is_bytes_subtype(na) && nb == "Bytes" {
                return Some(a.clone());
            }
            if na == "Bytes" && is_bytes_subtype(nb) {
                return Some(b.clone());
            }
            // `Bytes32` vs `K1PublicKey` etc. are disjoint fixed sizes -> conflict (`None` -> `Any`)
            None
        }
        (TypeExpr::List(ia), TypeExpr::List(ib)) => {
            intersect_sink_types(ia, ib).map(|i| TypeExpr::List(Box::new(i)))
        }
        _ => None,
    }
}

fn join_value_types(types: &[TypeExpr]) -> TypeExpr {
    let any = TypeExpr::Named("Any".into());
    let mut non_nil: Vec<TypeExpr> = Vec::new();
    let mut saw_nil = false;
    for t in types {
        match t {
            TypeExpr::Nil | TypeExpr::Unit => saw_nil = true,
            TypeExpr::Union(parts) => {
                for p in parts {
                    if matches!(p, TypeExpr::Nil | TypeExpr::Unit) {
                        saw_nil = true;
                    } else if !non_nil.contains(p) {
                        non_nil.push(p.clone());
                    }
                }
            }
            other => {
                if !non_nil.contains(other) {
                    non_nil.push(other.clone());
                }
            }
        }
    }

    if non_nil.is_empty() {
        return TypeExpr::Nil;
    }

    let mut acc = non_nil[0].clone();
    for t in &non_nil[1..] {
        acc = join_two_non_nil(&acc, t);
        if acc == any {
            return any;
        }
    }

    if saw_nil {
        match &acc {
            TypeExpr::List(_) => acc,
            // `(H, T)` joined with `nil` (recursive Lisp `(if xs (c head (rec ...)) ())`) -> `List<Any>` / `List<H>`!
            TypeExpr::Tuple(ts) if ts.len() == 2 && tuple_tail_can_terminate_nil(&ts[1]) => {
                let elem = join_list_tail_elem(&ts[0], &ts[1]);
                TypeExpr::List(Box::new(elem))
            }
            TypeExpr::Named(n) if n == "Bytes" || n == "String" || n == "Any" => acc,
            TypeExpr::Named(n) if condition_capability(n).is_some() || n == "Condition" => {
                TypeExpr::Union(vec![TypeExpr::Named("Condition".into()), TypeExpr::Nil])
            }
            _ => TypeExpr::Union(vec![acc, TypeExpr::Nil]),
        }
    } else {
        acc
    }
}

fn tuple_tail_can_terminate_nil(tail: &TypeExpr) -> bool {
    match tail {
        TypeExpr::Nil | TypeExpr::List(_) => true,
        TypeExpr::Named(n) if n == "Any" => true,
        TypeExpr::Union(parts) => parts.iter().any(tuple_tail_can_terminate_nil),
        _ => false,
    }
}

fn join_list_tail_elem(head: &TypeExpr, tail: &TypeExpr) -> TypeExpr {
    match tail {
        TypeExpr::Nil => head.clone(),
        TypeExpr::List(inner) => join_two_non_nil(head, inner),
        TypeExpr::Union(parts) => {
            let mut acc = head.clone();
            for p in parts {
                if !matches!(p, TypeExpr::Nil) {
                    acc = join_list_tail_elem(&acc, p);
                }
            }
            acc
        }
        _ => TypeExpr::Named("Any".into()),
    }
}

fn join_two_non_nil(a: &TypeExpr, b: &TypeExpr) -> TypeExpr {
    let any = TypeExpr::Named("Any".into());
    if a == b {
        return a.clone();
    }
    match (a, b) {
        (TypeExpr::Named(na), _) if na == "Any" => any,
        (_, TypeExpr::Named(nb)) if nb == "Any" => any,
        (TypeExpr::Named(na), TypeExpr::Named(nb)) => {
            if is_bytes_subtype(na) && is_bytes_subtype(nb) {
                return TypeExpr::Named("Bytes".into());
            }
            let a_cond = na == "Condition" || condition_capability(na).is_some();
            let b_cond = nb == "Condition" || condition_capability(nb).is_some();
            if a_cond && b_cond {
                return TypeExpr::Named("Condition".into());
            }
            any
        }
        (TypeExpr::List(ia), TypeExpr::List(ib)) => {
            TypeExpr::List(Box::new(join_two_non_nil(ia, ib)))
        }
        // `(E, List<E>)` + `List<E>` -> `List<E>`!
        (TypeExpr::Tuple(ts), TypeExpr::List(ib))
        | (TypeExpr::List(ib), TypeExpr::Tuple(ts))
            if ts.len() == 2 =>
        {
            let head_j = join_two_non_nil(&ts[0], ib);
            let tail_j = join_two_non_nil(&ts[1], &TypeExpr::List(ib.clone()));
            if let TypeExpr::List(tj) = tail_j {
                TypeExpr::List(Box::new(join_two_non_nil(&head_j, &tj)))
            } else {
                any
            }
        }
        (TypeExpr::Tuple(ta), TypeExpr::Tuple(tb)) if ta.len() == tb.len() => TypeExpr::Tuple(
            ta.iter()
                .zip(tb.iter())
                .map(|(x, y)| join_two_non_nil(x, y))
                .collect(),
        ),
        _ => any,
    }
}

fn is_bytes_subtype(name: &str) -> bool {
    matches!(
        name,
        "Bytes"
            | "Bytes32"
            | "Bytes48"
            | "PublicKey"
            | "Signature"
            | "K1PublicKey"
            | "R1PublicKey"
            | "K1Signature"
            | "R1Signature"
            | "String"
    )
}

fn is_any_or_nil(t: &TypeExpr) -> bool {
    matches!(t, TypeExpr::Nil | TypeExpr::Unit)
        || matches!(t, TypeExpr::Named(n) if n == "Any")
}

// ============================================================================
// Pass B: Zero-Cost Domain Coercions (`as Int` / `as Bytes`)
// ============================================================================

fn apply_domain_coercions(module: &mut Module, const_types: &BTreeMap<String, TypeExpr>) {
    let mut fn_sigs: BTreeMap<String, (Vec<TypeExpr>, TypeExpr)> = BTreeMap::new();
    for item in &module.items {
        if let Item::Fn(f) = item {
            let ps = f.params.iter().map(|p| p.ty.clone()).collect();
            let rt = f
                .ret_ty
                .clone()
                .unwrap_or_else(|| TypeExpr::Named("Any".into()));
            fn_sigs.insert(f.name.clone(), (ps, rt));
        }
    }

    let mut running_consts = const_types.clone();
    for item in &mut module.items {
        match item {
            Item::Const(c) => {
                // Skip `const X: Bytes = 203;` single-byte unsigned constant idiom!
                let is_unsigned_byte_const = matches!(
                    (&c.ty, &c.value),
                    (TypeExpr::Named(n), Expr::Int(_)) if n == "Bytes" || n == "Bytes32" || n == "Bytes48"
                );
                if !is_unsigned_byte_const {
                    let vt = coerce_expr(&mut c.value, None, &running_consts, &fn_sigs);
                    if matches!(&c.ty, TypeExpr::Named(n) if n == "Any") && !is_any_or_nil(&vt) {
                        c.ty = vt;
                    }
                }
                running_consts.insert(c.name.clone(), c.ty.clone());
            }
            Item::Fn(f) => {
                let mut env = running_consts.clone();
                for p in &f.params {
                    env.insert(p.name.clone(), p.ty.clone());
                }
                let ret_ty = f
                    .ret_ty
                    .clone()
                    .unwrap_or_else(|| TypeExpr::Named("Any".into()));
                coerce_stmts(&mut f.body, &mut env, &fn_sigs, &ret_ty);
            }
            _ => {}
        }
    }
}

fn coerce_stmts(
    stmts: &mut [Stmt],
    env: &mut BTreeMap<String, TypeExpr>,
    fn_sigs: &BTreeMap<String, (Vec<TypeExpr>, TypeExpr)>,
    ret_ty: &TypeExpr,
) {
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                let vt = coerce_expr(value, ty.as_ref(), env, fn_sigs);
                let final_t = ty.clone().unwrap_or(vt);
                env.insert(name.clone(), final_t);
            }
            Stmt::Assert { cond, .. } => {
                let b = TypeExpr::Named("Bool".into());
                let _ = coerce_expr(cond, Some(&b), env, fn_sigs);
                let mut discarded_else = env.clone();
                narrow_simple_is_type(cond, env, &mut discarded_else);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let b = TypeExpr::Named("Bool".into());
                let _ = coerce_expr(cond, Some(&b), env, fn_sigs);
                let mut t_env = env.clone();
                let mut e_env = env.clone();
                narrow_simple_is_type(cond, &mut t_env, &mut e_env);
                coerce_stmts(then_branch, &mut t_env, fn_sigs, ret_ty);
                if let Some(eb) = else_branch {
                    coerce_stmts(eb, &mut e_env, fn_sigs, ret_ty);
                } else if branch_always_diverges(then_branch) {
                    *env = e_env;
                }
            }
            Stmt::Return {
                value: Some(expr), ..
            } => {
                let _ = coerce_expr(expr, Some(ret_ty), env, fn_sigs);
            }
            Stmt::Emit { condition, .. } => {
                let c = TypeExpr::Named("Condition".into());
                let _ = coerce_expr(condition, Some(&c), env, fn_sigs);
            }
            Stmt::Expr(expr) | Stmt::Prove { expr, .. } => {
                let _ = coerce_expr(expr, None, env, fn_sigs);
            }
            _ => {}
        }
    }
}

fn narrow_simple_is_type(
    cond: &Expr,
    t_env: &mut BTreeMap<String, TypeExpr>,
    e_env: &mut BTreeMap<String, TypeExpr>,
) {
    match cond {
        Expr::IsType { expr, ty } => {
            if let Expr::Ident(v) = expr.as_ref() {
                if matches!(ty, TypeExpr::Nil) {
                    t_env.insert(v.clone(), TypeExpr::Nil);
                    if let Some(cur) = e_env.get(v).cloned() {
                        e_env.insert(v.clone(), strip_nil_for_coerce(&cur));
                    }
                } else {
                    t_env.insert(v.clone(), ty.clone());
                }
            }
        }
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => {
            narrow_simple_is_type(inner, e_env, t_env);
        }
        Expr::Binary {
            op: BinOp::LogAnd | BinOp::BitAnd,
            left,
            right,
        } => {
            let mut mid_e = e_env.clone();
            narrow_simple_is_type(left, t_env, &mut mid_e);
            narrow_simple_is_type(right, t_env, &mut mid_e);
        }
        _ => {}
    }
}

fn strip_nil_for_coerce(ty: &TypeExpr) -> TypeExpr {
    match ty {
        TypeExpr::List(inner) => {
            TypeExpr::Tuple(vec![(**inner).clone(), TypeExpr::List(inner.clone())])
        }
        TypeExpr::Union(parts) => {
            let kept: Vec<TypeExpr> = parts
                .iter()
                .filter(|p| !matches!(p, TypeExpr::Nil))
                .cloned()
                .collect();
            if kept.len() == 1 {
                kept.into_iter().next().unwrap()
            } else if kept.is_empty() {
                TypeExpr::Named("Any".into())
            } else {
                TypeExpr::Union(kept)
            }
        }
        other => other.clone(),
    }
}

fn branch_always_diverges(stmts: &[Stmt]) -> bool {
    stmts
        .last()
        .is_some_and(|s| matches!(s, Stmt::Return { .. } | Stmt::Fail { .. }))
}

fn coerce_expr(
    expr: &mut Expr,
    expected: Option<&TypeExpr>,
    env: &BTreeMap<String, TypeExpr>,
    fn_sigs: &BTreeMap<String, (Vec<TypeExpr>, TypeExpr)>,
) -> TypeExpr {
    let int_ty = TypeExpr::Named("Int".into());
    let bytes_ty = TypeExpr::Named("Bytes".into());
    let bool_ty = TypeExpr::Named("Bool".into());

    let actual_ty = match expr {
        Expr::Int(_) | Expr::BigInt { .. } => int_ty.clone(),
        Expr::Bytes(b) => match b.len() {
            32 => TypeExpr::Named("Bytes32".into()),
            48 => TypeExpr::Named("Bytes48".into()),
            _ => bytes_ty.clone(),
        },
        Expr::Str(_) => bytes_ty.clone(),
        Expr::Bool(_) => bool_ty.clone(),
        Expr::Nil => TypeExpr::Nil,
        Expr::Ident(name) => env
            .get(name)
            .cloned()
            .unwrap_or_else(|| TypeExpr::Named("Any".into())),

        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Neg => {
                let _ = coerce_expr(inner, Some(&int_ty), env, fn_sigs);
                int_ty.clone()
            }
            UnaryOp::Not => {
                let _ = coerce_expr(inner, Some(&bool_ty), env, fn_sigs);
                bool_ty.clone()
            }
        },

        Expr::Binary { op, left, right } => match op {
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::UShr
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor => {
                let _ = coerce_expr(left, Some(&int_ty), env, fn_sigs);
                let _ = coerce_expr(right, Some(&int_ty), env, fn_sigs);
                int_ty.clone()
            }
            BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le => {
                let _ = coerce_expr(left, Some(&int_ty), env, fn_sigs);
                let _ = coerce_expr(right, Some(&int_ty), env, fn_sigs);
                bool_ty.clone()
            }
            BinOp::LogAnd => {
                let _ = coerce_expr(left, Some(&bool_ty), env, fn_sigs);
                let mut t_env = env.clone();
                let mut e_env = env.clone();
                narrow_simple_is_type(left, &mut t_env, &mut e_env);
                let _ = coerce_expr(right, Some(&bool_ty), &t_env, fn_sigs);
                bool_ty.clone()
            }
            BinOp::LogOr => {
                let _ = coerce_expr(left, Some(&bool_ty), env, fn_sigs);
                let mut t_env = env.clone();
                let mut e_env = env.clone();
                narrow_simple_is_type(left, &mut t_env, &mut e_env);
                let _ = coerce_expr(right, Some(&bool_ty), &e_env, fn_sigs);
                bool_ty.clone()
            }
            BinOp::Eq | BinOp::Ne => {
                let lt = coerce_expr(left, None, env, fn_sigs);
                let rt = coerce_expr(right, None, env, fn_sigs);
                if !types_comparable(&lt, &rt) {
                    wrap_cast(right, TypeExpr::Named("Any".into()));
                }
                bool_ty.clone()
            }
        },

        Expr::Field { base, field } => {
            let bt = coerce_expr(base, None, env, fn_sigs);
            if (field == "first" || field == "rest") && !supports_pair_field(&bt) {
                wrap_cast(base, TypeExpr::Named("Any".into()));
                TypeExpr::Named("Any".into())
            } else {
                match (field.as_str(), bt) {
                    ("first", TypeExpr::List(inner)) => *inner,
                    ("rest", TypeExpr::List(inner)) => TypeExpr::List(inner),
                    ("first", TypeExpr::Tuple(ts)) if !ts.is_empty() => ts[0].clone(),
                    ("rest", TypeExpr::Tuple(ts)) if ts.len() == 2 => ts[1].clone(),
                    ("length", _) => int_ty.clone(),
                    _ => TypeExpr::Named("Any".into()),
                }
            }
        }

        Expr::Index { base, index } => {
            let _ = coerce_expr(base, Some(&bytes_ty), env, fn_sigs);
            let _ = coerce_expr(index, Some(&int_ty), env, fn_sigs);
            bytes_ty.clone()
        }

        Expr::Slice { base, start, end } => {
            let _ = coerce_expr(base, Some(&bytes_ty), env, fn_sigs);
            if let Some(s) = start {
                let _ = coerce_expr(s, Some(&int_ty), env, fn_sigs);
            }
            if let Some(e) = end {
                let _ = coerce_expr(e, Some(&int_ty), env, fn_sigs);
            }
            bytes_ty.clone()
        }

        Expr::IsType { expr: inner, .. } => {
            let _ = coerce_expr(inner, None, env, fn_sigs);
            bool_ty.clone()
        }

        Expr::Cast { expr: inner, ty } => {
            let _ = coerce_expr(inner, None, env, fn_sigs);
            ty.clone()
        }

        Expr::Invoke { callee, args } => {
            let ct = coerce_expr(callee, None, env, fn_sigs);
            if !matches!(&ct, TypeExpr::Fn { .. })
                && !matches!(&ct, TypeExpr::Named(n) if n == "Program" || n == "Any")
            {
                wrap_cast(callee, TypeExpr::Named("Program".into()));
            }
            for item in args {
                let (ListItem::Elem(e) | ListItem::Spread(e)) = item;
                let _ = coerce_expr(e, None, env, fn_sigs);
            }
            TypeExpr::Named("Any".into())
        }

        Expr::Call { callee, args } => {
            if let Some((ptys, rt)) = fn_sigs.get(callee) {
                for (idx, a) in args.iter_mut().enumerate() {
                    let exp = ptys.get(idx);
                    let _ = coerce_expr(a, exp, env, fn_sigs);
                }
                rt.clone()
            } else {
                coerce_builtin_call(callee, args, env, fn_sigs)
            }
        }

        Expr::StructInit { name, fields } => {
            for (fname, fval) in fields.iter_mut() {
                let exp = builtin_condition_field_type(name, fname);
                let _ = coerce_expr(fval, exp.as_ref(), env, fn_sigs);
            }
            if condition_capability(name).is_some() {
                TypeExpr::Named("Condition".into())
            } else {
                TypeExpr::Named(name.clone())
            }
        }

        Expr::ListLit(items) => {
            let mut elem_tys = Vec::new();
            for item in items.iter_mut() {
                match item {
                    ListItem::Elem(e) => {
                        elem_tys.push(coerce_expr(e, None, env, fn_sigs));
                    }
                    ListItem::Spread(e) => {
                        let st = coerce_expr(e, None, env, fn_sigs);
                        match st {
                            TypeExpr::List(inner) => elem_tys.push(*inner),
                            TypeExpr::Nil => {}
                            TypeExpr::Named(ref n) if n == "Any" => {
                                elem_tys.push(TypeExpr::Named("Any".into()));
                            }
                            _ => {
                                wrap_cast(e, TypeExpr::List(Box::new(TypeExpr::Named("Any".into()))));
                                elem_tys.push(TypeExpr::Named("Any".into()));
                            }
                        }
                    }
                }
            }
            let elem = if elem_tys.is_empty() {
                TypeExpr::Named("Any".into())
            } else {
                join_value_types(&elem_tys)
            };
            // If `items` is a heterogeneous Chialisp tuple-as-list (e.g. `(list hash conds count)`),
            // `blue-types` would otherwise construct `List<Bytes32 | List<Condition> | Int>`.
            // Widening one concrete element with zero-cost `as Any` makes `blue-types` infer `List<Any>`!
            let any_ty = TypeExpr::Named("Any".into());
            let has_explicit_any = elem_tys.contains(&any_ty);
            if elem == any_ty && !elem_tys.is_empty() && !has_explicit_any {
                for item in items.iter_mut() {
                    if let ListItem::Elem(e) = item {
                        if !matches!(e, Expr::Nil) {
                            wrap_cast(e, any_ty.clone());
                            break;
                        }
                    }
                }
            }
            TypeExpr::List(Box::new(elem))
        }

        Expr::Tuple(elems) => {
            let ts: Vec<TypeExpr> = elems
                .iter_mut()
                .map(|e| coerce_expr(e, None, env, fn_sigs))
                .collect();
            TypeExpr::Tuple(ts)
        }

        Expr::Block { stmts, expr: tail } => {
            let mut sub_env = env.clone();
            let any = TypeExpr::Named("Any".into());
            coerce_stmts(stmts, &mut sub_env, fn_sigs, &any);
            coerce_expr(tail, expected, &sub_env, fn_sigs)
        }

        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let _ = coerce_expr(cond, Some(&bool_ty), env, fn_sigs);
            let mut t_env = env.clone();
            let mut e_env = env.clone();
            narrow_simple_is_type(cond, &mut t_env, &mut e_env);
            let tt = coerce_expr(then_expr, expected, &t_env, fn_sigs);
            let et = coerce_expr(else_expr, expected, &e_env, fn_sigs);
            join_value_types(&[tt, et])
        }

        Expr::Lambda { params, body, .. } => {
            let mut sub_env = env.clone();
            for p in params.iter() {
                sub_env.insert(p.name.clone(), p.ty.clone());
            }
            let bt = coerce_expr(body, None, &sub_env, fn_sigs);
            TypeExpr::Fn {
                params: params.clone(),
                ret: Box::new(bt),
            }
        }

        _ => TypeExpr::Named("Any".into()),
    };

    if let Some(exp) = expected {
        if needs_domain_cast(&actual_ty, exp) {
            // Special case: `()` in `Bool` context -> `false`!
            if matches!(exp, TypeExpr::Named(n) if n == "Bool") && matches!(expr, Expr::Nil) {
                *expr = Expr::Bool(false);
                return bool_ty;
            }
            wrap_cast(expr, exp.clone());
            return exp.clone();
        }
    }

    actual_ty
}

fn coerce_builtin_call(
    callee: &str,
    args: &mut [Expr],
    env: &BTreeMap<String, TypeExpr>,
    fn_sigs: &BTreeMap<String, (Vec<TypeExpr>, TypeExpr)>,
) -> TypeExpr {
    let t = |n: &str| TypeExpr::Named(n.into());
    match callee {
        "sha256" | "keccak256" => {
            for a in args {
                let _ = coerce_expr(a, Some(&t("Bytes")), env, fn_sigs);
            }
            t("Bytes32")
        }
        "concat" => {
            for a in args {
                let _ = coerce_expr(a, Some(&t("Bytes")), env, fn_sigs);
            }
            t("Bytes")
        }
        "strlen" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("Bytes")), env, fn_sigs);
            }
            t("Int")
        }
        "substr" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("Bytes")), env, fn_sigs);
            }
            for a in args.iter_mut().skip(1) {
                let _ = coerce_expr(a, Some(&t("Int")), env, fn_sigs);
            }
            t("Bytes")
        }
        "gt_bytes" => {
            for a in args {
                let _ = coerce_expr(a, Some(&t("Bytes")), env, fn_sigs);
            }
            t("Bool")
        }
        "tree_hash_atom" => {
            for a in args {
                let at = coerce_expr(a, None, env, fn_sigs);
                let ok = matches!(&at, TypeExpr::Nil)
                    || matches!(&at, TypeExpr::Named(n) if n == "Any" || n == "Int" || n == "Bool" || is_bytes_subtype(n));
                if !ok {
                    wrap_cast(a, t("Bytes"));
                }
            }
            t("Bytes32")
        }
        "tree_hash_pair" => {
            for a in args {
                let _ = coerce_expr(a, Some(&t("Bytes32")), env, fn_sigs);
            }
            t("Bytes32")
        }
        "curry_tree_hash" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("Bytes32")), env, fn_sigs);
            }
            if let Some(a1) = args.get_mut(1) {
                let lb = TypeExpr::List(Box::new(t("Bytes32")));
                let _ = coerce_expr(a1, Some(&lb), env, fn_sigs);
            }
            t("Bytes32")
        }
        "coinid" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("Bytes32")), env, fn_sigs);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = coerce_expr(a1, Some(&t("Bytes32")), env, fn_sigs);
            }
            if let Some(a2) = args.get_mut(2) {
                let _ = coerce_expr(a2, Some(&t("Int")), env, fn_sigs);
            }
            t("Bytes32")
        }
        "divmod" => {
            for a in args {
                let _ = coerce_expr(a, Some(&t("Int")), env, fn_sigs);
            }
            TypeExpr::Tuple(vec![t("Int"), t("Int")])
        }
        "modpow" | "lognot" => {
            for a in args {
                let _ = coerce_expr(a, Some(&t("Int")), env, fn_sigs);
            }
            t("Int")
        }
        "clvm_verify" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("Int")), env, fn_sigs);
            }
            if let Some(a1) = args.get_mut(1) {
                let exp_idx = if matches!(a1, Expr::Int(_) | Expr::BigInt { .. }) {
                    t("Int")
                } else {
                    t("Bytes")
                };
                let _ = coerce_expr(a1, Some(&exp_idx), env, fn_sigs);
            }
            for a in args.iter_mut().skip(2) {
                let _ = coerce_expr(a, None, env, fn_sigs);
            }
            TypeExpr::Unit
        }
        "keccak256_verify" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("Bytes")), env, fn_sigs);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = coerce_expr(a1, Some(&t("Bytes32")), env, fn_sigs);
            }
            TypeExpr::Unit
        }
        "secp256k1_verify" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("K1PublicKey")), env, fn_sigs);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = coerce_expr(a1, Some(&t("Bytes32")), env, fn_sigs);
            }
            if let Some(a2) = args.get_mut(2) {
                let _ = coerce_expr(a2, Some(&t("K1Signature")), env, fn_sigs);
            }
            TypeExpr::Unit
        }
        "secp256r1_verify" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("R1PublicKey")), env, fn_sigs);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = coerce_expr(a1, Some(&t("Bytes32")), env, fn_sigs);
            }
            if let Some(a2) = args.get_mut(2) {
                let _ = coerce_expr(a2, Some(&t("R1Signature")), env, fn_sigs);
            }
            TypeExpr::Unit
        }
        "point_add" | "g1_add" | "g1_subtract" | "g1_negate" => {
            for a in args {
                let _ = coerce_expr(a, Some(&t("PublicKey")), env, fn_sigs);
            }
            t("PublicKey")
        }
        "g1_multiply" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("PublicKey")), env, fn_sigs);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = coerce_expr(a1, Some(&t("Int")), env, fn_sigs);
            }
            t("PublicKey")
        }
        "pubkey_for_exp" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("Int")), env, fn_sigs);
            }
            t("PublicKey")
        }
        "g2_add" | "g2_subtract" | "g2_negate" => {
            for a in args {
                let _ = coerce_expr(a, Some(&t("Signature")), env, fn_sigs);
            }
            t("Signature")
        }
        "g2_multiply" => {
            if let Some(a0) = args.get_mut(0) {
                let _ = coerce_expr(a0, Some(&t("Signature")), env, fn_sigs);
            }
            if let Some(a1) = args.get_mut(1) {
                let _ = coerce_expr(a1, Some(&t("Int")), env, fn_sigs);
            }
            t("Signature")
        }
        "g1_map" => {
            for a in args {
                let _ = coerce_expr(a, Some(&t("Bytes")), env, fn_sigs);
            }
            t("PublicKey")
        }
        "g2_map" => {
            for a in args {
                let _ = coerce_expr(a, Some(&t("Bytes")), env, fn_sigs);
            }
            t("Signature")
        }
        "bls_pairing_identity" => {
            for (idx, a) in args.iter_mut().enumerate() {
                let exp = if idx % 2 == 0 {
                    t("PublicKey")
                } else {
                    t("Signature")
                };
                let _ = coerce_expr(a, Some(&exp), env, fn_sigs);
            }
            TypeExpr::Unit
        }
        "bls_verify" => {
            for (idx, a) in args.iter_mut().enumerate() {
                let exp = if idx == 0 {
                    t("Signature")
                } else if idx % 2 == 1 {
                    t("PublicKey")
                } else {
                    t("Bytes")
                };
                let _ = coerce_expr(a, Some(&exp), env, fn_sigs);
            }
            TypeExpr::Unit
        }
        "tree_hash" | "sha256tree" => {
            for a in args {
                let _ = coerce_expr(a, None, env, fn_sigs);
            }
            t("Bytes32")
        }
        "deep_equal" => {
            for a in args {
                let _ = coerce_expr(a, None, env, fn_sigs);
            }
            t("Bool")
        }
        _ => {
            for a in args {
                let _ = coerce_expr(a, None, env, fn_sigs);
            }
            t("Any")
        }
    }
}

fn supports_pair_field(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::List(_) | TypeExpr::Tuple(_))
        || matches!(ty, TypeExpr::Named(n) if n == "Any")
}

fn types_comparable(a: &TypeExpr, b: &TypeExpr) -> bool {
    !needs_domain_cast(a, b) || !needs_domain_cast(b, a)
}

fn needs_domain_cast(from: &TypeExpr, to: &TypeExpr) -> bool {
    if from == to {
        return false;
    }
    if matches!(from, TypeExpr::Named(n) if n == "Any")
        || matches!(to, TypeExpr::Named(n) if n == "Any")
    {
        return false;
    }
    if let TypeExpr::Union(parts) = to {
        return !parts.iter().any(|p| !needs_domain_cast(from, p));
    }
    if let TypeExpr::Union(parts) = from {
        return parts.iter().any(|p| needs_domain_cast(p, to));
    }
    match (from, to) {
        (TypeExpr::Nil, TypeExpr::Nil | TypeExpr::Unit | TypeExpr::List(_)) => false,
        (TypeExpr::Nil, TypeExpr::Named(tn))
            if matches!(tn.as_str(), "Bytes" | "String" | "Memos") =>
        {
            false
        }
        (TypeExpr::Named(fnm), TypeExpr::Named(tnm)) => {
            if is_bytes_subtype(fnm) && (tnm == "Bytes" || tnm == "String") {
                return false;
            }
            if matches!(fnm.as_str(), "Bytes" | "Bytes32")
                && matches!(
                    tnm.as_str(),
                    "K1PublicKey" | "R1PublicKey" | "K1Signature" | "R1Signature"
                )
            {
                return false;
            }
            let f_cond = fnm == "Condition" || condition_capability(fnm).is_some();
            if f_cond && tnm == "Condition" {
                return false;
            }
            true
        }
        (TypeExpr::List(fa), TypeExpr::List(tb)) => needs_domain_cast(fa, tb),
        (TypeExpr::Tuple(fs), TypeExpr::Tuple(ts)) if fs.len() == ts.len() => fs
            .iter()
            .zip(ts.iter())
            .any(|(a, b)| needs_domain_cast(a, b)),
        (TypeExpr::Tuple(fs), TypeExpr::List(tb)) if fs.len() == 2 => {
            needs_domain_cast(&fs[0], tb)
                || needs_domain_cast(&fs[1], &TypeExpr::List(tb.clone()))
        }
        (TypeExpr::Fn { .. }, TypeExpr::Named(tn)) if tn == "Program" => false,
        (TypeExpr::Named(fnm), TypeExpr::Fn { .. }) if fnm == "Program" => false,
        _ => true,
    }
}

fn wrap_cast(expr: &mut Expr, target_ty: TypeExpr) {
    if matches!(expr, Expr::Cast { ty, .. } if *ty == target_ty) {
        return;
    }
    let inner = std::mem::replace(expr, Expr::Nil);
    *expr = Expr::Cast {
        expr: Box::new(inner),
        ty: target_ty,
    };
}

// ============================================================================
// Transitive `needs` & `fails` Effect Inference + Self-Healing Signature Relaxation
// ============================================================================

pub fn populate_effects(module: &mut Module) {
    let mut direct_needs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut direct_fails: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut call_edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for item in &module.items {
        if let Item::Fn(f) = item {
            let mut needs = BTreeSet::new();
            let mut fails = BTreeSet::new();
            let mut callees = BTreeSet::new();
            scan_stmts_effects(&f.body, &mut needs, &mut fails, &mut callees);
            direct_needs.insert(f.name.clone(), needs);
            direct_fails.insert(f.name.clone(), fails);
            call_edges.insert(f.name.clone(), callees);
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        let fnames: Vec<String> = call_edges.keys().cloned().collect();
        for fname in fnames {
            let callees = call_edges[&fname].clone();
            for callee in callees {
                if let Some(cn) = direct_needs.get(&callee).cloned() {
                    let entry = direct_needs.entry(fname.clone()).or_default();
                    for cap in cn {
                        if entry.insert(cap) {
                            changed = true;
                        }
                    }
                }
                if let Some(cf) = direct_fails.get(&callee).cloned() {
                    let entry = direct_fails.entry(fname.clone()).or_default();
                    for tag in cf {
                        if entry.insert(tag) {
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    for item in &mut module.items {
        if let Item::Fn(f) = item {
            f.needs = direct_needs
                .get(&f.name)
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .collect();
            f.fails = direct_fails
                .get(&f.name)
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .collect();
        }
    }
}

fn scan_stmts_effects(
    stmts: &[Stmt],
    needs: &mut BTreeSet<String>,
    fails: &mut BTreeSet<String>,
    callees: &mut BTreeSet<String>,
) {
    for s in stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::LetStructDestructure { value, .. }
            | Stmt::Emit {
                condition: value, ..
            }
            | Stmt::Prove { expr: value, .. }
            | Stmt::Expr(value) => scan_expr_effects(value, needs, fails, callees),
            Stmt::Return {
                value: Some(v), ..
            } => scan_expr_effects(v, needs, fails, callees),
            Stmt::Assert {
                cond, fail_tag, ..
            } => {
                scan_expr_effects(cond, needs, fails, callees);
                fails.insert(
                    fail_tag
                        .clone()
                        .unwrap_or_else(|| "AssertionFailed".to_string()),
                );
            }
            Stmt::Fail { tag, .. } => {
                fails.insert(tag.clone());
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                scan_expr_effects(cond, needs, fails, callees);
                scan_stmts_effects(then_branch, needs, fails, callees);
                if let Some(eb) = else_branch {
                    scan_stmts_effects(eb, needs, fails, callees);
                }
            }
            Stmt::Consume { args, .. } => {
                for a in args {
                    scan_expr_effects(a, needs, fails, callees);
                }
            }
            Stmt::Return { value: None, .. } => {}
        }
    }
}

fn scan_expr_effects(
    expr: &Expr,
    needs: &mut BTreeSet<String>,
    fails: &mut BTreeSet<String>,
    callees: &mut BTreeSet<String>,
) {
    match expr {
        Expr::StructInit { name, fields } => {
            if let Some(cap) = condition_capability(name) {
                needs.insert(cap.to_string());
            }
            for (_, v) in fields {
                scan_expr_effects(v, needs, fails, callees);
            }
        }
        Expr::Call { callee, args } => {
            callees.insert(callee.clone());
            for a in args {
                scan_expr_effects(a, needs, fails, callees);
            }
        }
        Expr::Invoke { callee, args } => {
            if let Expr::Ident(cname) = callee.as_ref() {
                callees.insert(cname.clone());
            }
            scan_expr_effects(callee, needs, fails, callees);
            for item in args {
                let (ListItem::Elem(e) | ListItem::Spread(e)) = item;
                scan_expr_effects(e, needs, fails, callees);
            }
        }
        Expr::Block { stmts, expr: tail } => {
            scan_stmts_effects(stmts, needs, fails, callees);
            scan_expr_effects(tail, needs, fails, callees);
        }
        Expr::Unary { expr: i, .. }
        | Expr::Field { base: i, .. }
        | Expr::IsType { expr: i, .. }
        | Expr::Cast { expr: i, .. }
        | Expr::Lambda { body: i, .. } => scan_expr_effects(i, needs, fails, callees),
        Expr::Binary { left, right, .. }
        | Expr::Index {
            base: left,
            index: right,
        } => {
            scan_expr_effects(left, needs, fails, callees);
            scan_expr_effects(right, needs, fails, callees);
        }
        Expr::Slice { base, start, end } => {
            scan_expr_effects(base, needs, fails, callees);
            if let Some(s) = start {
                scan_expr_effects(s, needs, fails, callees);
            }
            if let Some(e) = end {
                scan_expr_effects(e, needs, fails, callees);
            }
        }
        Expr::ListLit(items) => {
            for item in items {
                let (ListItem::Elem(e) | ListItem::Spread(e)) = item;
                scan_expr_effects(e, needs, fails, callees);
            }
        }
        Expr::Tuple(elems) => {
            for e in elems {
                scan_expr_effects(e, needs, fails, callees);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_effects(cond, needs, fails, callees);
            scan_expr_effects(then_expr, needs, fails, callees);
            scan_expr_effects(else_expr, needs, fails, callees);
        }
        Expr::ForFold {
            list_expr,
            init_expr,
            body_stmts,
            result_expr,
            ..
        } => {
            scan_expr_effects(list_expr, needs, fails, callees);
            scan_expr_effects(init_expr, needs, fails, callees);
            scan_stmts_effects(body_stmts, needs, fails, callees);
            scan_expr_effects(result_expr, needs, fails, callees);
        }
        Expr::ForMap {
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
            ..
        } => {
            scan_expr_effects(list_expr, needs, fails, callees);
            if let Some(fc) = filter_cond {
                scan_expr_effects(fc, needs, fails, callees);
            }
            scan_stmts_effects(body_stmts, needs, fails, callees);
            scan_expr_effects(result_expr, needs, fails, callees);
        }
        _ => {}
    }
}

fn relax_conflicting_signatures(module: &mut Module, errs: &[String]) -> bool {
    let any = TypeExpr::Named("Any".into());
    let mut changed = false;
    for err in errs {
        // Match `to fn '<fname>'` or `fn '<fname>' declared return type`
        for item in &mut module.items {
            if let Item::Fn(f) = item {
                if err.contains(&format!("fn '{}'", f.name)) {
                    for p in &mut f.params {
                        if err.contains(&format!("('{}')", p.name)) && p.ty != any {
                            p.ty = any.clone();
                            changed = true;
                        }
                    }
                    if err.contains("declared return type") && f.ret_ty.as_ref() != Some(&any) {
                        f.ret_ty = Some(any.clone());
                        changed = true;
                    }
                }
            }
        }
    }
    if !changed {
        // Widen any remaining non-`Any` parameter on functions mentioned by line range
        for item in &mut module.items {
            if let Item::Fn(f) = item {
                for p in &mut f.params {
                    if p.ty != any {
                        p.ty = any.clone();
                        changed = true;
                    }
                }
                if f.ret_ty.as_ref() != Some(&any) {
                    f.ret_ty = Some(any.clone());
                    changed = true;
                }
            }
        }
    }
    changed
}

fn widen_all_signatures_to_any(module: &mut Module) {
    let any = TypeExpr::Named("Any".into());
    for item in &mut module.items {
        if let Item::Fn(f) = item {
            for p in &mut f.params {
                p.ty = any.clone();
            }
            f.ret_ty = Some(any.clone());
        }
    }
}

// ============================================================================
// Pass C & D: Structural `decreases` Inference & `#![total]` Promotion Probe
// ============================================================================

pub fn infer_decreases_measure(f: &FnDecl) -> Option<Expr> {
    let mut rec_calls: Vec<Vec<Expr>> = Vec::new();
    blue_syntax::walk::visit_stmts(&f.body, &mut |e| {
        if let Expr::Call { callee, args } = e {
            if callee == &f.name && args.len() == f.params.len() {
                rec_calls.push(args.clone());
            }
        }
    });
    if rec_calls.is_empty() {
        return None;
    }

    let mut rest_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut first_aliases: BTreeMap<String, String> = BTreeMap::new();
    for s in &f.body {
        if let Stmt::Let {
            name,
            value: Expr::Field { base, field },
            ..
        } = s
        {
            if let Expr::Ident(p) = base.as_ref() {
                if field == "rest" {
                    rest_aliases.insert(name.clone(), p.clone());
                } else if field == "first" {
                    first_aliases.insert(name.clone(), p.clone());
                }
            }
        }
    }

    // 1. Structural list decrease: `decreases { xs.length }`
    for (idx, p) in f.params.iter().enumerate() {
        if !matches!(p.ty, TypeExpr::List(_)) {
            continue;
        }
        let has_nil_guard = f.body.iter().any(|s| {
            matches!(
                s,
                Stmt::If { cond: Expr::IsType { expr: inner, ty: TypeExpr::Nil }, .. }
                    if matches!(inner.as_ref(), Expr::Ident(id) if id == &p.name)
            )
        });
        if !has_nil_guard {
            continue;
        }
        let all_step_rest = rec_calls.iter().all(|args| match &args[idx] {
            Expr::Field { base, field } if field == "rest" => {
                matches!(base.as_ref(), Expr::Ident(id) if id == &p.name)
            }
            Expr::Ident(alias) => rest_aliases.get(alias).is_some_and(|src| src == &p.name),
            _ => false,
        });
        if all_step_rest {
            return Some(Expr::Field {
                base: Box::new(Expr::Ident(p.name.clone())),
                field: "length".to_string(),
            });
        }
    }

    // 2. Binary S-expression tree decrease: `decreases { tree_size(node) }`
    for (idx, p) in f.params.iter().enumerate() {
        let all_sub_child = rec_calls.iter().all(|args| match &args[idx] {
            Expr::Field { base, field } if field == "first" || field == "rest" => {
                matches!(base.as_ref(), Expr::Ident(id) if id == &p.name)
            }
            Expr::Ident(alias) => {
                rest_aliases.get(alias).is_some_and(|src| src == &p.name)
                    || first_aliases.get(alias).is_some_and(|src| src == &p.name)
            }
            _ => false,
        });
        if all_sub_child {
            return Some(Expr::Call {
                callee: "tree_size".to_string(),
                args: vec![Expr::Ident(p.name.clone())],
            });
        }
    }

    // 3. Bounded upward counter decrease: `if idx == bound { return ...; }` + `rec(..., idx + k, ...)`
    for (idx, p) in f.params.iter().enumerate() {
        if !matches!(&p.ty, TypeExpr::Named(n) if n == "Int") {
            continue;
        }
        let bound_expr = f.body.iter().find_map(|s| {
            let Stmt::If {
                cond:
                    Expr::Binary {
                        op: BinOp::Eq,
                        left,
                        right,
                    },
                then_branch,
                ..
            } = s
            else {
                return None;
            };
            if !branch_always_diverges(then_branch) {
                return None;
            }
            if matches!(left.as_ref(), Expr::Ident(id) if id == &p.name) {
                Some((**right).clone())
            } else if matches!(right.as_ref(), Expr::Ident(id) if id == &p.name) {
                Some((**left).clone())
            } else {
                None
            }
        });
        if let Some(bound) = bound_expr {
            let all_inc = rec_calls.iter().all(|args| match &args[idx] {
                Expr::Binary {
                    op: BinOp::Add,
                    left,
                    right,
                } => {
                    (matches!(left.as_ref(), Expr::Ident(id) if id == &p.name)
                        && matches!(right.as_ref(), Expr::Int(k) if *k > 0))
                        || (matches!(right.as_ref(), Expr::Ident(id) if id == &p.name)
                            && matches!(left.as_ref(), Expr::Int(k) if *k > 0))
                }
                _ => false,
            });
            if all_inc {
                return Some(Expr::Binary {
                    op: BinOp::Sub,
                    left: Box::new(bound),
                    right: Box::new(Expr::Ident(p.name.clone())),
                });
            }
        }
    }

    None
}

fn probe_and_apply_totality(module: &mut Module) {
    // 1. Try whole-module `#![total]` first!
    module.is_total = true;
    if check_module_totality(module).is_ok() {
        return;
    }
    module.is_total = false;

    // 2. Otherwise, test each function individually for `#[total]`; if a function cannot prove
    //    `decreases` under `#[total]` (e.g., an upward counter without a caller `requires { idx <= bound }`),
    //    clear any speculative `decreases` that depended on unstated preconditions so compilation never fails.
    let fn_count = module
        .items
        .iter()
        .filter(|it| matches!(it, Item::Fn(_)))
        .count();
    for idx in 0..module.items.len() {
        let is_fn = matches!(module.items[idx], Item::Fn(_));
        if !is_fn {
            continue;
        }
        if let Item::Fn(f) = &mut module.items[idx] {
            f.is_total = true;
        }
        if check_module_totality(module).is_err() {
            if let Item::Fn(f) = &mut module.items[idx] {
                f.is_total = false;
            }
            // If even with `f.is_total = false`, a speculative `f.decreases` fails VCGen
            // (because `vcgen` always verifies `decreases` when present), clear `f.decreases`!
            if check_module_totality(module).is_err() {
                if let Item::Fn(f) = &mut module.items[idx] {
                    f.decreases = None;
                }
            }
        }
    }

    // If every function except at most 1 helper succeeded with `#[total]` (and `fn_count >= 2`
    // and the `#[puzzle]` entrypoint itself is `#[total]`), prefer idiomatic `#![total]` + `#[partial]`!
    let total_fns = module
        .items
        .iter()
        .filter(|it| matches!(it, Item::Fn(f) if f.is_total))
        .count();
    let puzzle_is_total = module
        .items
        .iter()
        .any(|it| matches!(it, Item::Fn(f) if f.is_puzzle && f.is_total));
    if fn_count >= 2 && puzzle_is_total && total_fns + 1 >= fn_count {
        module.is_total = true;
        for item in &mut module.items {
            if let Item::Fn(f) = item {
                if f.is_total {
                    f.is_total = false;
                    f.is_partial = false;
                } else {
                    f.is_partial = true;
                }
            }
        }
    }
}
