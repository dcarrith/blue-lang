//! Function-Level Symbolic VCGen (`requires` / `ensures` / `emitted.*` / `spec fn`),
//! Zero-Byte `ghost` Struct Invariant Prover, Inline `prove!` Cut Lemmas,
//! `#[total]` / `#![total]` Trap-Freedom & `decreases` Termination Verifier,
//! Trust-Boundary `#[puzzle]` Precondition Partitioner, and Symbolic Worst-Case `#[max_cost(N)]` Bounder.

use blue_clvm::{decode_clvm_int, ClvmExpr, ClvmTarget, COST_PER_BYTE};
use blue_syntax::bigint::clvm_int_bytes_to_decimal;
use blue_syntax::walk::free_vars_expr;
use blue_syntax::*;
use blue_verify::{ProofObligation, SmtExpr, SmtSort, VerifyOutcome, Z3Solver};
use std::collections::{BTreeMap, BTreeSet};

/// Lower a standalone `verify name(...) { assume ...; assert ...; }` block with full `BigInt`,
/// `spec fn`, struct field, and `.length`/`strlen` support.
pub fn lower_verify_decl_v014(
    v: &VerifyDecl,
    module: &Module,
    consts: &BTreeMap<String, ClvmExpr>,
    structs: &BTreeMap<String, StructDecl>,
) -> Result<ProofObligation, String> {
    let mut spec_fns = BTreeMap::new();
    for it in &module.items {
        if let Item::Fn(f) = it {
            if f.is_spec || (f.needs.is_empty() && f.fails.is_empty() && !f.is_puzzle) {
                spec_fns.insert(f.name.clone(), f.clone());
            }
        }
    }

    let mut ctx = VcModuleCtx {
        module,
        consts,
        structs,
        all_fns: BTreeMap::new(),
        spec_fns,
        hash_uf_memo: BTreeMap::new(),
        fresh_counter: 0,
    };
    let mut state = SymState::default();

    for p in &v.params {
        let sym = ctx.bind_fresh_param(&p.name, &p.ty, TrustOrigin::Trusted, &mut state)?;
        state.bindings.insert(p.name.clone(), sym);
    }

    let mut goals = Vec::new();
    for stmt in &v.body {
        match stmt {
            VerifyStmt::Let { name, value } => {
                let sv = ctx.eval_sym_val(value, &mut state, 0)?;
                state.bindings.insert(name.clone(), sv);
            }
            VerifyStmt::Assume(e) => {
                let b = ctx.eval_smt_expr(e, &mut state, 0)?;
                state.assumptions.push(b);
            }
            VerifyStmt::Assert(e) => {
                let b = ctx.eval_smt_expr(e, &mut state, 0)?;
                goals.push(b);
            }
        }
    }

    // Determine if any raw `ClvmVal` parameter remained unflattened
    Ok(ProofObligation {
        name: v.name.clone(),
        vars: state.vars,
        assumptions: state.assumptions,
        goal: SmtExpr::And(goals),
    })
}

/// Partition `#[puzzle]` `requires` clauses across the L1 trust boundary:
/// - Clauses touching any uncurried `solution` parameter are prepended as runtime `Stmt::Assert`
///   guards (which Z3 crash-subsumption automatically elides to `0` bytes when downstream-subsumed!).
/// - Clauses touching ONLY `#[curried]` parameters emit `0` on-chain CLVM bytes and are returned as
///   formatted off-chain driver precondition strings for `.driver.rs`, `.driver.ts`, and `.abi.json`.
pub fn partition_puzzle_requires(puzzle_fn: &mut FnDecl) -> Vec<String> {
    if puzzle_fn.requires.is_empty() {
        return Vec::new();
    }

    let any_explicit_curry = puzzle_fn.params.iter().any(|p| p.is_curried);
    let mut curried_names = BTreeSet::new();
    let mut solution_names = BTreeSet::new();
    for p in &puzzle_fn.params {
        if any_explicit_curry && p.is_curried {
            curried_names.insert(p.name.clone());
        } else {
            solution_names.insert(p.name.clone());
        }
    }

    let mut curried_preconditions = Vec::new();
    let mut runtime_asserts = Vec::new();
    let empty_bound = BTreeSet::new();

    for req in &puzzle_fn.requires {
        let mut fv = BTreeSet::new();
        free_vars_expr(req, &empty_bound, &mut fv);
        let touches_solution = fv.iter().any(|v| solution_names.contains(v))
            || (curried_names.is_empty() && !fv.is_empty());
        if touches_solution {
            runtime_asserts.push(Stmt::Assert {
                cond: req.clone(),
                fail_tag: Some("PreconditionFailed".to_string()),
                span: puzzle_fn.span,
            });
        } else {
            curried_preconditions.push(render_contract_expr_compact(req));
        }
    }

    if !runtime_asserts.is_empty() {
        if !puzzle_fn.fails.is_empty()
            && !puzzle_fn.fails.iter().any(|t| t == "PreconditionFailed")
        {
            puzzle_fn.fails.push("PreconditionFailed".to_string());
        }
        runtime_asserts.append(&mut puzzle_fn.body);
        puzzle_fn.body = runtime_asserts;
    }

    curried_preconditions
}

#[derive(Debug, Clone)]
enum SymVal {
    Scalar(SmtExpr),
    Bytes {
        val: SmtExpr,
        len: SmtExpr,
    },
    List {
        val: SmtExpr,
        len: SmtExpr,
        elem_ty: Box<TypeExpr>,
    },
    Struct {
        name: String,
        fields: BTreeMap<String, SymVal>,
    },
    Tuple(Vec<SymVal>),
}

impl SymVal {
    fn as_smt(&self) -> Result<SmtExpr, String> {
        match self {
            Self::Scalar(e) => Ok(e.clone()),
            Self::Bytes { val, .. } | Self::List { val, .. } => Ok(val.clone()),
            Self::Struct { name, fields } => {
                // Allow structural equality via deterministic field tuple hash if single field
                if fields.len() == 1 {
                    fields.values().next().unwrap().as_smt()
                } else {
                    Err(format!(
                        "struct '{name}' cannot be used directly as a scalar arithmetic term in Z3 (project a field such as `{name}.field`)"
                    ))
                }
            }
            Self::Tuple(ts) if ts.is_empty() => Ok(SmtExpr::IntLit(0)),
            Self::Tuple(_) => Err("tuple value must be projected (`.first` / `.rest`) in Z3 contract".into()),
        }
    }

    fn byte_or_list_len(&self) -> Option<SmtExpr> {
        match self {
            Self::Bytes { len, .. } | Self::List { len, .. } => Some(len.clone()),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TrustOrigin {
    /// Curried puzzle parameter, internal helper parameter (checked at call sites),
    /// verified `StructInit`, or standalone `verify` block parameter.
    Trusted,
    /// Narrowed via runtime `if x is T` / `assert x is T` (`lower_is_type_check` verified
    /// top-level fixed byte length or struct `fixed_value` discriminants, NOT `ghost` invariants).
    RuntimeIsCheck,
    /// Uncurried L1 `#[puzzle]` `solution` wire input or zero-op `x as T` static cast.
    UntrustedSolution,
}

#[derive(Debug, Clone)]
struct EmittedCondSym {
    struct_name: String,
    fields: BTreeMap<String, SmtExpr>,
}

#[derive(Debug, Clone, Default)]
struct SymState {
    vars: Vec<(String, SmtSort)>,
    assumptions: Vec<SmtExpr>,
    bindings: BTreeMap<String, SymVal>,
    var_types: BTreeMap<String, TypeExpr>,
    is_type_preds: BTreeMap<String, SmtExpr>,
    tree_sizes: BTreeMap<String, SmtExpr>,
    byte_int_bounds: BTreeMap<String, (i128, Option<i128>)>,
    cast_memo: BTreeMap<String, SymVal>,
    emitted: Vec<EmittedCondSym>,
    emitted_unbounded: bool,
}

struct VcModuleCtx<'a> {
    module: &'a Module,
    consts: &'a BTreeMap<String, ClvmExpr>,
    structs: &'a BTreeMap<String, StructDecl>,
    all_fns: BTreeMap<String, FnDecl>,
    spec_fns: BTreeMap<String, FnDecl>,
    hash_uf_memo: BTreeMap<String, SmtExpr>,
    fresh_counter: usize,
}

struct FnVerifyEnv<'a> {
    fn_decl: &'a FnDecl,
    check_totality: bool,
    entry_decreases: Option<SmtExpr>,
    pending_obligations: &'a mut Vec<ProofObligation>,
}

/// Run function-level Z3 VCGen (`requires`/`ensures`/`emitted.*`/`ghost`/`prove!`) and `#[total]` / `decreases`
/// across every function in `module`. Returns `(z3_outcomes, trust_axioms)`.
pub fn verify_module_functions(
    module: &Module,
    consts: &BTreeMap<String, ClvmExpr>,
    structs: &BTreeMap<String, StructDecl>,
    solver: &Z3Solver,
) -> Result<(Vec<VerifyOutcome>, Vec<String>), String> {
    let mut all_fns = BTreeMap::new();
    let mut spec_fns = BTreeMap::new();
    let mut axioms = Vec::new();

    for it in &module.items {
        if let Item::Fn(f) = it {
            all_fns.insert(f.name.clone(), f.clone());
            if f.is_spec || (f.needs.is_empty() && f.fails.is_empty() && !f.is_puzzle) {
                spec_fns.insert(f.name.clone(), f.clone());
            }
            if module.is_total && f.is_partial {
                axioms.push(format!("totality:partial_opt_out({})", f.name));
            }
        }
    }

    let mut ctx = VcModuleCtx {
        module,
        consts,
        structs,
        all_fns: all_fns.clone(),
        spec_fns,
        hash_uf_memo: BTreeMap::new(),
        fresh_counter: 0,
    };

    let mut pending_obligations = Vec::new();

    for it in &module.items {
        let Item::Fn(f) = it else {
            continue;
        };
        let check_totality = (module.is_total || f.is_total) && !f.is_partial;
        let is_self_rec = fn_body_calls(&f.name, &f.body);

        if check_totality && is_self_rec && f.decreases.is_none() {
            return Err(format!(
                "TotalityError in fn '{}' (line {}): recursive #[total] function must declare a `decreases {{ ... }}` termination measure",
                f.name, f.span.line
            ));
        }

        // Fast skip if legacy unannotated function has zero contracts, zero totality obligations,
        // zero `prove!`, zero `ghost` struct constructions, and calls no helper with `requires`.
        if !check_totality
            && f.requires.is_empty()
            && f.ensures.is_empty()
            && f.decreases.is_none()
            && !stmts_need_vcgen(&f.body, structs, &all_fns)
        {
            continue;
        }

        let mut init_state = SymState::default();
        let any_explicit_curry = f.params.iter().any(|p| p.is_curried);
        for p in &f.params {
            let param_origin = if !f.is_puzzle || (any_explicit_curry && p.is_curried) {
                TrustOrigin::Trusted
            } else {
                TrustOrigin::UntrustedSolution
            };
            let sv = ctx.bind_fresh_param(&p.name, &p.ty, param_origin, &mut init_state)?;
            init_state.bindings.insert(p.name.clone(), sv);
            init_state.var_types.insert(p.name.clone(), p.ty.clone());
        }

        for req in &f.requires {
            let r_smt = ctx.eval_smt_bool(req, &mut init_state, 0)?;
            init_state.assumptions.push(r_smt);
        }

        let entry_decreases = if let Some(dec_e) = &f.decreases {
            Some(ctx.eval_smt_expr(dec_e, &mut init_state, 0)?)
        } else {
            None
        };

        let mut fenv = FnVerifyEnv {
            fn_decl: f,
            check_totality,
            entry_decreases,
            pending_obligations: &mut pending_obligations,
        };

        let open_paths = ctx.walk_stmts(&f.body, init_state, &mut fenv)?;

        // Verify `ensures` on any non-terminated fallthrough paths (e.g. void/`emit` puzzles)
        if !f.ensures.is_empty() {
            for mut fall_state in open_paths {
                fall_state
                    .bindings
                    .insert("result".to_string(), SymVal::Scalar(SmtExpr::IntLit(0)));
                ctx.verify_ensures_on_exit(&mut fall_state, &mut fenv)?;
            }
        }
    }

    let outcomes = solver.verify_batch(&pending_obligations);
    if !pending_obligations.is_empty() && !solver.is_native_z3_available() {
        axioms.push("solver:algebraic_fallback_no_z3".to_string());
    }
    for outcome in &outcomes {
        match outcome {
            VerifyOutcome::Counterexample { obligation, model } => {
                return Err(format!(
                    "Z3 Formal Verification FAILED for '{obligation}':\nCounterexample:\n{model}"
                ));
            }
            VerifyOutcome::Unknown { obligation, .. } => {
                axioms.push(format!("solver:rlimit_unknown({obligation})"));
            }
            VerifyOutcome::Proven { .. } => {}
        }
    }

    Ok((outcomes, axioms))
}

impl<'a> VcModuleCtx<'a> {
    fn next_fresh(&mut self, prefix: &str) -> String {
        self.fresh_counter += 1;
        format!("__{prefix}_{}", self.fresh_counter)
    }

    fn resolve_alias(&self, ty: &TypeExpr) -> TypeExpr {
        for it in &self.module.items {
            if let Item::TypeAlias(ta) = it {
                if matches!(ty, TypeExpr::Named(n) if n == &ta.name) {
                    return ta.target.clone();
                }
            }
        }
        ty.clone()
    }

    fn bind_fresh_param(
        &mut self,
        prefix: &str,
        ty: &TypeExpr,
        origin: TrustOrigin,
        state: &mut SymState,
    ) -> Result<SymVal, String> {
        let resolved = self.resolve_alias(ty);
        match &resolved {
            TypeExpr::Named(n) if n == "Int" => {
                state.vars.push((prefix.to_string(), SmtSort::Int));
                Ok(SymVal::Scalar(SmtExpr::Var(prefix.to_string())))
            }
            TypeExpr::Named(n) if n == "Bool" => {
                state.vars.push((prefix.to_string(), SmtSort::Bool));
                Ok(SymVal::Scalar(SmtExpr::Var(prefix.to_string())))
            }
            TypeExpr::Named(n)
                if matches!(
                    n.as_str(),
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
                ) =>
            {
                let vname = prefix.to_string();
                let lname = format!("__len_{prefix}");
                state.vars.push((vname.clone(), SmtSort::Int));
                state.vars.push((lname.clone(), SmtSort::Int));
                let lvar = SmtExpr::Var(lname);
                let len_inv = if origin == TrustOrigin::UntrustedSolution {
                    SmtExpr::Ge(Box::new(lvar.clone()), Box::new(SmtExpr::IntLit(0)))
                } else {
                    match n.as_str() {
                        "Bytes32" => {
                            SmtExpr::Eq(Box::new(lvar.clone()), Box::new(SmtExpr::IntLit(32)))
                        }
                        "Bytes48" | "PublicKey" => {
                            SmtExpr::Eq(Box::new(lvar.clone()), Box::new(SmtExpr::IntLit(48)))
                        }
                        "Signature" => {
                            SmtExpr::Eq(Box::new(lvar.clone()), Box::new(SmtExpr::IntLit(96)))
                        }
                        "K1PublicKey" | "R1PublicKey" => {
                            SmtExpr::Eq(Box::new(lvar.clone()), Box::new(SmtExpr::IntLit(33)))
                        }
                        "K1Signature" | "R1Signature" => {
                            SmtExpr::Eq(Box::new(lvar.clone()), Box::new(SmtExpr::IntLit(64)))
                        }
                        _ => SmtExpr::Ge(Box::new(lvar.clone()), Box::new(SmtExpr::IntLit(0))),
                    }
                };
                state.assumptions.push(len_inv);
                Ok(SymVal::Bytes {
                    val: SmtExpr::Var(vname),
                    len: lvar,
                })
            }
            TypeExpr::List(elem_ty) => {
                let vname = prefix.to_string();
                let lname = format!("__len_{prefix}");
                state.vars.push((vname.clone(), SmtSort::Int));
                state.vars.push((lname.clone(), SmtSort::Int));
                let lvar = SmtExpr::Var(lname);
                state.assumptions.push(SmtExpr::Ge(
                    Box::new(lvar.clone()),
                    Box::new(SmtExpr::IntLit(0)),
                ));
                Ok(SymVal::List {
                    val: SmtExpr::Var(vname),
                    len: lvar,
                    elem_ty: elem_ty.clone(),
                })
            }
            TypeExpr::Tuple(elems) => {
                let field_origin = match origin {
                    TrustOrigin::Trusted => TrustOrigin::Trusted,
                    TrustOrigin::RuntimeIsCheck | TrustOrigin::UntrustedSolution => {
                        TrustOrigin::UntrustedSolution
                    }
                };
                let mut out = Vec::with_capacity(elems.len());
                for (i, et) in elems.iter().enumerate() {
                    out.push(self.bind_fresh_param(
                        &format!("{prefix}__{i}"),
                        et,
                        field_origin,
                        state,
                    )?);
                }
                Ok(SymVal::Tuple(out))
            }
            TypeExpr::Named(sname)
                if self.structs.contains_key(sname)
                    || super::builtin_condition_struct(sname).is_some() =>
            {
                let sdecl = self
                    .structs
                    .get(sname)
                    .cloned()
                    .unwrap_or_else(|| super::builtin_condition_struct(sname).unwrap());
                let field_origin = match origin {
                    TrustOrigin::Trusted => TrustOrigin::Trusted,
                    TrustOrigin::RuntimeIsCheck | TrustOrigin::UntrustedSolution => {
                        TrustOrigin::UntrustedSolution
                    }
                };
                let mut fmap = BTreeMap::new();
                for sf in &sdecl.fields {
                    if sf.is_ghost {
                        continue;
                    }
                    if let Some(fixed) = &sf.fixed_value {
                        if origin != TrustOrigin::UntrustedSolution {
                            let fv = self.eval_sym_val(fixed, state, 0)?;
                            fmap.insert(sf.name.clone(), fv);
                        } else {
                            let fname = format!("{prefix}__{}", sf.name);
                            state.vars.push((fname.clone(), SmtSort::Int));
                            fmap.insert(sf.name.clone(), SymVal::Scalar(SmtExpr::Var(fname)));
                        }
                    } else if let Some(fty) = &sf.ty {
                        let fv = self.bind_fresh_param(
                            &format!("{prefix}__{}", sf.name),
                            fty,
                            field_origin,
                            state,
                        )?;
                        fmap.insert(sf.name.clone(), fv);
                    }
                }
                // Inject `ghost` struct invariants ONLY when `origin == TrustOrigin::Trusted`!
                // Uncurried L1 `solution` parameters and runtime `is` checks NEVER fabricate `ghost` invariants.
                if origin == TrustOrigin::Trusted {
                    for sf in &sdecl.fields {
                        if sf.is_ghost {
                            if let Some(inv_expr) = &sf.ghost_invariant {
                                let mut ghost_state = state.clone();
                                for (k, v) in &fmap {
                                    ghost_state.bindings.insert(k.clone(), v.clone());
                                }
                                let inv_smt = self.eval_smt_bool(inv_expr, &mut ghost_state, 0)?;
                                state.vars = ghost_state.vars;
                                state.is_type_preds = ghost_state.is_type_preds;
                                state.assumptions.push(inv_smt);
                            }
                        }
                    }
                }
                Ok(SymVal::Struct {
                    name: sname.clone(),
                    fields: fmap,
                })
            }
            TypeExpr::Named(sname) if sname == "SingletonLineage" => {
                let field_origin = match origin {
                    TrustOrigin::Trusted => TrustOrigin::Trusted,
                    TrustOrigin::RuntimeIsCheck | TrustOrigin::UntrustedSolution => {
                        TrustOrigin::UntrustedSolution
                    }
                };
                let mut fmap = BTreeMap::new();
                fmap.insert(
                    "launcher_id".into(),
                    self.bind_fresh_param(
                        &format!("{prefix}__launcher_id"),
                        &TypeExpr::Named("Bytes32".into()),
                        field_origin,
                        state,
                    )?,
                );
                fmap.insert(
                    "inner_puzzle_hash".into(),
                    self.bind_fresh_param(
                        &format!("{prefix}__inner_puzzle_hash"),
                        &TypeExpr::Named("Bytes32".into()),
                        field_origin,
                        state,
                    )?,
                );
                fmap.insert(
                    "amount".into(),
                    self.bind_fresh_param(
                        &format!("{prefix}__amount"),
                        &TypeExpr::Named("Int".into()),
                        field_origin,
                        state,
                    )?,
                );
                Ok(SymVal::Struct {
                    name: sname.clone(),
                    fields: fmap,
                })
            }
            TypeExpr::Named(sname) if sname == "MojoBalance" => {
                let mut fmap = BTreeMap::new();
                fmap.insert(
                    "amount".into(),
                    self.bind_fresh_param(
                        &format!("{prefix}__amount"),
                        &TypeExpr::Named("Int".into()),
                        origin,
                        state,
                    )?,
                );
                Ok(SymVal::Struct {
                    name: sname.clone(),
                    fields: fmap,
                })
            }
            _ => {
                state.vars.push((prefix.to_string(), SmtSort::Int));
                Ok(SymVal::Scalar(SmtExpr::Var(prefix.to_string())))
            }
        }
    }

    fn discharge(
        &self,
        ob_name: String,
        state: &SymState,
        goal: SmtExpr,
        fenv: &mut FnVerifyEnv<'_>,
    ) -> Result<(), String> {
        let bool_goal = ensure_bool_smt(goal, &state.vars);
        let bool_assumptions: Vec<SmtExpr> = state
            .assumptions
            .iter()
            .cloned()
            .map(|a| ensure_bool_smt(a, &state.vars))
            .collect();
        let ob = ProofObligation {
            name: ob_name,
            vars: state.vars.clone(),
            assumptions: bool_assumptions,
            goal: bool_goal,
        };
        fenv.pending_obligations.push(ob);
        Ok(())
    }

    fn verify_ensures_on_exit(
        &mut self,
        state: &mut SymState,
        fenv: &mut FnVerifyEnv<'_>,
    ) -> Result<(), String> {
        for (idx, ens) in fenv.fn_decl.ensures.iter().enumerate() {
            let goal = self.eval_smt_bool(ens, state, 0)?;
            let ob_name = if fenv.fn_decl.ensures.len() == 1 {
                format!("{}::ensures", fenv.fn_decl.name)
            } else {
                format!("{}::ensures_{}", fenv.fn_decl.name, idx + 1)
            };
            self.discharge(ob_name, state, goal, fenv)?;
        }
        Ok(())
    }

    fn apply_cond_narrowing(&mut self, cond: &Expr, positive: bool, state: &mut SymState) {
        match cond {
            Expr::Unary {
                op: UnaryOp::Not,
                expr: inner,
            } => {
                self.apply_cond_narrowing(inner, !positive, state);
            }
            Expr::Binary {
                op: BinOp::LogAnd | BinOp::BitAnd,
                left,
                right,
            } if positive => {
                self.apply_cond_narrowing(left, true, state);
                self.apply_cond_narrowing(right, true, state);
            }
            Expr::Binary {
                op: BinOp::LogOr | BinOp::BitOr,
                left,
                right,
            } if !positive => {
                self.apply_cond_narrowing(left, false, state);
                self.apply_cond_narrowing(right, false, state);
            }
            Expr::IsType { expr: inner, ty } => {
                let resolved_ty = self.resolve_alias(ty);
                if let Expr::Field {
                    base,
                    field: fname,
                } = inner.as_ref()
                {
                    if let Expr::Ident(bname) = base.as_ref() {
                        if let Some(SymVal::Struct { name: sname, fields }) =
                            state.bindings.get(bname).cloned()
                        {
                            let field_ty_opt = self
                                .structs
                                .get(&sname)
                                .and_then(|sd| {
                                    sd.fields
                                        .iter()
                                        .find(|f| !f.is_ghost && f.name == *fname)
                                        .and_then(|f| f.ty.clone())
                                });
                            let target_field_ty = if positive && !matches!(resolved_ty, TypeExpr::Nil) {
                                Some(resolved_ty)
                            } else if !positive && matches!(resolved_ty, TypeExpr::Nil) {
                                field_ty_opt.and_then(|ft| match self.resolve_alias(&ft) {
                                    TypeExpr::Union(vs) => {
                                        let nn: Vec<TypeExpr> = vs
                                            .into_iter()
                                            .filter(|vt| !matches!(self.resolve_alias(vt), TypeExpr::Nil))
                                            .collect();
                                        (nn.len() == 1).then(|| nn.into_iter().next().unwrap())
                                    }
                                    _ => None,
                                })
                            } else {
                                None
                            };
                            if let Some(tft) = target_field_ty {
                                let is_struct_or_tuple = matches!(tft, TypeExpr::Tuple(_))
                                    || matches!(
                                        &tft,
                                        TypeExpr::Named(sn)
                                            if self.structs.contains_key(sn)
                                                || super::builtin_condition_struct(sn).is_some()
                                    );
                                if is_struct_or_tuple {
                                    let narrow_origin = if positive {
                                        TrustOrigin::RuntimeIsCheck
                                    } else {
                                        TrustOrigin::UntrustedSolution
                                    };
                                    let fresh = self.next_fresh(&format!("narrow_{bname}_{fname}"));
                                    if let Ok(nf_sv) =
                                        self.bind_fresh_param(&fresh, &tft, narrow_origin, state)
                                    {
                                        let mut new_fields = fields;
                                        new_fields.insert(fname.clone(), nf_sv);
                                        state.bindings.insert(
                                            bname.clone(),
                                            SymVal::Struct {
                                                name: sname,
                                                fields: new_fields,
                                            },
                                        );
                                    }
                                }
                            }
                        }
                    }
                    return;
                }
                let Expr::Ident(vname) = inner.as_ref() else {
                    return;
                };
                let already_narrowed = match (state.bindings.get(vname), &resolved_ty) {
                    (Some(SymVal::Struct { name: cur_n, .. }), TypeExpr::Named(tn)) => cur_n == tn,
                    _ => false,
                };
                if positive {
                    if !already_narrowed
                        && !matches!(resolved_ty, TypeExpr::Nil)
                        && !matches!(state.bindings.get(vname), Some(SymVal::List { .. }))
                    {
                        let memo_key = format!("narrow__{vname}__{}", resolved_ty.display_name());
                        if let Some(cached) = state.cast_memo.get(&memo_key).cloned() {
                            state.bindings.insert(vname.clone(), cached);
                            state.var_types.insert(vname.clone(), resolved_ty);
                            return;
                        }
                        let existing_val = state
                            .bindings
                            .get(vname)
                            .and_then(|sv| sv.as_smt().ok());
                        let fresh = self.next_fresh(&format!("narrow_{vname}"));
                        if let Ok(mut narrowed_sv) = self.bind_fresh_param(
                            &fresh,
                            &resolved_ty,
                            TrustOrigin::RuntimeIsCheck,
                            state,
                        ) {
                            if let (
                                Some(ev),
                                SymVal::Bytes {
                                    val: ref mut nv, ..
                                },
                            ) = (existing_val, &mut narrowed_sv)
                            {
                                *nv = ev;
                            }
                            state.cast_memo.insert(memo_key, narrowed_sv.clone());
                            state.bindings.insert(vname.clone(), narrowed_sv);
                            state.var_types.insert(vname.clone(), resolved_ty);
                        }
                    }
                } else if matches!(resolved_ty, TypeExpr::Nil) {
                    if let Some(TypeExpr::Union(variants)) = state.var_types.get(vname).cloned() {
                        let non_nil: Vec<TypeExpr> = variants
                            .into_iter()
                            .filter(|vt| !matches!(self.resolve_alias(vt), TypeExpr::Nil))
                            .collect();
                        if non_nil.len() == 1 {
                            let target_ty = non_nil.into_iter().next().unwrap();
                            if !matches!(state.bindings.get(vname), Some(SymVal::List { .. })) {
                                let fresh = self.next_fresh(&format!("nonnil_{vname}"));
                                if let Ok(narrowed_sv) = self.bind_fresh_param(
                                    &fresh,
                                    &target_ty,
                                    TrustOrigin::UntrustedSolution,
                                    state,
                                ) {
                                    // In CLVM, `()` is the unique 0-byte atom, so `!(x is nil)` guarantees `len >= 1`!
                                    if let SymVal::Bytes { ref len, .. } = narrowed_sv {
                                        state.assumptions.push(SmtExpr::Gt(
                                            Box::new(len.clone()),
                                            Box::new(SmtExpr::IntLit(0)),
                                        ));
                                    }
                                    state.bindings.insert(vname.clone(), narrowed_sv);
                                    state.var_types.insert(vname.clone(), target_ty);
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn walk_stmts(
        &mut self,
        stmts: &[Stmt],
        init_state: SymState,
        fenv: &mut FnVerifyEnv<'_>,
    ) -> Result<Vec<SymState>, String> {
        let mut active_states = vec![init_state];

        for (s_idx, stmt) in stmts.iter().enumerate() {
            let is_last = s_idx + 1 == stmts.len();
            let mut next_states = Vec::new();

            for mut st in active_states {
                match stmt {
                    Stmt::Let {
                        name,
                        ty,
                        value,
                        span,
                    } => {
                        let mut sv = self.check_and_eval_expr(value, span.line, &mut st, fenv)?;
                        if let Some(decl_ty) = ty {
                            let resolved = self.resolve_alias(decl_ty);
                            let needs_typed_rebind = matches!(sv, SymVal::Scalar(_))
                                && !matches!(
                                    resolved,
                                    TypeExpr::Named(ref n)
                                        if matches!(n.as_str(), "Int" | "Bool" | "Any" | "Condition")
                                )
                                && !matches!(resolved, TypeExpr::Union(_) | TypeExpr::Nil);
                            if needs_typed_rebind {
                                let rebind_origin = if !fenv.fn_decl.is_puzzle {
                                    TrustOrigin::Trusted
                                } else {
                                    TrustOrigin::UntrustedSolution
                                };
                                let fresh = self.next_fresh(&format!("let_{name}"));
                                if let Ok(rebound) = self.bind_fresh_param(
                                    &fresh,
                                    &resolved,
                                    rebind_origin,
                                    &mut st,
                                ) {
                                    sv = rebound;
                                }
                            }
                            if name != "_" {
                                st.var_types.insert(name.clone(), decl_ty.clone());
                            }
                        } else if name != "_" {
                            if let Expr::Field {
                                base,
                                field: fname,
                            } = value
                            {
                                let struct_name_opt = if let Expr::Ident(bname) = base.as_ref() {
                                    match st.bindings.get(bname) {
                                        Some(SymVal::Struct { name: sn, .. }) => Some(sn.clone()),
                                        _ => st.var_types.get(bname).and_then(|vt| {
                                            match self.resolve_alias(vt) {
                                                TypeExpr::Named(sn) => Some(sn),
                                                _ => None,
                                            }
                                        }),
                                    }
                                } else {
                                    None
                                };
                                if let Some(sn) = struct_name_opt {
                                    if let Some(fty) = self
                                        .structs
                                        .get(&sn)
                                        .and_then(|sd| {
                                            sd.fields
                                                .iter()
                                                .find(|f| !f.is_ghost && f.name == *fname)
                                                .and_then(|f| f.ty.clone())
                                        })
                                    {
                                        st.var_types.insert(name.clone(), fty);
                                    }
                                }
                            }
                        }
                        if name != "_" {
                            st.bindings.insert(name.clone(), sv);
                        }
                        next_states.push(st);
                    }

                    Stmt::LetStructDestructure {
                        struct_name,
                        bindings,
                        value,
                        span,
                        ..
                    } => {
                        let mut sv = self.check_and_eval_expr(value, span.line, &mut st, fenv)?;
                        if matches!(sv, SymVal::Scalar(_)) {
                            let rebind_origin = if !fenv.fn_decl.is_puzzle {
                                TrustOrigin::Trusted
                            } else {
                                TrustOrigin::UntrustedSolution
                            };
                            let fresh = self.next_fresh(&format!("destruct_{struct_name}"));
                            if let Ok(rebound) = self.bind_fresh_param(
                                &fresh,
                                &TypeExpr::Named(struct_name.clone()),
                                rebind_origin,
                                &mut st,
                            ) {
                                sv = rebound;
                            }
                        }
                        if let SymVal::Struct { fields, .. } = sv {
                            for (field_name, alias) in bindings {
                                if alias != "_" {
                                    if let Some(fval) = fields.get(field_name) {
                                        st.bindings.insert(alias.clone(), fval.clone());
                                    }
                                }
                            }
                        }
                        next_states.push(st);
                    }

                    Stmt::Prove { expr, span } => {
                        let lemma = self.check_and_eval_bool(expr, span.line, &mut st, fenv)?;
                        let ob_name = format!("{}::line_{}::prove_cut", fenv.fn_decl.name, span.line);
                        self.discharge(ob_name, &st, lemma.clone(), fenv)?;
                        st.assumptions.push(lemma);
                        next_states.push(st);
                    }

                    Stmt::Assert { cond, span, .. } => {
                        if let Ok(c_smt) = self.check_and_eval_bool(cond, span.line, &mut st, fenv)
                        {
                            st.assumptions.push(c_smt);
                        } else {
                            self.check_expr_obligations_only(cond, span.line, &mut st, fenv)?;
                        }
                        self.apply_cond_narrowing(cond, true, &mut st);
                        next_states.push(st);
                    }

                    Stmt::Fail { .. } => {
                        // Trapping `(x)` aborts transaction execution — path terminates cleanly.
                    }

                    Stmt::Emit { condition, span } => {
                        self.check_expr_obligations_only(condition, span.line, &mut st, fenv)?;
                        if let Expr::StructInit { name, fields } = condition {
                            let mut em_fields = BTreeMap::new();
                            for (fk, fv) in fields {
                                if let Ok(s) = self.eval_smt_expr(fv, &mut st, 0) {
                                    em_fields.insert(fk.clone(), s);
                                }
                            }
                            st.emitted.push(EmittedCondSym {
                                struct_name: name.clone(),
                                fields: em_fields,
                            });
                        }
                        next_states.push(st);
                    }

                    Stmt::Consume {
                        token,
                        action,
                        args,
                        span,
                    } => {
                        for a in args {
                            self.check_expr_obligations_only(a, span.line, &mut st, fenv)?;
                        }
                        match action.as_str() {
                            "advance" => {
                                let mut em = BTreeMap::new();
                                if let Some(ph_e) = args.first() {
                                    if let Ok(ph_s) = self.eval_smt_expr(ph_e, &mut st, 0) {
                                        em.insert("puzzle_hash".into(), ph_s);
                                    }
                                }
                                em.insert("amount".into(), SmtExpr::IntLit(1));
                                st.emitted.push(EmittedCondSym {
                                    struct_name: "CreateCoin".into(),
                                    fields: em,
                                });
                            }
                            "melt" | "run_tail" => {
                                let mut em = BTreeMap::new();
                                em.insert("amount".into(), SmtExpr::IntLit(-113));
                                st.emitted.push(EmittedCondSym {
                                    struct_name: "CreateCoin".into(),
                                    fields: em,
                                });
                            }
                            "pay_all" | "pay_change" => {
                                let mut em = BTreeMap::new();
                                if let Some(ph_e) = args.first() {
                                    if let Ok(ph_s) = self.eval_smt_expr(ph_e, &mut st, 0) {
                                        em.insert("puzzle_hash".into(), ph_s);
                                    }
                                }
                                let amt_opt = if let Some(ae) = args.get(1) {
                                    self.eval_smt_expr(ae, &mut st, 0).ok()
                                } else if let Some(SymVal::Struct { fields, .. }) =
                                    st.bindings.get(token)
                                {
                                    fields.get("amount").and_then(|v| v.as_smt().ok())
                                } else {
                                    None
                                };
                                if let Some(amt_s) = amt_opt {
                                    em.insert("amount".into(), amt_s);
                                }
                                st.emitted.push(EmittedCondSym {
                                    struct_name: "CreateCoin".into(),
                                    fields: em,
                                });
                            }
                            _ => {}
                        }
                        next_states.push(st);
                    }

                    Stmt::Return { value, span } => {
                        let ret_sv = if let Some(v) = value {
                            self.check_and_eval_expr(v, span.line, &mut st, fenv)?
                        } else {
                            SymVal::Scalar(SmtExpr::IntLit(0))
                        };
                        if let Some(v) = value {
                            self.record_returned_list_conditions(v, &mut st);
                        }
                        if !fenv.fn_decl.ensures.is_empty() {
                            st.bindings.insert("result".to_string(), ret_sv);
                            self.verify_ensures_on_exit(&mut st, fenv)?;
                        }
                    }

                    Stmt::If {
                        cond,
                        then_branch,
                        else_branch,
                        span,
                    } => {
                        let cond_smt_opt =
                            self.check_and_eval_bool(cond, span.line, &mut st, fenv).ok();
                        if cond_smt_opt.is_none() {
                            self.check_expr_obligations_only(cond, span.line, &mut st, fenv)?;
                        }
                        let mut then_st = st.clone();
                        let mut else_st = st;
                        if let Some(c_smt) = cond_smt_opt {
                            then_st.assumptions.push(c_smt.clone());
                            else_st.assumptions.push(SmtExpr::Not(Box::new(c_smt)));
                        }
                        self.apply_cond_narrowing(cond, true, &mut then_st);
                        self.apply_cond_narrowing(cond, false, &mut else_st);
                        let then_open = self.walk_stmts(then_branch, then_st, fenv)?;
                        next_states.extend(then_open);
                        if let Some(eb) = else_branch {
                            let else_open = self.walk_stmts(eb, else_st, fenv)?;
                            next_states.extend(else_open);
                        } else {
                            next_states.push(else_st);
                        }
                    }

                    Stmt::Expr(e) => {
                        let line = fenv.fn_decl.span.line;
                        let sv = self.check_and_eval_expr(e, line, &mut st, fenv)?;
                        if is_last && fenv.fn_decl.ret_ty.is_some() && !fenv.fn_decl.ensures.is_empty() {
                            self.record_returned_list_conditions(e, &mut st);
                            st.bindings.insert("result".to_string(), sv);
                            self.verify_ensures_on_exit(&mut st, fenv)?;
                        } else {
                            next_states.push(st);
                        }
                    }
                }
            }

            active_states = next_states;
        }

        Ok(active_states)
    }

    /// When a `#[puzzle]` or helper returns an explicit `[CreateCoin { ... }, ...]` list literal
    /// instead of `emit`, also record those statically visible conditions in `state.emitted` so
    /// `emitted.created_mojos` / `emitted.count` / `emitted.has` work identically on both styles!
    fn record_returned_list_conditions(&mut self, expr: &Expr, state: &mut SymState) {
        if let Expr::ListLit(items) = expr {
            for item in items {
                if let ListItem::Elem(Expr::StructInit { name, fields }) = item {
                    if blue_types::condition_capability(name).is_some() {
                        let mut em = BTreeMap::new();
                        for (fk, fv) in fields {
                            if let Ok(s) = self.eval_smt_expr(fv, state, 0) {
                                em.insert(fk.clone(), s);
                            }
                        }
                        state.emitted.push(EmittedCondSym {
                            struct_name: name.clone(),
                            fields: em,
                        });
                    }
                }
            }
        }
    }

    fn check_expr_obligations_only(
        &mut self,
        expr: &Expr,
        line: usize,
        state: &mut SymState,
        fenv: &mut FnVerifyEnv<'_>,
    ) -> Result<(), String> {
        let _ = self.check_and_eval_expr(expr, line, state, fenv)?;
        Ok(())
    }

    fn check_and_eval_bool(
        &mut self,
        expr: &Expr,
        line: usize,
        state: &mut SymState,
        fenv: &mut FnVerifyEnv<'_>,
    ) -> Result<SmtExpr, String> {
        let s = self.check_and_eval_smt(expr, line, state, fenv)?;
        Ok(ensure_bool_smt(s, &state.vars))
    }

    fn check_and_eval_smt(
        &mut self,
        expr: &Expr,
        line: usize,
        state: &mut SymState,
        fenv: &mut FnVerifyEnv<'_>,
    ) -> Result<SmtExpr, String> {
        let sv = self.check_and_eval_expr(expr, line, state, fenv)?;
        sv.as_smt()
    }

    fn check_and_eval_expr(
        &mut self,
        expr: &Expr,
        line: usize,
        state: &mut SymState,
        fenv: &mut FnVerifyEnv<'_>,
    ) -> Result<SymVal, String> {
        match expr {
            Expr::Binary { op, left, right } => {
                let lv = self.check_and_eval_expr(left, line, state, fenv)?;
                // Short-circuit path assumption for `&&` / `||`; eager operators evaluate directly in `state`!
                let rv = if matches!(op, BinOp::LogAnd | BinOp::LogOr) {
                    let mut rhs_state = state.clone();
                    let pre_assump_len = rhs_state.assumptions.len();
                    if *op == BinOp::LogAnd {
                        if let Ok(lc) = lv.as_smt() {
                            rhs_state
                                .assumptions
                                .push(ensure_bool_smt(lc, &rhs_state.vars));
                        }
                        self.apply_cond_narrowing(left, true, &mut rhs_state);
                    } else {
                        if let Ok(lc) = lv.as_smt() {
                            let lb = ensure_bool_smt(lc, &rhs_state.vars);
                            rhs_state.assumptions.push(SmtExpr::Not(Box::new(lb)));
                        }
                        self.apply_cond_narrowing(left, false, &mut rhs_state);
                    }
                    let short_circuit_len = rhs_state.assumptions.len();
                    let rv_inner = self.check_and_eval_expr(right, line, &mut rhs_state, fenv)?;
                    state.vars = rhs_state.vars;
                    state.is_type_preds = rhs_state.is_type_preds;
                    state.tree_sizes = rhs_state.tree_sizes;
                    state.byte_int_bounds = rhs_state.byte_int_bounds;
                    state.cast_memo = rhs_state.cast_memo;
                    // Retain domain invariants for fresh variables allocated in `right` (skipping the branch guard itself)
                    let _ = pre_assump_len;
                    for inv in rhs_state.assumptions.into_iter().skip(short_circuit_len) {
                        state.assumptions.push(inv);
                    }
                    rv_inner
                } else {
                    let rv_inner = self.check_and_eval_expr(right, line, state, fenv)?;
                    if fenv.check_totality && matches!(op, BinOp::Div | BinOp::Mod) {
                        let denom = rv_inner.as_smt()?;
                        let ob_name = format!(
                            "{}::line_{line}::{}_divisor_nonzero",
                            fenv.fn_decl.name,
                            if *op == BinOp::Div { "div" } else { "mod" }
                        );
                        let goal = SmtExpr::Ne(Box::new(denom), Box::new(SmtExpr::IntLit(0)));
                        self.discharge(ob_name, state, goal, fenv)?;
                    }
                    if fenv.check_totality && matches!(op, BinOp::Shl | BinOp::Shr | BinOp::UShr) {
                        let shift_amt = rv_inner.as_smt()?;
                        let ob_name = format!(
                            "{}::line_{line}::shift_in_clvm_bounds",
                            fenv.fn_decl.name
                        );
                        let goal = SmtExpr::And(vec![
                            SmtExpr::Ge(
                                Box::new(shift_amt.clone()),
                                Box::new(SmtExpr::IntLit(-65_535)),
                            ),
                            SmtExpr::Le(Box::new(shift_amt), Box::new(SmtExpr::IntLit(65_535))),
                        ]);
                        self.discharge(ob_name, state, goal, fenv)?;
                    }
                    rv_inner
                };

                // Byte concatenation length tracking
                if *op == BinOp::Add {
                    if let (Some(ll), Some(rl)) = (lv.byte_or_list_len(), rv.byte_or_list_len()) {
                        let fresh = self.next_fresh("concat");
                        state.vars.push((fresh.clone(), SmtSort::Int));
                        if matches!(left.as_ref(), Expr::Bytes(b) if b.as_slice() == [0u8]) {
                            let hi = if rl == SmtExpr::IntLit(1) {
                                Some(255)
                            } else {
                                None
                            };
                            state.byte_int_bounds.insert(fresh.clone(), (0, hi));
                        }
                        return Ok(SymVal::Bytes {
                            val: SmtExpr::Var(fresh),
                            len: SmtExpr::Add(Box::new(ll), Box::new(rl)),
                        });
                    }
                }

                match (lv.as_smt(), rv.as_smt()) {
                    (Ok(l), Ok(r)) => Ok(SymVal::Scalar(
                        eval_binary_smt_typed(*op, l.clone(), r.clone(), &state.vars)
                            .unwrap_or_else(|_| {
                                let fresh = self.next_fresh("binop");
                                state.vars.push((fresh.clone(), SmtSort::Int));
                                let fvar = SmtExpr::Var(fresh);
                                // Two's-complement bitwise `&` with any non-negative mask `K >= 0`
                                // clears infinite leading sign bits (`0 & sign == 0`), bounding result to `[0, K]`!
                                if *op == BinOp::BitAnd {
                                    let nonneg_mask = match (&l, &r) {
                                        (_, SmtExpr::IntLit(k)) if *k >= 0 => Some(*k),
                                        (SmtExpr::IntLit(k), _) if *k >= 0 => Some(*k),
                                        _ => None,
                                    };
                                    if let Some(k) = nonneg_mask {
                                        state.assumptions.push(SmtExpr::Ge(
                                            Box::new(fvar.clone()),
                                            Box::new(SmtExpr::IntLit(0)),
                                        ));
                                        state.assumptions.push(SmtExpr::Le(
                                            Box::new(fvar.clone()),
                                            Box::new(SmtExpr::IntLit(k)),
                                        ));
                                    }
                                }
                                fvar
                            }),
                    )),
                    _ => {
                        if matches!(op, BinOp::Eq | BinOp::Ne) {
                            let fresh_b = self.next_fresh("cmp_b");
                            state.vars.push((fresh_b.clone(), SmtSort::Bool));
                            Ok(SymVal::Scalar(SmtExpr::Var(fresh_b)))
                        } else {
                            let fresh = self.next_fresh("val");
                            state.vars.push((fresh.clone(), SmtSort::Int));
                            Ok(SymVal::Scalar(SmtExpr::Var(fresh)))
                        }
                    }
                }
            }

            Expr::Unary { op, expr: inner } => {
                let iv = self.check_and_eval_expr(inner, line, state, fenv)?;
                if let Ok(s) = iv.as_smt() {
                    let out = match op {
                        UnaryOp::Neg => SmtExpr::Sub(Box::new(SmtExpr::IntLit(0)), Box::new(s)),
                        UnaryOp::Not => {
                            SmtExpr::Not(Box::new(ensure_bool_smt(s, &state.vars)))
                        }
                    };
                    Ok(SymVal::Scalar(out))
                } else if *op == UnaryOp::Not {
                    let fb = self.next_fresh("not_b");
                    state.vars.push((fb.clone(), SmtSort::Bool));
                    Ok(SymVal::Scalar(SmtExpr::Var(fb)))
                } else {
                    Ok(iv)
                }
            }

            Expr::Field { base, field } => {
                if matches!(base.as_ref(), Expr::Ident(id) if id == "emitted") {
                    return self.eval_sym_val(expr, state, 0);
                }
                let bv = self.check_and_eval_expr(base, line, state, fenv)?;
                self.project_sym_field(bv, field, state)
            }

            Expr::IsType { expr: inner, ty } => {
                let iv = self.check_and_eval_expr(inner, line, state, fenv)?;
                let b = self.eval_is_type_sym(&iv, ty, state);
                Ok(SymVal::Scalar(b))
            }

            Expr::Invoke { callee, args } => {
                if let Expr::Field { base, field } = callee.as_ref() {
                    if matches!(base.as_ref(), Expr::Ident(id) if id == "emitted") {
                        return self.eval_emitted_method(field, args, state, 0);
                    }
                }
                let _ = self.check_and_eval_expr(callee, line, state, fenv)?;
                for item in args {
                    let (ListItem::Elem(e) | ListItem::Spread(e)) = item;
                    let _ = self.check_and_eval_expr(e, line, state, fenv)?;
                }
                if let Expr::Ident(cname) = callee.as_ref() {
                    if let Some(TypeExpr::Fn { ret, .. }) =
                        state.var_types.get(cname).map(|t| self.resolve_alias(t))
                    {
                        let fresh = self.next_fresh(&format!("invoke_{cname}"));
                        return self.bind_fresh_param(
                            &fresh,
                            &ret,
                            TrustOrigin::UntrustedSolution,
                            state,
                        );
                    }
                }
                let fresh = self.next_fresh("invoke_res");
                state.vars.push((fresh.clone(), SmtSort::Int));
                Ok(SymVal::Scalar(SmtExpr::Var(fresh)))
            }

            Expr::Lambda { .. } => {
                let fresh = self.next_fresh("lambda");
                state.vars.push((fresh.clone(), SmtSort::Int));
                Ok(SymVal::Scalar(SmtExpr::Var(fresh)))
            }

            Expr::Index { base, index } => {
                let bv = self.check_and_eval_expr(base, line, state, fenv)?;
                let iv = self.check_and_eval_expr(index, line, state, fenv)?;
                if fenv.check_totality {
                    let idx_smt = iv.as_smt()?;
                    let len_smt = bv.byte_or_list_len().ok_or_else(|| {
                        format!(
                            "TotalityError in fn '{}' (line {line}): cannot prove byte index bounds without static byte length",
                            fenv.fn_decl.name
                        )
                    })?;
                    let goal = SmtExpr::And(vec![
                        SmtExpr::Ge(Box::new(idx_smt.clone()), Box::new(SmtExpr::IntLit(0))),
                        SmtExpr::Lt(Box::new(idx_smt), Box::new(len_smt)),
                    ]);
                    self.discharge(
                        format!("{}::line_{line}::index_in_bounds", fenv.fn_decl.name),
                        state,
                        goal,
                        fenv,
                    )?;
                }
                let fresh = self.next_fresh("byte_idx");
                state.vars.push((fresh.clone(), SmtSort::Int));
                Ok(SymVal::Bytes {
                    val: SmtExpr::Var(fresh),
                    len: SmtExpr::IntLit(1),
                })
            }

            Expr::Slice { base, start, end } => {
                let bv = self.check_and_eval_expr(base, line, state, fenv)?;
                let st_smt = if let Some(s) = start {
                    self.check_and_eval_expr(s, line, state, fenv)?.as_smt()?
                } else {
                    SmtExpr::IntLit(0)
                };
                let len_opt = bv.byte_or_list_len();
                let en_smt = if let Some(e) = end {
                    Some(self.check_and_eval_expr(e, line, state, fenv)?.as_smt()?)
                } else {
                    len_opt.clone()
                };
                if fenv.check_totality {
                    let len_smt = len_opt.clone().ok_or_else(|| {
                        format!(
                            "TotalityError in fn '{}' (line {line}): cannot prove slice bounds without static byte length",
                            fenv.fn_decl.name
                        )
                    })?;
                    let end_b = en_smt.clone().unwrap_or_else(|| len_smt.clone());
                    let goal = SmtExpr::And(vec![
                        SmtExpr::Ge(Box::new(st_smt.clone()), Box::new(SmtExpr::IntLit(0))),
                        SmtExpr::Le(Box::new(st_smt.clone()), Box::new(end_b.clone())),
                        SmtExpr::Le(Box::new(end_b), Box::new(len_smt)),
                    ]);
                    self.discharge(
                        format!("{}::line_{line}::slice_in_bounds", fenv.fn_decl.name),
                        state,
                        goal,
                        fenv,
                    )?;
                }
                let fresh = self.next_fresh("slice");
                state.vars.push((fresh.clone(), SmtSort::Int));
                let slice_len = match en_smt {
                    Some(eb) => SmtExpr::Sub(Box::new(eb), Box::new(st_smt)),
                    None => {
                        let lf = self.next_fresh("slice_len");
                        state.vars.push((lf.clone(), SmtSort::Int));
                        SmtExpr::Var(lf)
                    }
                };
                Ok(SymVal::Bytes {
                    val: SmtExpr::Var(fresh),
                    len: slice_len,
                })
            }

            Expr::StructInit { name, fields } => {
                let mut evaled_fields = BTreeMap::new();
                for (fk, fv) in fields {
                    if fk == "__spread_base" {
                        let base_sv = self.check_and_eval_expr(fv, line, state, fenv)?;
                        if let SymVal::Struct { fields: bf, .. } = base_sv {
                            for (bk, bv) in bf {
                                evaled_fields.entry(bk).or_insert(bv);
                            }
                        }
                        continue;
                    }
                    if fk == "__wildcard_rest" {
                        continue;
                    }
                    let sv = self.check_and_eval_expr(fv, line, state, fenv)?;
                    evaled_fields.insert(fk.clone(), sv);
                }

                // Check all `ghost` struct invariant obligations at this construction site (`0` CLVM bytes)!
                if let Some(sdecl) = self.structs.get(name).cloned() {
                    for sf in &sdecl.fields {
                        if !sf.is_ghost {
                            if let Some(fixed) = &sf.fixed_value {
                                if !evaled_fields.contains_key(&sf.name) {
                                    if let Ok(fsv) = self.eval_sym_val(fixed, state, 0) {
                                        evaled_fields.insert(sf.name.clone(), fsv);
                                    }
                                }
                            }
                            continue;
                        }
                        if let Some(inv_expr) = &sf.ghost_invariant {
                            let mut ghost_st = state.clone();
                            for (k, v) in &evaled_fields {
                                ghost_st.bindings.insert(k.clone(), v.clone());
                            }
                            let inv_goal = self.eval_smt_bool(inv_expr, &mut ghost_st, 0)?;
                            state.vars = ghost_st.vars;
                            state.is_type_preds = ghost_st.is_type_preds;
                            let ob_name = format!(
                                "{}::line_{line}::{}_ghost_{}",
                                fenv.fn_decl.name, sdecl.name, sf.name
                            );
                            self.discharge(ob_name, state, inv_goal, fenv)?;
                        }
                    }
                }

                Ok(SymVal::Struct {
                    name: name.clone(),
                    fields: evaled_fields,
                })
            }

            Expr::Call { callee, args } => {
                let mut arg_vals = Vec::with_capacity(args.len());
                for a in args {
                    arg_vals.push(self.check_and_eval_expr(a, line, state, fenv)?);
                }

                // Builtin totality checks (`divmod`, `substr`, `clvm_verify`)
                if fenv.check_totality && callee == "clvm_verify" && arg_vals.len() >= 2 {
                    let cost_smt = arg_vals[0].as_smt()?;
                    let goal = SmtExpr::And(vec![
                        SmtExpr::Ge(Box::new(cost_smt.clone()), Box::new(SmtExpr::IntLit(500))),
                        SmtExpr::Le(
                            Box::new(cost_smt),
                            Box::new(SmtExpr::IntLit(18_446_744_073_709_551_615)),
                        ),
                    ]);
                    self.discharge(
                        format!(
                            "{}::line_{line}::chip0068_verify_cost_in_u64_range",
                            fenv.fn_decl.name
                        ),
                        state,
                        goal,
                        fenv,
                    )?;
                }
                if fenv.check_totality && callee == "divmod" && arg_vals.len() == 2 {
                    let denom = arg_vals[1].as_smt()?;
                    self.discharge(
                        format!("{}::line_{line}::divmod_divisor_nonzero", fenv.fn_decl.name),
                        state,
                        SmtExpr::Ne(Box::new(denom), Box::new(SmtExpr::IntLit(0))),
                        fenv,
                    )?;
                }
                if fenv.check_totality && callee == "substr" && arg_vals.len() >= 2 {
                    let len_smt = arg_vals[0].byte_or_list_len().ok_or_else(|| {
                        format!(
                            "TotalityError in fn '{}' (line {line}): cannot prove substr bounds without static byte length",
                            fenv.fn_decl.name
                        )
                    })?;
                    let st_s = arg_vals[1].as_smt()?;
                    let en_s = if arg_vals.len() >= 3 {
                        arg_vals[2].as_smt()?
                    } else {
                        len_smt.clone()
                    };
                    let goal = SmtExpr::And(vec![
                        SmtExpr::Ge(Box::new(st_s.clone()), Box::new(SmtExpr::IntLit(0))),
                        SmtExpr::Le(Box::new(st_s), Box::new(en_s.clone())),
                        SmtExpr::Le(Box::new(en_s), Box::new(len_smt)),
                    ]);
                    self.discharge(
                        format!("{}::line_{line}::substr_in_bounds", fenv.fn_decl.name),
                        state,
                        goal,
                        fenv,
                    )?;
                }

                // Recursive self-call: verify `decreases` measure (`entry >= 0` & `next < entry`)!
                if callee == &fenv.fn_decl.name {
                    if let (Some(dec_expr), Some(entry_m)) =
                        (&fenv.fn_decl.decreases, fenv.entry_decreases.clone())
                    {
                        let mut call_st = state.clone();
                        for (p, av) in fenv.fn_decl.params.iter().zip(arg_vals.iter()) {
                            call_st.bindings.insert(p.name.clone(), av.clone());
                        }
                        let next_m = self.eval_smt_expr(dec_expr, &mut call_st, 0)?;
                        state.vars = call_st.vars;

                        self.discharge(
                            format!(
                                "{}::line_{line}::decreases_non_negative",
                                fenv.fn_decl.name
                            ),
                            state,
                            SmtExpr::Ge(Box::new(entry_m.clone()), Box::new(SmtExpr::IntLit(0))),
                            fenv,
                        )?;
                        self.discharge(
                            format!("{}::line_{line}::decreases_strict", fenv.fn_decl.name),
                            state,
                            SmtExpr::Lt(Box::new(next_m), Box::new(entry_m)),
                            fenv,
                        )?;
                    }
                }

                // Caller-proven `requires`, struct `ghost` invariants, and modular `ensures` assumption for module helpers!
                if let Some(target) = self.all_fns.get(callee).cloned() {
                    for (p, av) in target.params.iter().zip(arg_vals.iter()) {
                        self.discharge_arg_ghost_and_len_obligations(
                            &p.name,
                            &p.ty,
                            av,
                            &target,
                            line,
                            state,
                            fenv,
                        )?;
                    }
                    for (r_idx, req) in target.requires.iter().enumerate() {
                        let mut call_st = state.clone();
                        for (p, av) in target.params.iter().zip(arg_vals.iter()) {
                            call_st.bindings.insert(p.name.clone(), av.clone());
                        }
                        let req_goal = self.eval_smt_bool(req, &mut call_st, 0)?;
                        state.vars = call_st.vars;
                        state.is_type_preds = call_st.is_type_preds;
                        state.cast_memo = call_st.cast_memo;
                        let ob_name = if target.requires.len() == 1 {
                            format!(
                                "{}::line_{line}::call_{}_requires",
                                fenv.fn_decl.name, target.name
                            )
                        } else {
                            format!(
                                "{}::line_{line}::call_{}_requires_{}",
                                fenv.fn_decl.name,
                                target.name,
                                r_idx + 1
                            )
                        };
                        self.discharge(ob_name, state, req_goal, fenv)?;
                    }

                    // If pure `spec fn` or simple expression helper without `ensures`, try exact unfolding first!
                    if target.ensures.is_empty() && !fn_body_calls(&target.name, &target.body) {
                        if let Some(ret_sv) = self.try_unfold_pure_call(&target, &arg_vals, state, 0)
                        {
                            return Ok(ret_sv);
                        }
                    }

                    // Otherwise allocate fresh return `SymVal` (which automatically injects return `ghost` invariants
                    // because `target`'s body was verified to construct valid return structs!) and assume `target.ensures`!
                    let ret_ty = target
                        .ret_ty
                        .clone()
                        .unwrap_or_else(|| TypeExpr::Named("Int".into()));
                    let ret_prefix = self.next_fresh(&format!("ret_{}", target.name));
                    let ret_sv =
                        self.bind_fresh_param(&ret_prefix, &ret_ty, TrustOrigin::Trusted, state)?;
                    for ens in &target.ensures {
                        let mut post_st = state.clone();
                        for (p, av) in target.params.iter().zip(arg_vals.iter()) {
                            post_st.bindings.insert(p.name.clone(), av.clone());
                        }
                        post_st.bindings.insert("result".to_string(), ret_sv.clone());
                        if let Ok(ens_smt) = self.eval_smt_bool(ens, &mut post_st, 0) {
                            state.vars = post_st.vars;
                            state.is_type_preds = post_st.is_type_preds;
                            state.assumptions.push(ens_smt);
                        }
                    }
                    return Ok(ret_sv);
                }

                // Builtin return values
                self.eval_builtin_call_sym(callee, &arg_vals, state)
            }

            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let cv = self.check_and_eval_expr(cond, line, state, fenv)?;
                let c_smt_opt = cv.as_smt().ok().map(|s| ensure_bool_smt(s, &state.vars));
                let mut t_st = state.clone();
                let mut e_st = state.clone();
                if let Some(cs) = &c_smt_opt {
                    t_st.assumptions.push(cs.clone());
                    e_st.assumptions.push(SmtExpr::Not(Box::new(cs.clone())));
                }
                self.apply_cond_narrowing(cond, true, &mut t_st);
                self.apply_cond_narrowing(cond, false, &mut e_st);
                let tv = self.check_and_eval_expr(then_expr, line, &mut t_st, fenv)?;
                for v in &t_st.vars {
                    if !state.vars.contains(v) {
                        state.vars.push(v.clone());
                    }
                }
                for v in &t_st.vars {
                    if !e_st.vars.contains(v) {
                        e_st.vars.push(v.clone());
                    }
                }
                for (k, p) in &t_st.is_type_preds {
                    state.is_type_preds.entry(k.clone()).or_insert_with(|| p.clone());
                    e_st.is_type_preds.entry(k.clone()).or_insert_with(|| p.clone());
                }
                for (k, p) in &t_st.tree_sizes {
                    state.tree_sizes.entry(k.clone()).or_insert_with(|| p.clone());
                    e_st.tree_sizes.entry(k.clone()).or_insert_with(|| p.clone());
                }
                let ev = self.check_and_eval_expr(else_expr, line, &mut e_st, fenv)?;
                for v in &e_st.vars {
                    if !state.vars.contains(v) {
                        state.vars.push(v.clone());
                    }
                }
                for (k, p) in &e_st.is_type_preds {
                    state.is_type_preds.entry(k.clone()).or_insert_with(|| p.clone());
                }
                for (k, p) in &e_st.tree_sizes {
                    state.tree_sizes.entry(k.clone()).or_insert_with(|| p.clone());
                }
                let cs = match c_smt_opt {
                    Some(c) => c,
                    None => {
                        let cb = self.next_fresh("if_cond_b");
                        state.vars.push((cb.clone(), SmtSort::Bool));
                        SmtExpr::Var(cb)
                    }
                };
                if t_st.emitted_unbounded
                    || e_st.emitted_unbounded
                    || (t_st.emitted.len() != e_st.emitted.len()
                        && (t_st.emitted.len() > state.emitted.len()
                            || e_st.emitted.len() > state.emitted.len()))
                {
                    state.emitted_unbounded = true;
                }
                Ok(self.merge_sym_val_ite(&cs, tv, ev, state))
            }

            Expr::Block { stmts, expr: tail } => {
                let sub = state.clone();
                let open = self.walk_stmts(stmts, sub, fenv)?;
                if open.is_empty() {
                    let unreachable_f = self.next_fresh("unreachable_block");
                    state.vars.push((unreachable_f.clone(), SmtSort::Int));
                    return Ok(SymVal::Scalar(SmtExpr::Var(unreachable_f)));
                }
                let mut merged_val: Option<SymVal> = None;
                let base_emitted_len = state.emitted.len();
                let mut single_emitted: Option<Vec<EmittedCondSym>> = None;
                let path_count = open.len();
                for mut open_st in open {
                    let pv = self.check_and_eval_expr(tail, line, &mut open_st, fenv)?;
                    for v in &open_st.vars {
                        if !state.vars.contains(v) {
                            state.vars.push(v.clone());
                        }
                    }
                    for (k, p) in &open_st.is_type_preds {
                        state.is_type_preds.entry(k.clone()).or_insert_with(|| p.clone());
                    }
                    for (k, p) in &open_st.tree_sizes {
                        state.tree_sizes.entry(k.clone()).or_insert_with(|| p.clone());
                    }
                    if open_st.emitted_unbounded {
                        state.emitted_unbounded = true;
                    } else if path_count == 1 {
                        single_emitted = Some(open_st.emitted);
                    } else if open_st.emitted.len() != base_emitted_len {
                        state.emitted_unbounded = true;
                    }
                    merged_val = Some(match merged_val {
                        None => pv,
                        Some(prev) => {
                            let path_b = self.next_fresh("block_path_b");
                            state.vars.push((path_b.clone(), SmtSort::Bool));
                            self.merge_sym_val_ite(&SmtExpr::Var(path_b), prev, pv, state)
                        }
                    });
                }
                if let Some(em) = single_emitted {
                    state.emitted = em;
                }
                Ok(merged_val.unwrap())
            }

            Expr::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for e in elems {
                    out.push(self.check_and_eval_expr(e, line, state, fenv)?);
                }
                Ok(SymVal::Tuple(out))
            }

            Expr::ListLit(items) => {
                let mut known_len: Option<i128> = Some(0);
                for it in items {
                    match it {
                        ListItem::Elem(e) => {
                            let _ = self.check_and_eval_expr(e, line, state, fenv)?;
                            if let Some(k) = &mut known_len {
                                *k += 1;
                            }
                        }
                        ListItem::Spread(e) => {
                            let _ = self.check_and_eval_expr(e, line, state, fenv)?;
                            known_len = None;
                        }
                    }
                }
                let v = self.next_fresh("list");
                state.vars.push((v.clone(), SmtSort::Int));
                let len = if let Some(k) = known_len {
                    SmtExpr::IntLit(k)
                } else {
                    let lf = self.next_fresh("list_len");
                    state.vars.push((lf.clone(), SmtSort::Int));
                    state.assumptions.push(SmtExpr::Ge(
                        Box::new(SmtExpr::Var(lf.clone())),
                        Box::new(SmtExpr::IntLit(0)),
                    ));
                    SmtExpr::Var(lf)
                };
                Ok(SymVal::List {
                    val: SmtExpr::Var(v),
                    len,
                    elem_ty: Box::new(TypeExpr::Named("Any".into())),
                })
            }

            Expr::ForFold {
                item_var,
                list_expr,
                acc_var,
                init_expr,
                body_stmts,
                result_expr,
            } => {
                let list_v = self.check_and_eval_expr(list_expr, line, state, fenv)?;
                let init_v = self.check_and_eval_expr(init_expr, line, state, fenv)?;
                let mut loop_st = state.clone();
                let item_f = self.next_fresh("item");
                let item_sv = if let SymVal::List { elem_ty, .. } = &list_v {
                    self.bind_fresh_param(
                        &item_f,
                        elem_ty,
                        TrustOrigin::UntrustedSolution,
                        &mut loop_st,
                    )?
                } else {
                    loop_st.vars.push((item_f.clone(), SmtSort::Int));
                    SymVal::Scalar(SmtExpr::Var(item_f))
                };
                // Havoc `acc_var` to a fresh unconstrained symbolic value of `init_v`'s shape
                // across arbitrary loop iterations rather than fixing `acc == init_v`!
                let havoc_acc = self.havoc_sym_val_like(&init_v, "fold_acc", &mut loop_st);
                loop_st.bindings.insert(item_var.clone(), item_sv);
                loop_st.bindings.insert(acc_var.clone(), havoc_acc);
                let base_emitted = loop_st.emitted.len();
                let open = self.walk_stmts(body_stmts, loop_st, fenv)?;
                for mut st_b in open {
                    let _ = self.check_and_eval_expr(result_expr, line, &mut st_b, fenv)?;
                    if st_b.emitted_unbounded || st_b.emitted.len() > base_emitted {
                        state.emitted_unbounded = true;
                    }
                    for v in &st_b.vars {
                        if !state.vars.contains(v) {
                            state.vars.push(v.clone());
                        }
                    }
                }
                Ok(self.havoc_sym_val_like(&init_v, "fold_res", state))
            }

            Expr::ForMap {
                item_var,
                list_expr,
                filter_cond,
                body_stmts,
                result_expr,
            } => {
                let list_v = self.check_and_eval_expr(list_expr, line, state, fenv)?;
                let mut loop_st = state.clone();
                let item_f = self.next_fresh("item");
                let item_sv = if let SymVal::List { elem_ty, .. } = &list_v {
                    self.bind_fresh_param(
                        &item_f,
                        elem_ty,
                        TrustOrigin::UntrustedSolution,
                        &mut loop_st,
                    )?
                } else {
                    loop_st.vars.push((item_f.clone(), SmtSort::Int));
                    SymVal::Scalar(SmtExpr::Var(item_f))
                };
                loop_st.bindings.insert(item_var.clone(), item_sv);
                if let Some(fc) = filter_cond {
                    if let Ok(fc_s) = self.check_and_eval_bool(fc, line, &mut loop_st, fenv) {
                        loop_st.assumptions.push(fc_s);
                    }
                    self.apply_cond_narrowing(fc, true, &mut loop_st);
                }
                let base_emitted = loop_st.emitted.len();
                let open = self.walk_stmts(body_stmts, loop_st, fenv)?;
                for mut st_b in open {
                    let _ = self.check_and_eval_expr(result_expr, line, &mut st_b, fenv)?;
                    if st_b.emitted_unbounded || st_b.emitted.len() > base_emitted {
                        state.emitted_unbounded = true;
                    }
                    for v in &st_b.vars {
                        if !state.vars.contains(v) {
                            state.vars.push(v.clone());
                        }
                    }
                }
                let v = self.next_fresh("map_list");
                let lf = self.next_fresh("map_len");
                state.vars.push((v.clone(), SmtSort::Int));
                state.vars.push((lf.clone(), SmtSort::Int));
                state.assumptions.push(SmtExpr::Ge(
                    Box::new(SmtExpr::Var(lf.clone())),
                    Box::new(SmtExpr::IntLit(0)),
                ));
                Ok(SymVal::List {
                    val: SmtExpr::Var(v),
                    len: SmtExpr::Var(lf),
                    elem_ty: Box::new(TypeExpr::Named("Any".into())),
                })
            }

            Expr::Cast { expr: inner, ty } => {
                let iv = self.check_and_eval_expr(inner, line, state, fenv)?;
                self.apply_cast_sym(iv, ty, state)
            }

            other => self.eval_sym_val(other, state, 0),
        }
    }

    fn eval_tree_size_sym(&mut self, sv: &SymVal, state: &mut SymState) -> SmtExpr {
        match sv {
            SymVal::List { len, .. } => len.clone(),
            SymVal::Bytes { .. } => SmtExpr::IntLit(0),
            SymVal::Tuple(elems) => {
                let mut sum = SmtExpr::IntLit(1);
                for el in elems {
                    let sub = self.eval_tree_size_sym(el, state);
                    sum = SmtExpr::Add(Box::new(sum), Box::new(sub));
                }
                sum
            }
            _ => {
                let key = sv
                    .as_smt()
                    .map(|s| s.to_smtlib2())
                    .unwrap_or_else(|_| format!("{sv:?}"));
                if let Some(existing) = state.tree_sizes.get(&key) {
                    return existing.clone();
                }
                let tf = self.next_fresh("tsize");
                state.vars.push((tf.clone(), SmtSort::Int));
                let v = SmtExpr::Var(tf);
                state.assumptions.push(SmtExpr::Ge(
                    Box::new(v.clone()),
                    Box::new(SmtExpr::IntLit(0)),
                ));
                state.tree_sizes.insert(key, v.clone());
                v
            }
        }
    }

    fn apply_cast_sym(
        &mut self,
        iv: SymVal,
        ty: &TypeExpr,
        state: &mut SymState,
    ) -> Result<SymVal, String> {
        let resolved = self.resolve_alias(ty);
        match &resolved {
            TypeExpr::Named(n) if n == "Int" => match iv {
                SymVal::Scalar(_) => Ok(iv),
                SymVal::Bytes { val, len } => {
                    let f = self.next_fresh("as_int");
                    state.vars.push((f.clone(), SmtSort::Int));
                    let fvar = SmtExpr::Var(f);
                    let mut bounded = false;
                    if let SmtExpr::Var(bname) = &val {
                        if let Some(&(lo, hi_opt)) = state.byte_int_bounds.get(bname) {
                            bounded = true;
                            state.assumptions.push(SmtExpr::Ge(
                                Box::new(fvar.clone()),
                                Box::new(SmtExpr::IntLit(lo)),
                            ));
                            if let Some(hi) = hi_opt {
                                state.assumptions.push(SmtExpr::Le(
                                    Box::new(fvar.clone()),
                                    Box::new(SmtExpr::IntLit(hi)),
                                ));
                            }
                        }
                    }
                    if !bounded {
                        // Exact CLVM two's-complement atom invariants for 0-byte and 1-byte buffers:
                        state.assumptions.push(SmtExpr::Implies(
                            Box::new(SmtExpr::Eq(
                                Box::new(len.clone()),
                                Box::new(SmtExpr::IntLit(0)),
                            )),
                            Box::new(SmtExpr::Eq(
                                Box::new(fvar.clone()),
                                Box::new(SmtExpr::IntLit(0)),
                            )),
                        ));
                        state.assumptions.push(SmtExpr::Implies(
                            Box::new(SmtExpr::Eq(Box::new(len), Box::new(SmtExpr::IntLit(1)))),
                            Box::new(SmtExpr::And(vec![
                                SmtExpr::Ge(Box::new(fvar.clone()), Box::new(SmtExpr::IntLit(-128))),
                                SmtExpr::Le(Box::new(fvar.clone()), Box::new(SmtExpr::IntLit(127))),
                            ])),
                        ));
                    }
                    Ok(SymVal::Scalar(fvar))
                }
                _ => {
                    let f = self.next_fresh("as_int");
                    state.vars.push((f.clone(), SmtSort::Int));
                    Ok(SymVal::Scalar(SmtExpr::Var(f)))
                }
            },
            TypeExpr::Named(n) if n == "Bool" => match iv {
                SymVal::Scalar(s) => Ok(SymVal::Scalar(ensure_bool_smt(s, &state.vars))),
                _ => {
                    let f = self.next_fresh("as_bool");
                    state.vars.push((f.clone(), SmtSort::Bool));
                    Ok(SymVal::Scalar(SmtExpr::Var(f)))
                }
            },
            TypeExpr::Named(n)
                if matches!(
                    n.as_str(),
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
                ) =>
            {
                // Zero-byte static `x as Bytes32` cast does NOT check length at runtime!
                // Preserve `iv`'s actual symbolic `len` rather than fabricating `32/48/96/33/64`.
                if let SymVal::Bytes { val, len } = iv {
                    return Ok(SymVal::Bytes { val, len });
                }
                let memo_key = iv
                    .as_smt()
                    .ok()
                    .map(|s| format!("{}__cast__{}", s.to_smtlib2(), n));
                if let Some(ref mk) = memo_key {
                    if let Some(existing) = state.cast_memo.get(mk) {
                        return Ok(existing.clone());
                    }
                }
                let f = self.next_fresh("as_bytes");
                let mut bsv =
                    self.bind_fresh_param(&f, &resolved, TrustOrigin::UntrustedSolution, state)?;
                if let (Ok(ev), SymVal::Bytes { val: ref mut nv, .. }) = (iv.as_smt(), &mut bsv) {
                    if !is_smt_bool(&ev, &state.vars) {
                        *nv = ev;
                    }
                }
                if let Some(mk) = memo_key {
                    state.cast_memo.insert(mk, bsv.clone());
                }
                Ok(bsv)
            }
            TypeExpr::Tuple(elems) => {
                if matches!(iv, SymVal::Tuple(_)) {
                    return Ok(iv);
                }
                let parent_size = self.eval_tree_size_sym(&iv, state);
                let f = self.next_fresh("as_tup");
                let tup_sv =
                    self.bind_fresh_param(&f, &resolved, TrustOrigin::UntrustedSolution, state)?;
                let tup_size = self.eval_tree_size_sym(&tup_sv, state);
                state
                    .assumptions
                    .push(SmtExpr::Eq(Box::new(parent_size), Box::new(tup_size)));
                let _ = elems;
                Ok(tup_sv)
            }
            TypeExpr::List(_) => {
                if matches!(iv, SymVal::List { .. }) {
                    return Ok(iv);
                }
                let f = self.next_fresh("as_list");
                self.bind_fresh_param(&f, &resolved, TrustOrigin::UntrustedSolution, state)
            }
            TypeExpr::Named(sname)
                if self.structs.contains_key(sname)
                    || super::builtin_condition_struct(sname).is_some()
                    || sname == "SingletonLineage"
                    || sname == "MojoBalance" =>
            {
                if matches!(&iv, SymVal::Struct { name, .. } if name == sname) {
                    return Ok(iv);
                }
                let f = self.next_fresh(&format!("as_{sname}"));
                self.bind_fresh_param(&f, &resolved, TrustOrigin::UntrustedSolution, state)
            }
            _ => Ok(iv),
        }
    }

    fn eval_builtin_call_sym(
        &mut self,
        callee: &str,
        arg_vals: &[SymVal],
        state: &mut SymState,
    ) -> Result<SymVal, String> {
        match callee {
            "tree_size" if arg_vals.len() == 1 => {
                let sz = self.eval_tree_size_sym(&arg_vals[0], state);
                Ok(SymVal::Scalar(sz))
            }
            "strlen" if arg_vals.len() == 1 => {
                if let Some(l) = arg_vals[0].byte_or_list_len() {
                    return Ok(SymVal::Scalar(l));
                }
                let f = self.next_fresh("strlen");
                state.vars.push((f.clone(), SmtSort::Int));
                state.assumptions.push(SmtExpr::Ge(
                    Box::new(SmtExpr::Var(f.clone())),
                    Box::new(SmtExpr::IntLit(0)),
                ));
                Ok(SymVal::Scalar(SmtExpr::Var(f)))
            }
            "lognot" if arg_vals.len() == 1 => {
                if let Ok(a) = arg_vals[0].as_smt() {
                    return Ok(SymVal::Scalar(SmtExpr::Sub(
                        Box::new(SmtExpr::IntLit(-1)),
                        Box::new(a),
                    )));
                }
                let f = self.next_fresh("lognot");
                state.vars.push((f.clone(), SmtSort::Int));
                Ok(SymVal::Scalar(SmtExpr::Var(f)))
            }
            "divmod" if arg_vals.len() == 2 => {
                if let (Ok(a), Ok(b)) = (arg_vals[0].as_smt(), arg_vals[1].as_smt()) {
                    return Ok(SymVal::Tuple(vec![
                        SymVal::Scalar(SmtExpr::Div(Box::new(a.clone()), Box::new(b.clone()))),
                        SymVal::Scalar(SmtExpr::Mod(Box::new(a), Box::new(b))),
                    ]));
                }
                let q = self.next_fresh("quot");
                let r = self.next_fresh("rem");
                state.vars.push((q.clone(), SmtSort::Int));
                state.vars.push((r.clone(), SmtSort::Int));
                Ok(SymVal::Tuple(vec![
                    SymVal::Scalar(SmtExpr::Var(q)),
                    SymVal::Scalar(SmtExpr::Var(r)),
                ]))
            }
            "sha256" | "tree_hash" | "sha256tree" | "tree_hash_atom" | "tree_hash_pair"
            | "curry_tree_hash" | "coinid" | "keccak256" => {
                let mut key = format!("{callee}(");
                for (i, av) in arg_vals.iter().enumerate() {
                    if i > 0 {
                        key.push(',');
                    }
                    if let Ok(s) = av.as_smt() {
                        key.push_str(&s.to_smtlib2());
                    } else {
                        key.push_str(&format!("{av:?}"));
                    }
                }
                key.push(')');
                let h_expr = if let Some(existing) = self.hash_uf_memo.get(&key) {
                    existing.clone()
                } else {
                    let hf = self.next_fresh("digest32");
                    state.vars.push((hf.clone(), SmtSort::Int));
                    let v = SmtExpr::Var(hf);
                    self.hash_uf_memo.insert(key, v.clone());
                    v
                };
                Ok(SymVal::Bytes {
                    val: h_expr,
                    len: SmtExpr::IntLit(32),
                })
            }
            _ => {
                let f = self.next_fresh("builtin");
                state.vars.push((f.clone(), SmtSort::Int));
                Ok(SymVal::Scalar(SmtExpr::Var(f)))
            }
        }
    }

    fn try_unfold_pure_call(
        &mut self,
        target: &FnDecl,
        arg_vals: &[SymVal],
        caller_state: &mut SymState,
        depth: usize,
    ) -> Option<SymVal> {
        if depth > 8 || arg_vals.len() != target.params.len() {
            return None;
        }
        let mut sub_st = SymState {
            vars: caller_state.vars.clone(),
            assumptions: Vec::new(),
            bindings: BTreeMap::new(),
            var_types: BTreeMap::new(),
            is_type_preds: caller_state.is_type_preds.clone(),
            tree_sizes: caller_state.tree_sizes.clone(),
            byte_int_bounds: caller_state.byte_int_bounds.clone(),
            cast_memo: caller_state.cast_memo.clone(),
            emitted: Vec::new(),
            emitted_unbounded: false,
        };
        for (p, av) in target.params.iter().zip(arg_vals.iter()) {
            sub_st.bindings.insert(p.name.clone(), av.clone());
            sub_st.var_types.insert(p.name.clone(), p.ty.clone());
        }
        let res = self.eval_pure_stmts(&target.body, &mut sub_st, depth + 1)?;
        caller_state.vars = sub_st.vars;
        caller_state.is_type_preds = sub_st.is_type_preds;
        caller_state.tree_sizes = sub_st.tree_sizes;
        caller_state.byte_int_bounds = sub_st.byte_int_bounds;
        caller_state.cast_memo = sub_st.cast_memo;
        caller_state.assumptions.extend(sub_st.assumptions);
        Some(res)
    }

    fn eval_pure_stmts(
        &mut self,
        stmts: &[Stmt],
        state: &mut SymState,
        depth: usize,
    ) -> Option<SymVal> {
        for (idx, s) in stmts.iter().enumerate() {
            let is_last = idx + 1 == stmts.len();
            match s {
                Stmt::Let { name, value, .. } => {
                    let sv = self.eval_sym_val(value, state, depth).ok()?;
                    state.bindings.insert(name.clone(), sv);
                }
                Stmt::Return { value: Some(e), .. } => {
                    return self.eval_sym_val(e, state, depth).ok();
                }
                Stmt::Expr(e) if is_last => {
                    return self.eval_sym_val(e, state, depth).ok();
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch: Some(eb),
                    ..
                } if is_last => {
                    let cs = self.eval_smt_bool(cond, state, depth).ok()?;
                    let mut ts = state.clone();
                    let tv = self.eval_pure_stmts(then_branch, &mut ts, depth)?.as_smt().ok()?;
                    state.vars = ts.vars;
                    let mut es = state.clone();
                    let ev = self.eval_pure_stmts(eb, &mut es, depth)?.as_smt().ok()?;
                    state.vars = es.vars;
                    if is_smt_bool(&tv, &state.vars) != is_smt_bool(&ev, &state.vars) {
                        return None;
                    }
                    return Some(SymVal::Scalar(SmtExpr::Ite(
                        Box::new(cs),
                        Box::new(tv),
                        Box::new(ev),
                    )));
                }
                _ => return None,
            }
        }
        None
    }

    fn eval_smt_bool(
        &mut self,
        expr: &Expr,
        state: &mut SymState,
        depth: usize,
    ) -> Result<SmtExpr, String> {
        let s = self.eval_smt_expr(expr, state, depth)?;
        Ok(ensure_bool_smt(s, &state.vars))
    }

    fn eval_smt_expr(
        &mut self,
        expr: &Expr,
        state: &mut SymState,
        depth: usize,
    ) -> Result<SmtExpr, String> {
        self.eval_sym_val(expr, state, depth)?.as_smt()
    }

    fn project_sym_field(
        &mut self,
        bv: SymVal,
        field: &str,
        state: &mut SymState,
    ) -> Result<SymVal, String> {
        if field == "length" {
            if let Some(l) = bv.byte_or_list_len() {
                return Ok(SymVal::Scalar(l));
            }
        }
        match bv {
            SymVal::Struct { name, fields } => fields
                .get(field)
                .cloned()
                .ok_or_else(|| format!("field '{field}' not found on struct '{name}' in Z3")),
            SymVal::Tuple(ts) if field == "first" && !ts.is_empty() => Ok(ts[0].clone()),
            SymVal::Tuple(ts) if field == "rest" && ts.len() == 2 => Ok(ts[1].clone()),
            SymVal::Tuple(ts) if field == "rest" && ts.len() > 2 => {
                Ok(SymVal::Tuple(ts[1..].to_vec()))
            }
            SymVal::List {
                len, elem_ty, ..
            } => match field {
                "first" => {
                    let fresh = self.next_fresh("list_head");
                    self.bind_fresh_param(
                        &fresh,
                        &elem_ty,
                        TrustOrigin::UntrustedSolution,
                        state,
                    )
                }
                "rest" => {
                    let fresh = self.next_fresh("list_tail");
                    state.vars.push((fresh.clone(), SmtSort::Int));
                    let tail_len = SmtExpr::Ite(
                        Box::new(SmtExpr::Gt(
                            Box::new(len.clone()),
                            Box::new(SmtExpr::IntLit(0)),
                        )),
                        Box::new(SmtExpr::Sub(Box::new(len), Box::new(SmtExpr::IntLit(1)))),
                        Box::new(SmtExpr::IntLit(0)),
                    );
                    Ok(SymVal::List {
                        val: SmtExpr::Var(fresh),
                        len: tail_len,
                        elem_ty,
                    })
                }
                _ => Err(format!("cannot project '.{field}' on List in Z3 verification")),
            },
            SymVal::Scalar(_) if matches!(field, "first" | "rest") => {
                let fresh = self.next_fresh(&format!("sexp_{field}"));
                state.vars.push((fresh.clone(), SmtSort::Int));
                Ok(SymVal::Scalar(SmtExpr::Var(fresh)))
            }
            _ => Err(format!("cannot project '.{field}' in Z3 verification")),
        }
    }

    fn eval_is_type_sym(
        &mut self,
        iv: &SymVal,
        ty: &TypeExpr,
        state: &mut SymState,
    ) -> SmtExpr {
        let resolved = self.resolve_alias(ty);
        match (iv, &resolved) {
            (SymVal::List { len, .. }, TypeExpr::Nil) => {
                SmtExpr::Eq(Box::new(len.clone()), Box::new(SmtExpr::IntLit(0)))
            }
            (SymVal::List { len, .. }, _) => {
                SmtExpr::Gt(Box::new(len.clone()), Box::new(SmtExpr::IntLit(0)))
            }
            (SymVal::Bytes { len, .. }, TypeExpr::Nil) => {
                SmtExpr::Eq(Box::new(len.clone()), Box::new(SmtExpr::IntLit(0)))
            }
            (SymVal::Bytes { len, .. }, TypeExpr::Named(n)) => match n.as_str() {
                "Bytes32" => SmtExpr::Eq(Box::new(len.clone()), Box::new(SmtExpr::IntLit(32))),
                "Bytes48" | "PublicKey" => {
                    SmtExpr::Eq(Box::new(len.clone()), Box::new(SmtExpr::IntLit(48)))
                }
                "Signature" => SmtExpr::Eq(Box::new(len.clone()), Box::new(SmtExpr::IntLit(96))),
                "K1PublicKey" | "R1PublicKey" => {
                    SmtExpr::Eq(Box::new(len.clone()), Box::new(SmtExpr::IntLit(33)))
                }
                "K1Signature" | "R1Signature" => {
                    SmtExpr::Eq(Box::new(len.clone()), Box::new(SmtExpr::IntLit(64)))
                }
                "Bytes" | "String" | "Atom" | "Any" | "Int" => SmtExpr::BoolLit(true),
                _ => SmtExpr::BoolLit(false),
            },
            (SymVal::Struct { .. } | SymVal::Tuple(_), TypeExpr::Nil) => SmtExpr::BoolLit(false),
            (SymVal::Struct { name, .. }, TypeExpr::Named(n)) if name == n || n == "Pair" => {
                SmtExpr::BoolLit(true)
            }
            (SymVal::Tuple(_), TypeExpr::Tuple(_)) => SmtExpr::BoolLit(true),
            _ => {
                let repr = iv
                    .as_smt()
                    .map(|s| s.to_smtlib2())
                    .unwrap_or_else(|_| format!("{iv:?}"));
                let key = format!("{repr}__is__{}", resolved.display_name());
                if let Some(existing) = state.is_type_preds.get(&key) {
                    return existing.clone();
                }
                let pred = self.next_fresh("istype");
                state.vars.push((pred.clone(), SmtSort::Bool));
                let v = SmtExpr::Var(pred);
                state.is_type_preds.insert(key, v.clone());
                v
            }
        }
    }

    fn eval_sym_val(
        &mut self,
        expr: &Expr,
        state: &mut SymState,
        depth: usize,
    ) -> Result<SymVal, String> {
        if depth > 16 {
            return Err("maximum spec function unfolding depth (16) exceeded".into());
        }
        match expr {
            Expr::Int(v) => Ok(SymVal::Scalar(SmtExpr::IntLit(*v))),
            Expr::BigInt { bytes, .. } => {
                let (negative, digits) = clvm_int_bytes_to_decimal(bytes);
                Ok(SymVal::Scalar(SmtExpr::BigIntLit { negative, digits }))
            }
            Expr::Bool(b) => Ok(SymVal::Scalar(SmtExpr::BoolLit(*b))),
            Expr::Nil => Ok(SymVal::Bytes {
                val: SmtExpr::IntLit(0),
                len: SmtExpr::IntLit(0),
            }),
            Expr::Bytes(b) => {
                let val = if b.len() <= 15 {
                    SmtExpr::IntLit(decode_clvm_int(b))
                } else {
                    let (negative, digits) = clvm_int_bytes_to_decimal(b);
                    SmtExpr::BigIntLit { negative, digits }
                };
                Ok(SymVal::Bytes {
                    val,
                    len: SmtExpr::IntLit(b.len() as i128),
                })
            }
            Expr::Str(s) => {
                let b = s.as_bytes();
                let val = if b.len() <= 15 {
                    SmtExpr::IntLit(decode_clvm_int(b))
                } else {
                    let (negative, digits) = clvm_int_bytes_to_decimal(b);
                    SmtExpr::BigIntLit { negative, digits }
                };
                Ok(SymVal::Bytes {
                    val,
                    len: SmtExpr::IntLit(b.len() as i128),
                })
            }
            Expr::Ident(name) => {
                if let Some(sv) = state.bindings.get(name) {
                    return Ok(sv.clone());
                }
                if let Some(ClvmExpr::Atom(b)) = self.consts.get(name) {
                    let is_bytes_const = self.module.items.iter().any(|it| {
                        matches!(
                            it,
                            Item::Const(cd)
                                if &cd.name == name
                                    && matches!(
                                        &cd.ty,
                                        TypeExpr::Named(tn)
                                            if matches!(
                                                tn.as_str(),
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
                                    )
                        )
                    });
                    if is_bytes_const {
                        let val = if b.len() <= 15 {
                            SmtExpr::IntLit(decode_clvm_int(b))
                        } else {
                            let (negative, digits) = clvm_int_bytes_to_decimal(b);
                            SmtExpr::BigIntLit { negative, digits }
                        };
                        return Ok(SymVal::Bytes {
                            val,
                            len: SmtExpr::IntLit(b.len() as i128),
                        });
                    }
                    if b.len() <= 15 {
                        return Ok(SymVal::Scalar(SmtExpr::IntLit(decode_clvm_int(b))));
                    }
                    let (negative, digits) = clvm_int_bytes_to_decimal(b);
                    return Ok(SymVal::Bytes {
                        val: SmtExpr::BigIntLit { negative, digits },
                        len: SmtExpr::IntLit(b.len() as i128),
                    });
                }
                // Unbound variable (e.g., in standalone `verify`)
                if !state.vars.iter().any(|(n, _)| n == name) {
                    state.vars.push((name.clone(), SmtSort::Int));
                }
                Ok(SymVal::Scalar(SmtExpr::Var(name.clone())))
            }
            Expr::Field { base, field } => {
                // `emitted.created_mojos` and `emitted.count` inside `ensures`
                if matches!(base.as_ref(), Expr::Ident(id) if id == "emitted") {
                    if state.emitted_unbounded {
                        let uf = self.next_fresh(&format!("emitted_unbounded_{field}"));
                        state.vars.push((uf.clone(), SmtSort::Int));
                        state.assumptions.push(SmtExpr::Ge(
                            Box::new(SmtExpr::Var(uf.clone())),
                            Box::new(SmtExpr::IntLit(0)),
                        ));
                        return Ok(SymVal::Scalar(SmtExpr::Var(uf)));
                    }
                    return match field.as_str() {
                        "created_mojos" => {
                            let mut sum = SmtExpr::IntLit(0);
                            for c in &state.emitted {
                                if matches!(
                                    c.struct_name.as_str(),
                                    "CreateCoin" | "ReserveCreateCoin"
                                ) {
                                    if let Some(amt) = c.fields.get("amount") {
                                        let pos_amt = SmtExpr::Ite(
                                            Box::new(SmtExpr::Gt(
                                                Box::new(amt.clone()),
                                                Box::new(SmtExpr::IntLit(0)),
                                            )),
                                            Box::new(amt.clone()),
                                            Box::new(SmtExpr::IntLit(0)),
                                        );
                                        sum = if sum == SmtExpr::IntLit(0) {
                                            pos_amt
                                        } else {
                                            SmtExpr::Add(Box::new(sum), Box::new(pos_amt))
                                        };
                                    }
                                }
                            }
                            Ok(SymVal::Scalar(sum))
                        }
                        "count" => Ok(SymVal::Scalar(SmtExpr::IntLit(state.emitted.len() as i128))),
                        other => Err(format!("unknown `emitted.{other}` observer")),
                    };
                }

                let bv = self.eval_sym_val(base, state, depth + 1)?;
                self.project_sym_field(bv, field, state)
            }
            Expr::Invoke { callee, args } => {
                if let Expr::Field { base, field } = callee.as_ref() {
                    if matches!(base.as_ref(), Expr::Ident(id) if id == "emitted") {
                        return self.eval_emitted_method(field, args, state, depth + 1);
                    }
                }
                Err("dynamic closure invocation cannot be unfolded in Z3 contract".into())
            }
            Expr::Unary { op, expr: inner } => {
                let s = self.eval_smt_expr(inner, state, depth + 1)?;
                let out = match op {
                    UnaryOp::Neg => SmtExpr::Sub(Box::new(SmtExpr::IntLit(0)), Box::new(s)),
                    UnaryOp::Not => SmtExpr::Not(Box::new(ensure_bool_smt(s, &state.vars))),
                };
                Ok(SymVal::Scalar(out))
            }
            Expr::Binary { op, left, right } => {
                let lv = self.eval_sym_val(left, state, depth + 1)?;
                let rv = self.eval_sym_val(right, state, depth + 1)?;
                if *op == BinOp::Add {
                    if let (Some(ll), Some(rl)) = (lv.byte_or_list_len(), rv.byte_or_list_len()) {
                        let f = self.next_fresh("cat");
                        state.vars.push((f.clone(), SmtSort::Int));
                        if matches!(left.as_ref(), Expr::Bytes(b) if b.as_slice() == [0u8]) {
                            let hi = if rl == SmtExpr::IntLit(1) {
                                Some(255)
                            } else {
                                None
                            };
                            state.byte_int_bounds.insert(f.clone(), (0, hi));
                        }
                        return Ok(SymVal::Bytes {
                            val: SmtExpr::Var(f),
                            len: SmtExpr::Add(Box::new(ll), Box::new(rl)),
                        });
                    }
                }
                let l = lv.as_smt()?;
                let r = rv.as_smt()?;
                match eval_binary_smt_typed(*op, l.clone(), r.clone(), &state.vars) {
                    Ok(s) => Ok(SymVal::Scalar(s)),
                    Err(_) if *op == BinOp::BitAnd => {
                        let nonneg_mask = match (&l, &r) {
                            (_, SmtExpr::IntLit(k)) if *k >= 0 => Some(*k),
                            (SmtExpr::IntLit(k), _) if *k >= 0 => Some(*k),
                            _ => None,
                        };
                        let fresh = self.next_fresh("bitand");
                        state.vars.push((fresh.clone(), SmtSort::Int));
                        let fvar = SmtExpr::Var(fresh);
                        if let Some(k) = nonneg_mask {
                            state.assumptions.push(SmtExpr::Ge(
                                Box::new(fvar.clone()),
                                Box::new(SmtExpr::IntLit(0)),
                            ));
                            state.assumptions.push(SmtExpr::Le(
                                Box::new(fvar.clone()),
                                Box::new(SmtExpr::IntLit(k)),
                            ));
                        }
                        Ok(SymVal::Scalar(fvar))
                    }
                    Err(e) => Err(e),
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = self.eval_smt_bool(cond, state, depth + 1)?;
                let t = self.eval_smt_expr(then_expr, state, depth + 1)?;
                let e = self.eval_smt_expr(else_expr, state, depth + 1)?;
                Ok(SymVal::Scalar(SmtExpr::Ite(
                    Box::new(c),
                    Box::new(t),
                    Box::new(e),
                )))
            }
            Expr::IsType { expr: inner, ty } => {
                let iv = self.eval_sym_val(inner, state, depth + 1)?;
                let b = self.eval_is_type_sym(&iv, ty, state);
                Ok(SymVal::Scalar(b))
            }
            Expr::Cast { expr: inner, ty } => {
                let iv = self.eval_sym_val(inner, state, depth + 1)?;
                self.apply_cast_sym(iv, ty, state)
            }
            Expr::Call { callee, args } => {
                let mut avals = Vec::with_capacity(args.len());
                for a in args {
                    avals.push(self.eval_sym_val(a, state, depth + 1)?);
                }
                if let Some(spec_f) = self.spec_fns.get(callee).cloned() {
                    if let Some(unfolded) =
                        self.try_unfold_pure_call(&spec_f, &avals, state, depth + 1)
                    {
                        return Ok(unfolded);
                    }
                }
                self.eval_builtin_call_sym(callee, &avals, state)
            }
            Expr::Tuple(elems) => {
                let mut ts = Vec::with_capacity(elems.len());
                for e in elems {
                    ts.push(self.eval_sym_val(e, state, depth + 1)?);
                }
                Ok(SymVal::Tuple(ts))
            }
            other => Err(format!(
                "unsupported expression in Z3 specification: {other:?}"
            )),
        }
    }

    fn eval_emitted_method(
        &mut self,
        method: &str,
        args: &[ListItem],
        state: &mut SymState,
        depth: usize,
    ) -> Result<SymVal, String> {
        if state.emitted_unbounded {
            return match method {
                "count" => {
                    let uf = self.next_fresh("emitted_unbounded_count");
                    state.vars.push((uf.clone(), SmtSort::Int));
                    state.assumptions.push(SmtExpr::Ge(
                        Box::new(SmtExpr::Var(uf.clone())),
                        Box::new(SmtExpr::IntLit(0)),
                    ));
                    Ok(SymVal::Scalar(SmtExpr::Var(uf)))
                }
                "has" => {
                    let ub = self.next_fresh("emitted_unbounded_has");
                    state.vars.push((ub.clone(), SmtSort::Bool));
                    Ok(SymVal::Scalar(SmtExpr::Var(ub)))
                }
                other => Err(format!("unknown `emitted.{other}(...)` observer method")),
            };
        }
        match method {
            "count" => {
                if args.is_empty() {
                    return Ok(SymVal::Scalar(SmtExpr::IntLit(state.emitted.len() as i128)));
                }
                if let ListItem::Elem(Expr::Ident(cname)) = &args[0] {
                    let n = state
                        .emitted
                        .iter()
                        .filter(|c| &c.struct_name == cname)
                        .count();
                    return Ok(SymVal::Scalar(SmtExpr::IntLit(n as i128)));
                }
                Err("`emitted.count(...)` expects a condition struct name such as `CreateCoin`".into())
            }
            "has" => {
                let Some(ListItem::Elem(pat)) = args.first() else {
                    return Err("`emitted.has(...)` requires a condition argument".into());
                };
                match pat {
                    Expr::Ident(cname) => {
                        let hit = state.emitted.iter().any(|c| &c.struct_name == cname);
                        Ok(SymVal::Scalar(SmtExpr::BoolLit(hit)))
                    }
                    Expr::StructInit {
                        name: cname,
                        fields: pfields,
                    } => {
                        let emitted_snapshot = state.emitted.clone();
                        let mut disjuncts = Vec::new();
                        for c in &emitted_snapshot {
                            if &c.struct_name != cname {
                                continue;
                            }
                            let mut field_matches = Vec::new();
                            let mut possible = true;
                            for (pf_name, pf_expr) in pfields {
                                if pf_name == "__wildcard_rest" || pf_name == "__spread_base" {
                                    continue;
                                }
                                let pat_smt = self.eval_smt_expr(pf_expr, state, depth + 1)?;
                                if let Some(actual_smt) = c.fields.get(pf_name) {
                                    field_matches.push(SmtExpr::Eq(
                                        Box::new(actual_smt.clone()),
                                        Box::new(pat_smt),
                                    ));
                                } else {
                                    possible = false;
                                    break;
                                }
                            }
                            if possible {
                                disjuncts.push(if field_matches.is_empty() {
                                    SmtExpr::BoolLit(true)
                                } else {
                                    SmtExpr::And(field_matches)
                                });
                            }
                        }
                        Ok(SymVal::Scalar(if disjuncts.is_empty() {
                            SmtExpr::BoolLit(false)
                        } else {
                            SmtExpr::Or(disjuncts)
                        }))
                    }
                    _ => Err("`emitted.has(...)` expects a condition name or struct pattern".into()),
                }
            }
            other => Err(format!("unknown `emitted.{other}(...)` observer method")),
        }
    }

    fn merge_sym_val_ite(
        &mut self,
        cond: &SmtExpr,
        tv: SymVal,
        ev: SymVal,
        state: &mut SymState,
    ) -> SymVal {
        let b_cond = ensure_bool_smt(cond.clone(), &state.vars);
        match (tv, ev) {
            (
                SymVal::Bytes { val: tv_v, len: tv_l },
                SymVal::Bytes { val: ev_v, len: ev_l },
            ) => SymVal::Bytes {
                val: SmtExpr::Ite(Box::new(b_cond.clone()), Box::new(tv_v), Box::new(ev_v)),
                len: SmtExpr::Ite(Box::new(b_cond), Box::new(tv_l), Box::new(ev_l)),
            },
            (
                SymVal::List {
                    val: tv_v,
                    len: tv_l,
                    elem_ty,
                },
                SymVal::List {
                    val: ev_v,
                    len: ev_l,
                    ..
                },
            ) => SymVal::List {
                val: SmtExpr::Ite(Box::new(b_cond.clone()), Box::new(tv_v), Box::new(ev_v)),
                len: SmtExpr::Ite(Box::new(b_cond), Box::new(tv_l), Box::new(ev_l)),
                elem_ty,
            },
            (SymVal::Tuple(ts), SymVal::Tuple(es)) if ts.len() == es.len() => {
                let merged = ts
                    .into_iter()
                    .zip(es)
                    .map(|(t, e)| self.merge_sym_val_ite(&b_cond, t, e, state))
                    .collect();
                SymVal::Tuple(merged)
            }
            (
                SymVal::Struct {
                    name: tn,
                    fields: tf,
                },
                SymVal::Struct {
                    name: en,
                    fields: mut ef,
                },
            ) if tn == en => {
                let mut mf = BTreeMap::new();
                for (k, t_sub) in tf {
                    if let Some(e_sub) = ef.remove(&k) {
                        mf.insert(k, self.merge_sym_val_ite(&b_cond, t_sub, e_sub, state));
                    } else {
                        let h = self.havoc_sym_val_like(&t_sub, "ite_field", state);
                        mf.insert(k, self.merge_sym_val_ite(&b_cond, t_sub, h, state));
                    }
                }
                SymVal::Struct {
                    name: tn,
                    fields: mf,
                }
            }
            (other_t, other_e) => match (other_t.as_smt(), other_e.as_smt()) {
                (Ok(ts), Ok(es)) if is_smt_bool(&ts, &state.vars) == is_smt_bool(&es, &state.vars) => {
                    SymVal::Scalar(SmtExpr::Ite(Box::new(b_cond), Box::new(ts), Box::new(es)))
                }
                _ => {
                    let fresh = self.next_fresh("ite_any");
                    state.vars.push((fresh.clone(), SmtSort::Int));
                    SymVal::Scalar(SmtExpr::Var(fresh))
                }
            },
        }
    }

    fn havoc_sym_val_like(
        &mut self,
        template: &SymVal,
        tag: &str,
        state: &mut SymState,
    ) -> SymVal {
        match template {
            SymVal::Scalar(s) => {
                let sort = if is_smt_bool(s, &state.vars) {
                    SmtSort::Bool
                } else {
                    SmtSort::Int
                };
                let f = self.next_fresh(tag);
                state.vars.push((f.clone(), sort));
                SymVal::Scalar(SmtExpr::Var(f))
            }
            SymVal::Bytes { .. } => {
                let vf = self.next_fresh(tag);
                let lf = self.next_fresh(&format!("{tag}_len"));
                state.vars.push((vf.clone(), SmtSort::Int));
                state.vars.push((lf.clone(), SmtSort::Int));
                state.assumptions.push(SmtExpr::Ge(
                    Box::new(SmtExpr::Var(lf.clone())),
                    Box::new(SmtExpr::IntLit(0)),
                ));
                SymVal::Bytes {
                    val: SmtExpr::Var(vf),
                    len: SmtExpr::Var(lf),
                }
            }
            SymVal::List { elem_ty, .. } => {
                let vf = self.next_fresh(tag);
                let lf = self.next_fresh(&format!("{tag}_len"));
                state.vars.push((vf.clone(), SmtSort::Int));
                state.vars.push((lf.clone(), SmtSort::Int));
                state.assumptions.push(SmtExpr::Ge(
                    Box::new(SmtExpr::Var(lf.clone())),
                    Box::new(SmtExpr::IntLit(0)),
                ));
                SymVal::List {
                    val: SmtExpr::Var(vf),
                    len: SmtExpr::Var(lf),
                    elem_ty: elem_ty.clone(),
                }
            }
            SymVal::Tuple(elems) => SymVal::Tuple(
                elems
                    .iter()
                    .map(|e| self.havoc_sym_val_like(e, tag, state))
                    .collect(),
            ),
            SymVal::Struct { name, fields } => {
                let mut mf = BTreeMap::new();
                for (k, fv) in fields {
                    mf.insert(k.clone(), self.havoc_sym_val_like(fv, tag, state));
                }
                SymVal::Struct {
                    name: name.clone(),
                    fields: mf,
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn discharge_arg_ghost_and_len_obligations(
        &mut self,
        param_name: &str,
        param_ty: &TypeExpr,
        arg_val: &SymVal,
        target: &FnDecl,
        line: usize,
        state: &mut SymState,
        fenv: &mut FnVerifyEnv<'_>,
    ) -> Result<(), String> {
        let resolved = self.resolve_alias(param_ty);
        match &resolved {
            TypeExpr::Named(sname) => {
                if let Some(sdecl) = self.structs.get(sname).cloned() {
                    if let SymVal::Struct { fields, .. } = arg_val {
                        for sf in &sdecl.fields {
                            if !sf.is_ghost {
                                if let (Some(fty), Some(f_av)) = (&sf.ty, fields.get(&sf.name)) {
                                    self.discharge_arg_ghost_and_len_obligations(
                                        &format!("{param_name}.{}", sf.name),
                                        fty,
                                        f_av,
                                        target,
                                        line,
                                        state,
                                        fenv,
                                    )?;
                                }
                            } else if let Some(inv_expr) = &sf.ghost_invariant {
                                let mut ghost_st = state.clone();
                                for (k, v) in fields {
                                    ghost_st.bindings.insert(k.clone(), v.clone());
                                }
                                let inv_goal = self.eval_smt_bool(inv_expr, &mut ghost_st, 0)?;
                                state.vars = ghost_st.vars;
                                state.is_type_preds = ghost_st.is_type_preds;
                                let ob_name = format!(
                                    "{}::line_{line}::call_{}_arg_{}_ghost_{}",
                                    fenv.fn_decl.name, target.name, param_name, sf.name
                                );
                                self.discharge(ob_name, state, inv_goal, fenv)?;
                            }
                        }
                    } else if sdecl.fields.iter().any(|f| f.is_ghost) {
                        // Passing an untrusted unverified scalar (`Any`) into a struct with `ghost` invariants fails closed!
                        let ob_name = format!(
                            "{}::line_{line}::call_{}_arg_{}_unverified_ghost_struct",
                            fenv.fn_decl.name, target.name, param_name
                        );
                        self.discharge(ob_name, state, SmtExpr::BoolLit(false), fenv)?;
                    }
                } else if fenv.check_totality {
                    let expected_len = match sname.as_str() {
                        "Bytes32" => Some(32i128),
                        "Bytes48" | "PublicKey" => Some(48),
                        "Signature" => Some(96),
                        "K1PublicKey" | "R1PublicKey" => Some(33),
                        "K1Signature" | "R1Signature" => Some(64),
                        _ => None,
                    };
                    if let Some(exp) = expected_len {
                        if param_relies_on_static_byte_len(param_name, target) {
                            if let Some(actual_len) = arg_val.byte_or_list_len() {
                                let ob_name = format!(
                                    "{}::line_{line}::call_{}_arg_{}_len_{exp}",
                                    fenv.fn_decl.name, target.name, param_name
                                );
                                self.discharge(
                                    ob_name,
                                    state,
                                    SmtExpr::Eq(Box::new(actual_len), Box::new(SmtExpr::IntLit(exp))),
                                    fenv,
                                )?;
                            }
                        }
                    }
                }
            }
            TypeExpr::Tuple(elems) => {
                if let SymVal::Tuple(av_elems) = arg_val {
                    for (idx, (et, ea)) in elems.iter().zip(av_elems.iter()).enumerate() {
                        self.discharge_arg_ghost_and_len_obligations(
                            &format!("{param_name}_{idx}"),
                            et,
                            ea,
                            target,
                            line,
                            state,
                            fenv,
                        )?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
}

fn param_relies_on_static_byte_len(param_name: &str, target: &FnDecl) -> bool {
    // Check if `target` already explicitly asserts or requires `param_name`'s length at entry!
    let self_checks_len = target.requires.iter().any(|r| expr_checks_var_len(r, param_name))
        || target.body.iter().take(3).any(|s| match s {
            Stmt::Assert { cond, .. } => expr_checks_var_len(cond, param_name),
            _ => false,
        });
    if self_checks_len {
        return false;
    }
    let mut relies = false;
    blue_syntax::walk::visit_stmts(&target.body, &mut |e| match e {
        Expr::Index { base, .. } | Expr::Slice { base, .. } => {
            if expr_mentions_ident(base, param_name) {
                relies = true;
            }
        }
        Expr::Call { callee, args }
            if callee == "substr"
                && !args.is_empty()
                && expr_mentions_ident(&args[0], param_name) =>
        {
            relies = true;
        }
        _ => {}
    });
    relies
}

fn expr_mentions_ident(expr: &Expr, name: &str) -> bool {
    let mut hit = false;
    blue_syntax::walk::visit_expr(expr, &mut |e| {
        if matches!(e, Expr::Ident(id) if id == name) {
            hit = true;
        }
    });
    hit
}

fn expr_checks_var_len(expr: &Expr, name: &str) -> bool {
    let mut hit = false;
    blue_syntax::walk::visit_expr(expr, &mut |e| match e {
        Expr::Field { base, field } if field == "length" && expr_mentions_ident(base, name) => {
            hit = true;
        }
        Expr::Call { callee, args }
            if callee == "strlen" && args.first().is_some_and(|a| expr_mentions_ident(a, name)) =>
        {
            hit = true;
        }
        Expr::IsType { expr: inner, .. } if expr_mentions_ident(inner, name) => {
            hit = true;
        }
        _ => {}
    });
    hit
}

fn is_smt_bool(e: &SmtExpr, vars: &[(String, SmtSort)]) -> bool {
    match e {
        SmtExpr::BoolLit(_)
        | SmtExpr::Eq(..)
        | SmtExpr::Ne(..)
        | SmtExpr::Gt(..)
        | SmtExpr::Ge(..)
        | SmtExpr::Lt(..)
        | SmtExpr::Le(..)
        | SmtExpr::And(_)
        | SmtExpr::Or(_)
        | SmtExpr::Not(_)
        | SmtExpr::Implies(..)
        | SmtExpr::IsPair(_)
        | SmtExpr::IsNil(_)
        | SmtExpr::IsBytes32(_) => true,
        SmtExpr::Var(name) => vars
            .iter()
            .any(|(vn, sort)| vn == name && *sort == SmtSort::Bool),
        SmtExpr::Ite(_, t, _) => is_smt_bool(t, vars),
        _ => false,
    }
}

fn ensure_bool_smt(e: SmtExpr, vars: &[(String, SmtSort)]) -> SmtExpr {
    if is_smt_bool(&e, vars) {
        e
    } else {
        SmtExpr::Ne(Box::new(e), Box::new(SmtExpr::IntLit(0)))
    }
}

fn eval_binary_smt_typed(
    op: BinOp,
    l: SmtExpr,
    r: SmtExpr,
    vars: &[(String, SmtSort)],
) -> Result<SmtExpr, String> {
    let l_bool = is_smt_bool(&l, vars);
    let r_bool = is_smt_bool(&r, vars);
    match op {
        BinOp::Add if !l_bool && !r_bool => Ok(SmtExpr::Add(Box::new(l), Box::new(r))),
        BinOp::Sub if !l_bool && !r_bool => Ok(SmtExpr::Sub(Box::new(l), Box::new(r))),
        BinOp::Mul if !l_bool && !r_bool => Ok(SmtExpr::Mul(Box::new(l), Box::new(r))),
        BinOp::Div if !l_bool && !r_bool => Ok(SmtExpr::Div(Box::new(l), Box::new(r))),
        BinOp::Mod if !l_bool && !r_bool => Ok(SmtExpr::Mod(Box::new(l), Box::new(r))),
        BinOp::Eq if l_bool == r_bool => Ok(SmtExpr::Eq(Box::new(l), Box::new(r))),
        BinOp::Ne if l_bool == r_bool => Ok(SmtExpr::Ne(Box::new(l), Box::new(r))),
        BinOp::Gt if !l_bool && !r_bool => Ok(SmtExpr::Gt(Box::new(l), Box::new(r))),
        BinOp::Ge if !l_bool && !r_bool => Ok(SmtExpr::Ge(Box::new(l), Box::new(r))),
        BinOp::Lt if !l_bool && !r_bool => Ok(SmtExpr::Lt(Box::new(l), Box::new(r))),
        BinOp::Le if !l_bool && !r_bool => Ok(SmtExpr::Le(Box::new(l), Box::new(r))),
        BinOp::LogAnd => Ok(SmtExpr::And(vec![
            ensure_bool_smt(l, vars),
            ensure_bool_smt(r, vars),
        ])),
        BinOp::LogOr => Ok(SmtExpr::Or(vec![
            ensure_bool_smt(l, vars),
            ensure_bool_smt(r, vars),
        ])),
        BinOp::BitAnd => {
            if l_bool && r_bool {
                Ok(SmtExpr::And(vec![l, r]))
            } else if !l_bool && !r_bool {
                match &r {
                    SmtExpr::IntLit(1) => Ok(SmtExpr::Mod(Box::new(l), Box::new(SmtExpr::IntLit(2)))),
                    SmtExpr::IntLit(3) => Ok(SmtExpr::Mod(Box::new(l), Box::new(SmtExpr::IntLit(4)))),
                    SmtExpr::IntLit(7) => Ok(SmtExpr::Mod(Box::new(l), Box::new(SmtExpr::IntLit(8)))),
                    SmtExpr::IntLit(15) => Ok(SmtExpr::Mod(Box::new(l), Box::new(SmtExpr::IntLit(16)))),
                    SmtExpr::IntLit(255) => {
                        Ok(SmtExpr::Mod(Box::new(l), Box::new(SmtExpr::IntLit(256))))
                    }
                    _ => Err("integer bitwise & abstracted".into()),
                }
            } else {
                Err("mismatched sorts in `&`".into())
            }
        }
        BinOp::BitOr => {
            if l_bool && r_bool {
                Ok(SmtExpr::Or(vec![l, r]))
            } else {
                Err("integer bitwise | abstracted".into())
            }
        }
        BinOp::Shr if !l_bool && !r_bool => {
            if let SmtExpr::IntLit(k) = r {
                if (0..=30).contains(&k) {
                    return Ok(SmtExpr::Div(
                        Box::new(l),
                        Box::new(SmtExpr::IntLit(1i128 << k)),
                    ));
                }
            }
            Err("dynamic shift right abstracted".into())
        }
        BinOp::UShr if !l_bool && !r_bool => {
            Err("unsigned byte-shift `>>>` abstracted".into())
        }
        BinOp::Shl if !l_bool && !r_bool => {
            if let SmtExpr::IntLit(k) = r {
                if (0..=30).contains(&k) {
                    return Ok(SmtExpr::Mul(
                        Box::new(l),
                        Box::new(SmtExpr::IntLit(1i128 << k)),
                    ));
                }
            }
            Err("dynamic shift left abstracted".into())
        }
        _ => Err(format!("unsupported operator {op:?} in Z3 contract")),
    }
}

fn stmts_need_vcgen(
    stmts: &[Stmt],
    structs: &BTreeMap<String, StructDecl>,
    all_fns: &BTreeMap<String, FnDecl>,
) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Prove { .. } => true,
        Stmt::Let { value: e, .. }
        | Stmt::LetStructDestructure { value: e, .. }
        | Stmt::Emit { condition: e, .. }
        | Stmt::Assert { cond: e, .. }
        | Stmt::Return { value: Some(e), .. }
        | Stmt::Expr(e) => expr_needs_vcgen(e, structs, all_fns),
        Stmt::Consume { args, .. } => args.iter().any(|a| expr_needs_vcgen(a, structs, all_fns)),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            expr_needs_vcgen(cond, structs, all_fns)
                || stmts_need_vcgen(then_branch, structs, all_fns)
                || else_branch
                    .as_ref()
                    .is_some_and(|eb| stmts_need_vcgen(eb, structs, all_fns))
        }
        _ => false,
    })
}

fn expr_needs_vcgen(
    expr: &Expr,
    structs: &BTreeMap<String, StructDecl>,
    all_fns: &BTreeMap<String, FnDecl>,
) -> bool {
    let mut hit = false;
    blue_syntax::walk::visit_expr(expr, &mut |e| match e {
        Expr::Block { stmts, .. }
        | Expr::ForFold {
            body_stmts: stmts, ..
        }
        | Expr::ForMap {
            body_stmts: stmts, ..
        } => {
            if stmts_need_vcgen(stmts, structs, all_fns) {
                hit = true;
            }
        }
        Expr::StructInit { name, .. } => {
            if structs
                .get(name)
                .is_some_and(|sd| sd.fields.iter().any(|f| f.is_ghost))
            {
                hit = true;
            }
        }
        Expr::Call { callee, .. }
            if all_fns
                .get(callee)
                .is_some_and(|f| !f.requires.is_empty() || !f.ensures.is_empty()) =>
        {
            hit = true;
        }
        _ => {}
    });
    hit
}

fn fn_body_calls(target: &str, stmts: &[Stmt]) -> bool {
    let mut called = false;
    blue_syntax::walk::visit_stmts(stmts, &mut |e| {
        if let Expr::Call { callee, .. } = e {
            if callee == target {
                called = true;
            }
        }
    });
    called
}

fn render_contract_expr_compact(expr: &Expr) -> String {
    match expr {
        Expr::Int(v) => format!("{v}"),
        Expr::BigInt { text, .. } => text.clone(),
        Expr::Bool(b) => format!("{b}"),
        Expr::Nil => "nil".to_string(),
        Expr::Str(s) => format!("{s:?}"),
        Expr::Bytes(b) => format!("0x{}", hex::encode(b)),
        Expr::Ident(id) => id.clone(),
        Expr::Field { base, field } => format!("{}.{field}", render_contract_expr_compact(base)),
        Expr::Unary { op, expr: inner } => {
            let sym = match op {
                UnaryOp::Neg => "-",
                UnaryOp::Not => "!",
            };
            format!("{sym}{}", render_contract_expr_compact(inner))
        }
        Expr::Binary { op, left, right } => {
            let sym = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::UShr => ">>>",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::BitAnd => "&",
                BinOp::BitOr => "|",
                BinOp::BitXor => "^",
                BinOp::LogAnd => "&&",
                BinOp::LogOr => "||",
            };
            format!(
                "{} {sym} {}",
                render_contract_expr_compact(left),
                render_contract_expr_compact(right)
            )
        }
        Expr::Call { callee, args } => {
            let rendered: Vec<String> = args.iter().map(render_contract_expr_compact).collect();
            format!("{callee}({})", rendered.join(", "))
        }
        other => format!("{other:?}"),
    }
}

// ============================================================================
// Symbolic Worst-Case CLVM Execution & Mempool Cost Bounder (`#[max_cost(N)]`)
// ============================================================================

struct CostBoundCtx<'a> {
    fns: &'a BTreeMap<String, FnDecl>,
    consts: &'a BTreeMap<String, ClvmExpr>,
    upper_bounds: BTreeMap<String, u64>,
    strict_total_mode: bool,
    has_max_cost: bool,
    target: ClvmTarget,
}

/// Compute symbolic worst-case total mempool cost (`puzzle_bytes * 12,000 + worst_case_path_exec_cost`)
/// accounting for worst-case `if/else` paths, target-specific cryptographic & hash opcodes
/// (`--target mainnet` vs `--target hf2`), and `requires`-bounded loops/recursion.
pub fn compute_symbolic_max_cost(
    puzzle_fn: &FnDecl,
    fns: &BTreeMap<String, FnDecl>,
    consts: &BTreeMap<String, ClvmExpr>,
    puzzle_bytes: usize,
    module_is_total: bool,
    target: ClvmTarget,
) -> Result<u64, String> {
    let mut upper_bounds = BTreeMap::new();
    for req in &puzzle_fn.requires {
        extract_upper_bounds_from_req(req, consts, &mut upper_bounds);
    }

    let strict_total_mode = (module_is_total || puzzle_fn.is_total) && !puzzle_fn.is_partial;
    let ctx = CostBoundCtx {
        fns,
        consts,
        upper_bounds,
        strict_total_mode,
        has_max_cost: puzzle_fn.max_cost.is_some(),
        target,
    };

    let mut call_stack = BTreeSet::new();
    let worst_exec = ctx.bound_fn_exec_cost(puzzle_fn, &mut call_stack)?;
    let byte_cost = (puzzle_bytes as u64).saturating_mul(COST_PER_BYTE);
    Ok(byte_cost.saturating_add(worst_exec))
}

fn extract_upper_bounds_from_req(
    expr: &Expr,
    consts: &BTreeMap<String, ClvmExpr>,
    out: &mut BTreeMap<String, u64>,
) {
    match expr {
        Expr::Binary {
            op: BinOp::LogAnd | BinOp::BitAnd,
            left,
            right,
        } => {
            extract_upper_bounds_from_req(left, consts, out);
            extract_upper_bounds_from_req(right, consts, out);
        }
        Expr::Binary { op, left, right } => {
            if let (Some(key), Some(k)) = (bound_target_key(left), eval_nonneg_const(right, consts))
            {
                match op {
                    BinOp::Le | BinOp::Eq => {
                        let e = out.entry(key).or_insert(k);
                        *e = (*e).min(k);
                    }
                    BinOp::Lt if k > 0 => {
                        let e = out.entry(key).or_insert(k - 1);
                        *e = (*e).min(k - 1);
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

fn bound_target_key(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Field { base, field } => {
            let bkey = bound_target_key(base)?;
            Some(format!("{bkey}.{field}"))
        }
        Expr::Call { callee, args } if callee == "strlen" && args.len() == 1 => {
            let bkey = bound_target_key(&args[0])?;
            Some(format!("{bkey}.length"))
        }
        _ => None,
    }
}

fn eval_nonneg_const(expr: &Expr, consts: &BTreeMap<String, ClvmExpr>) -> Option<u64> {
    match expr {
        Expr::Int(v) if *v >= 0 => u64::try_from(*v).ok(),
        Expr::Ident(name) => {
            if let Some(ClvmExpr::Atom(b)) = consts.get(name) {
                let v = decode_clvm_int(b);
                if v >= 0 {
                    return u64::try_from(v).ok();
                }
            }
            None
        }
        _ => None,
    }
}

impl<'a> CostBoundCtx<'a> {
    fn bound_fn_exec_cost(
        &self,
        f: &FnDecl,
        call_stack: &mut BTreeSet<String>,
    ) -> Result<u64, String> {
        let is_self_rec = fn_body_calls(&f.name, &f.body);
        let mut local_bounds = self.upper_bounds.clone();
        for req in &f.requires {
            extract_upper_bounds_from_req(req, self.consts, &mut local_bounds);
        }
        for s in &f.body {
            match s {
                Stmt::Assert { cond, .. } => {
                    extract_upper_bounds_from_req(cond, self.consts, &mut local_bounds);
                }
                Stmt::Prove { .. } | Stmt::Let { .. } | Stmt::LetStructDestructure { .. } => {}
                _ => break,
            }
        }
        let child_self = CostBoundCtx {
            fns: self.fns,
            consts: self.consts,
            upper_bounds: local_bounds.clone(),
            strict_total_mode: self.strict_total_mode,
            has_max_cost: self.has_max_cost,
            target: self.target,
        };
        call_stack.insert(f.name.clone());
        let single_pass = child_self.bound_stmts(&f.body, &f.name, call_stack)?;
        call_stack.remove(&f.name);

        if !is_self_rec {
            return Ok(single_pass);
        }

        if let Some(dec) = &f.decreases {
            let resolve_dec_ceiling = |e: &Expr| -> Option<u64> {
                eval_nonneg_const(e, self.consts).or_else(|| {
                    bound_target_key(e).and_then(|key| {
                        local_bounds
                            .get(&key)
                            .or_else(|| local_bounds.get(key.trim_end_matches(".length")))
                            .copied()
                    })
                })
            };
            let trip_ceiling = resolve_dec_ceiling(dec).or_else(|| match dec {
                Expr::Binary {
                    op: BinOp::Sub,
                    left,
                    ..
                } => resolve_dec_ceiling(left),
                _ => None,
            });
            if let Some(k) = trip_ceiling {
                return Ok(single_pass.saturating_mul(k.saturating_add(1)));
            }
        }

        let _ = (self.strict_total_mode, self.has_max_cost);
        Ok(single_pass)
    }

    fn bound_stmts(
        &self,
        stmts: &[Stmt],
        fn_name: &str,
        call_stack: &mut BTreeSet<String>,
    ) -> Result<u64, String> {
        let mut total = 0u64;
        let mut active_bounds = self.upper_bounds.clone();
        for s in stmts {
            let step_ctx = CostBoundCtx {
                fns: self.fns,
                consts: self.consts,
                upper_bounds: active_bounds.clone(),
                strict_total_mode: self.strict_total_mode,
                has_max_cost: self.has_max_cost,
                target: self.target,
            };
            match s {
                Stmt::Prove { .. } => {}
                Stmt::Let { value, .. } | Stmt::LetStructDestructure { value, .. } => {
                    total = total.saturating_add(60).saturating_add(step_ctx.bound_expr(
                        value,
                        fn_name,
                        call_stack,
                    )?);
                }
                Stmt::Emit { condition, .. } => {
                    total = total.saturating_add(110).saturating_add(step_ctx.bound_expr(
                        condition,
                        fn_name,
                        call_stack,
                    )?);
                }
                Stmt::Consume { args, .. } => {
                    total = total.saturating_add(160);
                    for a in args {
                        total = total.saturating_add(step_ctx.bound_expr(a, fn_name, call_stack)?);
                    }
                }
                Stmt::Assert { cond, .. } => {
                    total = total.saturating_add(100).saturating_add(step_ctx.bound_expr(
                        cond,
                        fn_name,
                        call_stack,
                    )?);
                    // Only make `assert` upper bounds available to statements STRICTLY AFTER this dominating `assert`!
                    extract_upper_bounds_from_req(cond, self.consts, &mut active_bounds);
                }
                Stmt::Fail { .. } => {
                    total = total.saturating_add(40);
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        total = total.saturating_add(step_ctx.bound_expr(v, fn_name, call_stack)?);
                    }
                    break;
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    let cc = step_ctx.bound_expr(cond, fn_name, call_stack)?;
                    let mut then_bounds = active_bounds.clone();
                    extract_upper_bounds_from_req(cond, self.consts, &mut then_bounds);
                    let then_ctx = CostBoundCtx {
                        upper_bounds: then_bounds,
                        ..step_ctx
                    };
                    let tc = then_ctx.bound_stmts(then_branch, fn_name, call_stack)?;
                    let ec = if let Some(eb) = else_branch {
                        step_ctx.bound_stmts(eb, fn_name, call_stack)?
                    } else {
                        0
                    };
                    total = total.saturating_add(100).saturating_add(cc).saturating_add(tc.max(ec));
                }
                Stmt::Expr(e) => {
                    total = total.saturating_add(step_ctx.bound_expr(e, fn_name, call_stack)?);
                }
            }
        }
        Ok(total)
    }

    fn bound_expr(
        &self,
        expr: &Expr,
        fn_name: &str,
        call_stack: &mut BTreeSet<String>,
    ) -> Result<u64, String> {
        match expr {
            Expr::Int(_)
            | Expr::BigInt { .. }
            | Expr::Bytes(_)
            | Expr::Str(_)
            | Expr::Bool(_)
            | Expr::Nil => Ok(20),
            Expr::Ident(_) => Ok(48),
            Expr::Field { base, field } => {
                let step: u64 = if field == "length" { 170 } else { 60 };
                Ok(step.saturating_add(self.bound_expr(base, fn_name, call_stack)?))
            }
            Expr::Index { base, index } => Ok(260u64
                .saturating_add(self.bound_expr(base, fn_name, call_stack)?)
                .saturating_add(self.bound_expr(index, fn_name, call_stack)?)),
            Expr::Slice { base, start, end } => {
                let mut c = 260u64.saturating_add(self.bound_expr(base, fn_name, call_stack)?);
                if let Some(s) = start {
                    c = c.saturating_add(self.bound_expr(s, fn_name, call_stack)?);
                }
                if let Some(e) = end {
                    c = c.saturating_add(self.bound_expr(e, fn_name, call_stack)?);
                }
                Ok(c)
            }
            Expr::IsType { expr: inner, .. } => {
                Ok(120u64.saturating_add(self.bound_expr(inner, fn_name, call_stack)?))
            }
            Expr::Cast { expr: inner, .. } => self.bound_expr(inner, fn_name, call_stack),
            Expr::Unary { op, expr: inner } => {
                let step: u64 = match op {
                    UnaryOp::Neg => 180,
                    UnaryOp::Not => 90,
                };
                Ok(step.saturating_add(self.bound_expr(inner, fn_name, call_stack)?))
            }
            Expr::Binary { op, left, right } => {
                let lc = self.bound_expr(left, fn_name, call_stack)?;
                let rc = self.bound_expr(right, fn_name, call_stack)?;
                let op_cost: u64 = match op {
                    BinOp::Add | BinOp::Sub => 320,
                    BinOp::Mul | BinOp::Div | BinOp::Mod => 920,
                    BinOp::Eq | BinOp::Ne | BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le => 240,
                    _ => 220,
                };
                Ok(op_cost.saturating_add(lc).saturating_add(rc))
            }
            Expr::StructInit { fields, .. } => {
                let mut c = (fields.len() as u64).saturating_mul(60);
                for (_, fv) in fields {
                    c = c.saturating_add(self.bound_expr(fv, fn_name, call_stack)?);
                }
                Ok(c)
            }
            Expr::ListLit(items) => {
                let mut c = (items.len() as u64).saturating_mul(60);
                for it in items {
                    let (ListItem::Elem(e) | ListItem::Spread(e)) = it;
                    c = c.saturating_add(self.bound_expr(e, fn_name, call_stack)?);
                }
                Ok(c)
            }
            Expr::Tuple(elems) => {
                let mut c = (elems.len() as u64).saturating_mul(60);
                for e in elems {
                    c = c.saturating_add(self.bound_expr(e, fn_name, call_stack)?);
                }
                Ok(c)
            }
            Expr::Block { stmts, expr: tail } => Ok(self
                .bound_stmts(stmts, fn_name, call_stack)?
                .saturating_add(self.bound_expr(tail, fn_name, call_stack)?)),
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let cc = self.bound_expr(cond, fn_name, call_stack)?;
                let tc = self.bound_expr(then_expr, fn_name, call_stack)?;
                let ec = self.bound_expr(else_expr, fn_name, call_stack)?;
                Ok(100u64.saturating_add(cc).saturating_add(tc.max(ec)))
            }
            Expr::ForFold {
                list_expr,
                init_expr,
                body_stmts,
                result_expr,
                ..
            } => {
                let lc = self.bound_expr(list_expr, fn_name, call_stack)?;
                let ic = self.bound_expr(init_expr, fn_name, call_stack)?;
                let step = self
                    .bound_stmts(body_stmts, fn_name, call_stack)?
                    .saturating_add(self.bound_expr(result_expr, fn_name, call_stack)?)
                    .saturating_add(240);
                let trips = self.resolve_loop_bound(list_expr, fn_name)?;
                Ok(lc.saturating_add(ic).saturating_add(trips.saturating_mul(step)))
            }
            Expr::ForMap {
                list_expr,
                filter_cond,
                body_stmts,
                result_expr,
                ..
            } => {
                let lc = self.bound_expr(list_expr, fn_name, call_stack)?;
                let fc = if let Some(f) = filter_cond {
                    self.bound_expr(f, fn_name, call_stack)?
                } else {
                    0
                };
                let step = fc
                    .saturating_add(self.bound_stmts(body_stmts, fn_name, call_stack)?)
                    .saturating_add(self.bound_expr(result_expr, fn_name, call_stack)?)
                    .saturating_add(240);
                let trips = self.resolve_loop_bound(list_expr, fn_name)?;
                Ok(lc.saturating_add(trips.saturating_mul(step)))
            }
            Expr::Invoke { callee, args } => {
                let mut c = 300u64.saturating_add(self.bound_expr(callee, fn_name, call_stack)?);
                for it in args {
                    let (ListItem::Elem(e) | ListItem::Spread(e)) = it;
                    c = c.saturating_add(self.bound_expr(e, fn_name, call_stack)?);
                }
                Ok(c)
            }
            Expr::Lambda { .. } => Ok(120),
            Expr::Call { callee, args } => {
                let mut arg_cost = 0u64;
                for a in args {
                    arg_cost = arg_cost.saturating_add(self.bound_expr(a, fn_name, call_stack)?);
                }
                if call_stack.contains(callee) {
                    return Ok(arg_cost.saturating_add(180));
                }
                if let Some(target_fn) = self.fns.get(callee) {
                    let mut child_bounds = self.upper_bounds.clone();
                    for (p, a) in target_fn.params.iter().zip(args.iter()) {
                        if let Some(k) = eval_nonneg_const(a, self.consts) {
                            child_bounds.insert(p.name.clone(), k);
                        } else if let Some(akey) = bound_target_key(a) {
                            if let Some(&k) = self.upper_bounds.get(&akey) {
                                child_bounds.insert(p.name.clone(), k);
                            }
                            if let Some(&kl) = self.upper_bounds.get(&format!("{akey}.length")) {
                                child_bounds.insert(format!("{}.length", p.name), kl);
                            }
                        }
                    }
                    let child_ctx = CostBoundCtx {
                        fns: self.fns,
                        consts: self.consts,
                        upper_bounds: child_bounds,
                        strict_total_mode: self.strict_total_mode,
                        has_max_cost: self.has_max_cost,
                        target: self.target,
                    };
                    let body_cost = child_ctx.bound_fn_exec_cost(target_fn, call_stack)?;
                    return Ok(arg_cost.saturating_add(140).saturating_add(body_cost));
                }
                let is_hf2 = matches!(self.target, ClvmTarget::Hf2);
                let n_args = args.len() as u64;
                let op_cost = match callee.as_str() {
                    "secp256k1_verify" => 1_300_000,
                    "secp256r1_verify" => 1_850_000,
                    "pubkey_for_exp" => 1_325_700,
                    "point_add" | "g1_add" | "g1_subtract" => 101_094u64
                        .saturating_add(n_args.saturating_mul(1_343_980))
                        .saturating_add(480),
                    "g1_multiply" => {
                        if is_hf2 {
                            1_900_000
                        } else {
                            705_516
                        }
                    }
                    "g1_negate" => 1_392,
                    "g2_add" | "g2_subtract" => 80_000u64
                        .saturating_add(n_args.saturating_mul(1_950_000))
                        .saturating_add(960),
                    "g2_multiply" => {
                        if is_hf2 {
                            3_000_000
                        } else {
                            2_100_016
                        }
                    }
                    "g2_negate" => 2_164,
                    "g1_map" => {
                        if is_hf2 {
                            700_000
                        } else {
                            195_256
                        }
                    }
                    "g2_map" => {
                        if is_hf2 {
                            2_700_000
                        } else {
                            815_256
                        }
                    }
                    "bls_pairing_identity" => {
                        let pairs = (args.len() / 2) as u64;
                        if is_hf2 {
                            1_000_000u64.saturating_add(pairs.saturating_mul(5_000_000))
                        } else {
                            3_000_000u64.saturating_add(pairs.saturating_mul(1_200_000))
                        }
                    }
                    "bls_verify" => {
                        let pairs = (args.len().saturating_sub(1) / 2) as u64;
                        if is_hf2 {
                            1_000_000u64.saturating_add(pairs.saturating_mul(5_000_000))
                        } else {
                            3_000_000u64.saturating_add(pairs.saturating_mul(1_200_000))
                        }
                    }
                    "sha256" | "tree_hash_atom" | "tree_hash_pair" => 650,
                    "tree_hash" | "sha256tree" => match self.target {
                        ClvmTarget::Hf2 => 700,
                        ClvmTarget::Mainnet => 4_500,
                    },
                    "deep_equal" => match self.target {
                        ClvmTarget::Hf2 => 1_600,
                        ClvmTarget::Mainnet => 9_200,
                    },
                    "curry_tree_hash" => {
                        let n = match args.get(1) {
                            Some(Expr::ListLit(items)) => items.len() as u64,
                            _ => 2,
                        };
                        1_300u64.saturating_add(n.saturating_mul(2_600))
                    }
                    "keccak256" => 600,
                    "keccak256_verify" => match self.target {
                        ClvmTarget::Hf2 => 800,
                        ClvmTarget::Mainnet => 1_400,
                    },
                    "coinid" => 800,
                    "clvm_verify" => {
                        if let Some(c_expr) = args.first() {
                            if let Some(k) = eval_nonneg_const(c_expr, self.consts) {
                                k
                            } else if let Some(bkey) = bound_target_key(c_expr) {
                                if let Some(&k) = self.upper_bounds.get(&bkey) {
                                    k
                                } else if self.has_max_cost {
                                    return Err(format!(
                                        "#[max_cost] error in fn '{fn_name}': dynamic clvm_verify(cost, ...) requires an upper bound on '{}' (`requires {{ {} <= K }}` or `assert {} <= K;`)",
                                        render_contract_expr_compact(c_expr),
                                        render_contract_expr_compact(c_expr),
                                        render_contract_expr_compact(c_expr),
                                    ));
                                } else {
                                    500
                                }
                            } else if self.has_max_cost {
                                return Err(format!(
                                    "#[max_cost] error in fn '{fn_name}': dynamic clvm_verify(cost, ...) requires a constant or upper-bounded cost expression"
                                ));
                            } else {
                                500
                            }
                        } else {
                            500
                        }
                    }
                    "modpow" => 3_500,
                    "divmod" => 980,
                    "substr" | "concat" | "strlen" | "gt_bytes" => 260,
                    _ => 200,
                };
                Ok(arg_cost.saturating_add(op_cost))
            }
        }
    }

    fn resolve_loop_bound(&self, list_expr: &Expr, fn_name: &str) -> Result<u64, String> {
        match list_expr {
            Expr::Nil => Ok(0),
            Expr::ListLit(items)
                if items.iter().all(|i| matches!(i, ListItem::Elem(_))) =>
            {
                Ok(items.len() as u64)
            }
            _ => {
                if let Some(bkey) = bound_target_key(list_expr) {
                    if let Some(&k) = self
                        .upper_bounds
                        .get(&format!("{bkey}.length"))
                        .or_else(|| self.upper_bounds.get(&bkey))
                    {
                        return Ok(k);
                    }
                }
                if self.has_max_cost {
                    return Err(format!(
                        "#[max_cost] error in fn '{fn_name}': unbounded loop over '{}' requires a dominating length bound (`requires {{ {}.length <= K }}` or `assert {}.length <= K;`)",
                        render_contract_expr_compact(list_expr),
                        render_contract_expr_compact(list_expr),
                        render_contract_expr_compact(list_expr),
                    ));
                }
                Ok(1)
            }
        }
    }
}
