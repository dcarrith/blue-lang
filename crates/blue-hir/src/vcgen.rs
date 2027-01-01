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
        let sym = ctx.bind_fresh_param(&p.name, &p.ty, &mut state)?;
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
    Bytes { val: SmtExpr, len: SmtExpr },
    List { val: SmtExpr, len: SmtExpr },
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
    emitted: Vec<EmittedCondSym>,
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
    solver: &'a Z3Solver,
    outcomes: &'a mut Vec<VerifyOutcome>,
    axioms: &'a mut Vec<String>,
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

    let mut outcomes = Vec::new();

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
        for p in &f.params {
            let sv = ctx.bind_fresh_param(&p.name, &p.ty, &mut init_state)?;
            init_state.bindings.insert(p.name.clone(), sv);
        }

        for req in &f.requires {
            let r_smt = ctx.eval_smt_expr(req, &mut init_state, 0)?;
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
            solver,
            outcomes: &mut outcomes,
            axioms: &mut axioms,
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
                let len_inv = match n.as_str() {
                    "Bytes32" => SmtExpr::Eq(Box::new(lvar.clone()), Box::new(SmtExpr::IntLit(32))),
                    "PublicKey" => {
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
                };
                state.assumptions.push(len_inv);
                Ok(SymVal::Bytes {
                    val: SmtExpr::Var(vname),
                    len: lvar,
                })
            }
            TypeExpr::List(_) => {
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
                })
            }
            TypeExpr::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for (i, et) in elems.iter().enumerate() {
                    out.push(self.bind_fresh_param(&format!("{prefix}__{i}"), et, state)?);
                }
                Ok(SymVal::Tuple(out))
            }
            TypeExpr::Named(sname) if self.structs.contains_key(sname) => {
                let sdecl = self.structs[sname].clone();
                let mut fmap = BTreeMap::new();
                for sf in &sdecl.fields {
                    if sf.is_ghost {
                        continue;
                    }
                    if let Some(fixed) = &sf.fixed_value {
                        let fv = self.eval_sym_val(fixed, state, 0)?;
                        fmap.insert(sf.name.clone(), fv);
                    } else if let Some(fty) = &sf.ty {
                        let fv =
                            self.bind_fresh_param(&format!("{prefix}__{}", sf.name), fty, state)?;
                        fmap.insert(sf.name.clone(), fv);
                    }
                }
                // Inject all `ghost` struct invariants as active Z3 assumptions!
                for sf in &sdecl.fields {
                    if sf.is_ghost {
                        if let Some(inv_expr) = &sf.ghost_invariant {
                            let mut ghost_state = state.clone();
                            for (k, v) in &fmap {
                                ghost_state.bindings.insert(k.clone(), v.clone());
                            }
                            let inv_smt = self.eval_smt_expr(inv_expr, &mut ghost_state, 0)?;
                            state.vars = ghost_state.vars;
                            state.assumptions.push(inv_smt);
                        }
                    }
                }
                Ok(SymVal::Struct {
                    name: sname.clone(),
                    fields: fmap,
                })
            }
            TypeExpr::Named(sname) if sname == "SingletonLineage" => {
                let mut fmap = BTreeMap::new();
                fmap.insert(
                    "launcher_id".into(),
                    self.bind_fresh_param(
                        &format!("{prefix}__launcher_id"),
                        &TypeExpr::Named("Bytes32".into()),
                        state,
                    )?,
                );
                fmap.insert(
                    "inner_puzzle_hash".into(),
                    self.bind_fresh_param(
                        &format!("{prefix}__inner_puzzle_hash"),
                        &TypeExpr::Named("Bytes32".into()),
                        state,
                    )?,
                );
                fmap.insert(
                    "amount".into(),
                    self.bind_fresh_param(
                        &format!("{prefix}__amount"),
                        &TypeExpr::Named("Int".into()),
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
        let ob = ProofObligation {
            name: ob_name,
            vars: state.vars.clone(),
            assumptions: state.assumptions.clone(),
            goal,
        };
        let outcome = fenv.solver.verify(&ob);
        match &outcome {
            VerifyOutcome::Counterexample { obligation, model } => {
                return Err(format!(
                    "Z3 Formal Verification FAILED for '{obligation}':\nCounterexample:\n{model}"
                ));
            }
            VerifyOutcome::Unknown { obligation, .. } => {
                fenv.axioms
                    .push(format!("solver:rlimit_unknown({obligation})"));
            }
            VerifyOutcome::Proven { .. } => {}
        }
        fenv.outcomes.push(outcome);
        Ok(())
    }

    fn verify_ensures_on_exit(
        &mut self,
        state: &mut SymState,
        fenv: &mut FnVerifyEnv<'_>,
    ) -> Result<(), String> {
        for (idx, ens) in fenv.fn_decl.ensures.iter().enumerate() {
            let goal = self.eval_smt_expr(ens, state, 0)?;
            let ob_name = if fenv.fn_decl.ensures.len() == 1 {
                format!("{}::ensures", fenv.fn_decl.name)
            } else {
                format!("{}::ensures_{}", fenv.fn_decl.name, idx + 1)
            };
            self.discharge(ob_name, state, goal, fenv)?;
        }
        Ok(())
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
                    Stmt::Let { name, value, span, .. } => {
                        let sv = self.check_and_eval_expr(value, span.line, &mut st, fenv)?;
                        if name != "_" {
                            st.bindings.insert(name.clone(), sv);
                        }
                        next_states.push(st);
                    }

                    Stmt::LetStructDestructure {
                        bindings,
                        value,
                        span,
                        ..
                    } => {
                        let sv = self.check_and_eval_expr(value, span.line, &mut st, fenv)?;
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
                        let lemma = self.check_and_eval_smt(expr, span.line, &mut st, fenv)?;
                        let ob_name = format!("{}::line_{}::prove_cut", fenv.fn_decl.name, span.line);
                        self.discharge(ob_name, &st, lemma.clone(), fenv)?;
                        st.assumptions.push(lemma);
                        next_states.push(st);
                    }

                    Stmt::Assert { cond, span, .. } => {
                        if let Ok(c_smt) = self.check_and_eval_smt(cond, span.line, &mut st, fenv)
                        {
                            st.assumptions.push(c_smt);
                        } else {
                            self.check_expr_obligations_only(cond, span.line, &mut st, fenv)?;
                        }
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
                            self.check_and_eval_smt(cond, span.line, &mut st, fenv).ok();
                        if cond_smt_opt.is_none() {
                            self.check_expr_obligations_only(cond, span.line, &mut st, fenv)?;
                        }
                        let mut then_st = st.clone();
                        let mut else_st = st;
                        if let Some(c_smt) = cond_smt_opt {
                            then_st.assumptions.push(c_smt.clone());
                            else_st.assumptions.push(SmtExpr::Not(Box::new(c_smt)));
                        }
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
                // Short-circuit path assumption for `&&` / `||`!
                let mut rhs_state = state.clone();
                if *op == BinOp::LogAnd {
                    if let Ok(lc) = lv.as_smt() {
                        rhs_state.assumptions.push(lc);
                    }
                } else if *op == BinOp::LogOr {
                    if let Ok(lc) = lv.as_smt() {
                        rhs_state.assumptions.push(SmtExpr::Not(Box::new(lc)));
                    }
                }
                let rv = self.check_and_eval_expr(right, line, &mut rhs_state, fenv)?;
                state.vars = rhs_state.vars;

                if fenv.check_totality && matches!(op, BinOp::Div | BinOp::Mod) {
                    let denom = rv.as_smt()?;
                    let ob_name = format!(
                        "{}::line_{line}::{}_divisor_nonzero",
                        fenv.fn_decl.name,
                        if *op == BinOp::Div { "div" } else { "mod" }
                    );
                    let goal = SmtExpr::Ne(Box::new(denom), Box::new(SmtExpr::IntLit(0)));
                    self.discharge(ob_name, state, goal, fenv)?;
                }

                // Byte concatenation length tracking
                if *op == BinOp::Add {
                    if let (Some(ll), Some(rl)) = (lv.byte_or_list_len(), rv.byte_or_list_len()) {
                        let fresh = self.next_fresh("concat");
                        state.vars.push((fresh.clone(), SmtSort::Int));
                        return Ok(SymVal::Bytes {
                            val: SmtExpr::Var(fresh),
                            len: SmtExpr::Add(Box::new(ll), Box::new(rl)),
                        });
                    }
                }

                match (lv.as_smt(), rv.as_smt()) {
                    (Ok(l), Ok(r)) => Ok(SymVal::Scalar(eval_binary_smt(*op, l, r).unwrap_or_else(
                        |_| {
                            let fresh = self.next_fresh("binop");
                            state.vars.push((fresh.clone(), SmtSort::Int));
                            SmtExpr::Var(fresh)
                        },
                    ))),
                    _ => {
                        let fresh = self.next_fresh("val");
                        state.vars.push((fresh.clone(), SmtSort::Int));
                        Ok(SymVal::Scalar(SmtExpr::Var(fresh)))
                    }
                }
            }

            Expr::Unary { op, expr: inner } => {
                let iv = self.check_and_eval_expr(inner, line, state, fenv)?;
                if let Ok(s) = iv.as_smt() {
                    let out = match op {
                        UnaryOp::Neg => SmtExpr::Sub(Box::new(SmtExpr::IntLit(0)), Box::new(s)),
                        UnaryOp::Not => SmtExpr::Not(Box::new(s)),
                    };
                    Ok(SymVal::Scalar(out))
                } else {
                    Ok(iv)
                }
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
                            let inv_goal = self.eval_smt_expr(inv_expr, &mut ghost_st, 0)?;
                            state.vars = ghost_st.vars;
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

                // Builtin totality checks (`divmod`, `substr`)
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

                // Caller-proven `requires` & modular `ensures` assumption for module helpers!
                if let Some(target) = self.all_fns.get(callee).cloned() {
                    for (r_idx, req) in target.requires.iter().enumerate() {
                        let mut call_st = state.clone();
                        for (p, av) in target.params.iter().zip(arg_vals.iter()) {
                            call_st.bindings.insert(p.name.clone(), av.clone());
                        }
                        let req_goal = self.eval_smt_expr(req, &mut call_st, 0)?;
                        state.vars = call_st.vars;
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

                    // Otherwise allocate fresh return `SymVal` (which automatically injects return `ghost` invariants!)
                    // and assume `target.ensures`!
                    let ret_ty = target
                        .ret_ty
                        .clone()
                        .unwrap_or_else(|| TypeExpr::Named("Int".into()));
                    let ret_prefix = self.next_fresh(&format!("ret_{}", target.name));
                    let ret_sv = self.bind_fresh_param(&ret_prefix, &ret_ty, state)?;
                    for ens in &target.ensures {
                        let mut post_st = state.clone();
                        for (p, av) in target.params.iter().zip(arg_vals.iter()) {
                            post_st.bindings.insert(p.name.clone(), av.clone());
                        }
                        post_st.bindings.insert("result".to_string(), ret_sv.clone());
                        if let Ok(ens_smt) = self.eval_smt_expr(ens, &mut post_st, 0) {
                            state.vars = post_st.vars;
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
                let c_smt_opt = cv.as_smt().ok();
                let mut t_st = state.clone();
                let mut e_st = state.clone();
                if let Some(cs) = &c_smt_opt {
                    t_st.assumptions.push(cs.clone());
                    e_st.assumptions.push(SmtExpr::Not(Box::new(cs.clone())));
                }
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
                let ev = self.check_and_eval_expr(else_expr, line, &mut e_st, fenv)?;
                for v in &e_st.vars {
                    if !state.vars.contains(v) {
                        state.vars.push(v.clone());
                    }
                }
                if let (Some(cs), Ok(ts), Ok(es)) = (c_smt_opt, tv.as_smt(), ev.as_smt()) {
                    Ok(SymVal::Scalar(SmtExpr::Ite(
                        Box::new(cs),
                        Box::new(ts),
                        Box::new(es),
                    )))
                } else {
                    Ok(tv)
                }
            }

            Expr::Block { stmts, expr: tail } => {
                let mut sub = state.clone();
                let open = self.walk_stmts(stmts, sub.clone(), fenv)?;
                if let Some(first_open) = open.into_iter().next() {
                    sub = first_open;
                }
                let res = self.check_and_eval_expr(tail, line, &mut sub, fenv)?;
                state.vars = sub.vars;
                Ok(res)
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
                let _ = self.check_and_eval_expr(list_expr, line, state, fenv)?;
                let init_v = self.check_and_eval_expr(init_expr, line, state, fenv)?;
                let mut loop_st = state.clone();
                let item_f = self.next_fresh("item");
                loop_st.vars.push((item_f.clone(), SmtSort::Int));
                loop_st
                    .bindings
                    .insert(item_var.clone(), SymVal::Scalar(SmtExpr::Var(item_f)));
                loop_st.bindings.insert(acc_var.clone(), init_v);
                let open = self.walk_stmts(body_stmts, loop_st.clone(), fenv)?;
                if let Some(mut st_b) = open.into_iter().next() {
                    let _ = self.check_and_eval_expr(result_expr, line, &mut st_b, fenv)?;
                    for v in &st_b.vars {
                        if !state.vars.contains(v) {
                            state.vars.push(v.clone());
                        }
                    }
                }
                let res_f = self.next_fresh("fold_res");
                state.vars.push((res_f.clone(), SmtSort::Int));
                Ok(SymVal::Scalar(SmtExpr::Var(res_f)))
            }

            Expr::ForMap {
                item_var,
                list_expr,
                filter_cond,
                body_stmts,
                result_expr,
            } => {
                let _ = self.check_and_eval_expr(list_expr, line, state, fenv)?;
                let mut loop_st = state.clone();
                let item_f = self.next_fresh("item");
                loop_st.vars.push((item_f.clone(), SmtSort::Int));
                loop_st
                    .bindings
                    .insert(item_var.clone(), SymVal::Scalar(SmtExpr::Var(item_f)));
                if let Some(fc) = filter_cond {
                    if let Ok(fc_s) = self.check_and_eval_smt(fc, line, &mut loop_st, fenv) {
                        loop_st.assumptions.push(fc_s);
                    }
                }
                let open = self.walk_stmts(body_stmts, loop_st, fenv)?;
                if let Some(mut st_b) = open.into_iter().next() {
                    let _ = self.check_and_eval_expr(result_expr, line, &mut st_b, fenv)?;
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
                Ok(SymVal::List {
                    val: SmtExpr::Var(v),
                    len: SmtExpr::Var(lf),
                })
            }

            Expr::Cast { expr: inner, .. } => self.check_and_eval_expr(inner, line, state, fenv),

            other => self.eval_sym_val(other, state, 0),
        }
    }

    fn eval_builtin_call_sym(
        &mut self,
        callee: &str,
        arg_vals: &[SymVal],
        state: &mut SymState,
    ) -> Result<SymVal, String> {
        match callee {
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
            emitted: Vec::new(),
        };
        for (p, av) in target.params.iter().zip(arg_vals.iter()) {
            sub_st.bindings.insert(p.name.clone(), av.clone());
        }
        let res = self.eval_pure_stmts(&target.body, &mut sub_st, depth + 1)?;
        caller_state.vars = sub_st.vars;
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
                    let cs = self.eval_smt_expr(cond, state, depth).ok()?;
                    let mut ts = state.clone();
                    let tv = self.eval_pure_stmts(then_branch, &mut ts, depth)?.as_smt().ok()?;
                    state.vars = ts.vars;
                    let mut es = state.clone();
                    let ev = self.eval_pure_stmts(eb, &mut es, depth)?.as_smt().ok()?;
                    state.vars = es.vars;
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

    fn eval_smt_expr(
        &mut self,
        expr: &Expr,
        state: &mut SymState,
        depth: usize,
    ) -> Result<SmtExpr, String> {
        self.eval_sym_val(expr, state, depth)?.as_smt()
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
                    _ => Err(format!("cannot project '.{field}' in Z3 verification")),
                }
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
                    UnaryOp::Not => SmtExpr::Not(Box::new(s)),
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
                        return Ok(SymVal::Bytes {
                            val: SmtExpr::Var(f),
                            len: SmtExpr::Add(Box::new(ll), Box::new(rl)),
                        });
                    }
                }
                let l = lv.as_smt()?;
                let r = rv.as_smt()?;
                Ok(SymVal::Scalar(eval_binary_smt(*op, l, r)?))
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = self.eval_smt_expr(cond, state, depth + 1)?;
                let t = self.eval_smt_expr(then_expr, state, depth + 1)?;
                let e = self.eval_smt_expr(else_expr, state, depth + 1)?;
                Ok(SymVal::Scalar(SmtExpr::Ite(
                    Box::new(c),
                    Box::new(t),
                    Box::new(e),
                )))
            }
            Expr::IsType { expr: inner, ty } => {
                let s = Box::new(self.eval_smt_expr(inner, state, depth + 1)?);
                let out = match ty {
                    TypeExpr::Nil => SmtExpr::IsNil(s),
                    _ => SmtExpr::IsPair(s),
                };
                Ok(SymVal::Scalar(out))
            }
            Expr::Cast { expr: inner, .. } => self.eval_sym_val(inner, state, depth + 1),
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
}

fn eval_binary_smt(op: BinOp, l: SmtExpr, r: SmtExpr) -> Result<SmtExpr, String> {
    let lb = Box::new(l);
    let rb = Box::new(r);
    match op {
        BinOp::Add => Ok(SmtExpr::Add(lb, rb)),
        BinOp::Sub => Ok(SmtExpr::Sub(lb, rb)),
        BinOp::Mul => Ok(SmtExpr::Mul(lb, rb)),
        BinOp::Div => Ok(SmtExpr::Div(lb, rb)),
        BinOp::Mod => Ok(SmtExpr::Mod(lb, rb)),
        BinOp::Eq => Ok(SmtExpr::Eq(lb, rb)),
        BinOp::Ne => Ok(SmtExpr::Ne(lb, rb)),
        BinOp::Gt => Ok(SmtExpr::Gt(lb, rb)),
        BinOp::Ge => Ok(SmtExpr::Ge(lb, rb)),
        BinOp::Lt => Ok(SmtExpr::Lt(lb, rb)),
        BinOp::Le => Ok(SmtExpr::Le(lb, rb)),
        BinOp::BitAnd | BinOp::LogAnd => Ok(SmtExpr::And(vec![*lb, *rb])),
        BinOp::BitOr | BinOp::LogOr => Ok(SmtExpr::Or(vec![*lb, *rb])),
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
                .is_some_and(|f| !f.requires.is_empty() || !f.ensures.is_empty())
            => {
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
        Expr::Field { base, field } if field == "length" => {
            if let Expr::Ident(name) = base.as_ref() {
                Some(format!("{name}.length"))
            } else {
                None
            }
        }
        Expr::Call { callee, args } if callee == "strlen" && args.len() == 1 => {
            if let Expr::Ident(name) = &args[0] {
                Some(format!("{name}.length"))
            } else {
                None
            }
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
        call_stack.insert(f.name.clone());
        let single_pass = self.bound_stmts(&f.body, &f.name, call_stack)?;
        call_stack.remove(&f.name);

        if !is_self_rec {
            return Ok(single_pass);
        }

        // Determine recursion trip-count multiplier from `decreases` + `requires`!
        let mut local_bounds = self.upper_bounds.clone();
        for req in &f.requires {
            extract_upper_bounds_from_req(req, self.consts, &mut local_bounds);
        }

        if let Some(dec) = &f.decreases {
            if let Some(k) = eval_nonneg_const(dec, self.consts).or_else(|| {
                bound_target_key(dec).and_then(|key| {
                    local_bounds
                        .get(&key)
                        .or_else(|| local_bounds.get(key.trim_end_matches(".length")))
                        .copied()
                })
            }) {
                return Ok(single_pass.saturating_mul(k.saturating_add(1)));
            }
        }

        if self.strict_total_mode && self.has_max_cost {
            return Err(format!(
                "#[max_cost] on recursive #[total] fn '{}' requires a constant or `requires`-bounded `decreases` measure (e.g. `requires {{ n <= 16 }}` + `decreases {{ n }}`)",
                f.name
            ));
        }

        Ok(single_pass)
    }

    fn bound_stmts(
        &self,
        stmts: &[Stmt],
        fn_name: &str,
        call_stack: &mut BTreeSet<String>,
    ) -> Result<u64, String> {
        let mut total = 0u64;
        for s in stmts {
            match s {
                Stmt::Prove { .. } => {}
                Stmt::Let { value, .. } | Stmt::LetStructDestructure { value, .. } => {
                    total = total.saturating_add(60).saturating_add(self.bound_expr(
                        value,
                        fn_name,
                        call_stack,
                    )?);
                }
                Stmt::Emit { condition, .. } => {
                    total = total.saturating_add(110).saturating_add(self.bound_expr(
                        condition,
                        fn_name,
                        call_stack,
                    )?);
                }
                Stmt::Consume { args, .. } => {
                    total = total.saturating_add(160);
                    for a in args {
                        total = total.saturating_add(self.bound_expr(a, fn_name, call_stack)?);
                    }
                }
                Stmt::Assert { cond, .. } => {
                    total = total.saturating_add(100).saturating_add(self.bound_expr(
                        cond,
                        fn_name,
                        call_stack,
                    )?);
                }
                Stmt::Fail { .. } => {
                    total = total.saturating_add(40);
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        total = total.saturating_add(self.bound_expr(v, fn_name, call_stack)?);
                    }
                    break;
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    let cc = self.bound_expr(cond, fn_name, call_stack)?;
                    let tc = self.bound_stmts(then_branch, fn_name, call_stack)?;
                    let ec = if let Some(eb) = else_branch {
                        self.bound_stmts(eb, fn_name, call_stack)?
                    } else {
                        0
                    };
                    total = total.saturating_add(100).saturating_add(cc).saturating_add(tc.max(ec));
                }
                Stmt::Expr(e) => {
                    total = total.saturating_add(self.bound_expr(e, fn_name, call_stack)?);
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
                    let body_cost = self.bound_fn_exec_cost(target_fn, call_stack)?;
                    return Ok(arg_cost.saturating_add(140).saturating_add(body_cost));
                }
                let op_cost = match callee.as_str() {
                    "secp256k1_verify" => 1_300_000,
                    "secp256r1_verify" => 1_850_000,
                    "pubkey_for_exp" => 1_325_700,
                    "point_add" | "g1_add" | "g1_subtract" => {
                        101_094u64.saturating_mul(args.len().max(1) as u64)
                    }
                    "g1_multiply" => 705_500,
                    "g1_negate" => 1_392,
                    "g2_add" | "g2_subtract" => 80_000u64.saturating_mul(args.len().max(1) as u64),
                    "g2_multiply" => 2_100_000,
                    "g2_negate" => 2_164,
                    "g1_map" => 195_000,
                    "g2_map" => 815_000,
                    "bls_pairing_identity" => {
                        let pairs = (args.len() / 2).max(1) as u64;
                        1_800_000u64.saturating_add(pairs.saturating_mul(1_200_000))
                    }
                    "bls_verify" => {
                        let pairs = ((args.len().saturating_sub(1)) / 2).max(1) as u64;
                        1_800_000u64.saturating_add(pairs.saturating_mul(1_200_000))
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
            Expr::Ident(vname) => {
                if let Some(&k) = self
                    .upper_bounds
                    .get(&format!("{vname}.length"))
                    .or_else(|| self.upper_bounds.get(vname))
                {
                    return Ok(k);
                }
                if self.strict_total_mode && self.has_max_cost {
                    return Err(format!(
                        "#[max_cost] on #[total] fn '{fn_name}' requires an explicit upper bound in `requires {{ {vname}.length <= N }}` for loop over '{vname}'"
                    ));
                }
                Ok(1)
            }
            _ => {
                if self.strict_total_mode && self.has_max_cost {
                    return Err(format!(
                        "#[max_cost] on #[total] fn '{fn_name}' cannot bound dynamic loop without a `requires` length ceiling"
                    ));
                }
                Ok(1)
            }
        }
    }
}
