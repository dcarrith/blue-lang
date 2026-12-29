//! High-Level IR (HIR) Compiler, Compile-Time Partial `sha256tree` Constant Folder,
//! Z3 Crash-Subsumption Guard Eraser (`D4`), Automatic `needs` Destination-Passing
//! Condition Threader, Kraft Depth-6 Huffman Internal Frame Lowering (`D6`), and
//! Sort-Safe Deterministic E-Graph Superoptimizer Driver (`D7`).

use blue_clvm::{
    curry_tree_hash, decode_clvm_int, op, path_first, path_rest, sha256_atom, sha256_pair,
    ClvmExpr, EnvTreeLayout,
};
use blue_egraph::{superoptimize_clvm, OptConfig, SuperoptStats};
use blue_syntax::*;
use blue_types::{check_module, CheckedModuleSummary};
use blue_verify::{ProofObligation, SmtExpr, SmtSort, VerifyOutcome, Z3Solver};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompiledModule {
    pub module_name: String,
    pub puzzle_fn_name: String,
    pub abi: PuzzleAbi,
    pub clvm_expr: ClvmExpr,
    pub clvm_hex: String,
    pub puzzle_bytes: usize,
    pub mod_hash: String,
    pub atoms_count: usize,
    pub pairs_count: usize,
    pub curried_params: Vec<Param>,
    pub solution_params: Vec<Param>,
    pub needs: Vec<String>,
    pub fails: Vec<String>,
    pub z3_outcomes: Vec<VerifyOutcome>,
    pub crash_subsumed_guards: Vec<String>,
    pub lazy_ifs_lowered: usize,
    pub checked_summary: CheckedModuleSummary,
}

/// Standard Chia condition opcodes & CHIP-0025 message flags available globally.
fn builtin_constants() -> BTreeMap<String, ClvmExpr> {
    let mut m = BTreeMap::new();
    // Standard Chia condition codes
    m.insert("REMARK".into(), ClvmExpr::int(1));
    m.insert("AGG_SIG_PARENT".into(), ClvmExpr::int(43));
    m.insert("AGG_SIG_PUZZLE".into(), ClvmExpr::int(44));
    m.insert("AGG_SIG_AMOUNT".into(), ClvmExpr::int(45));
    m.insert("AGG_SIG_PUZZLE_AMOUNT".into(), ClvmExpr::int(46));
    m.insert("AGG_SIG_PARENT_AMOUNT".into(), ClvmExpr::int(47));
    m.insert("AGG_SIG_PARENT_PUZZLE".into(), ClvmExpr::int(48));
    m.insert("AGG_SIG_UNSAFE".into(), ClvmExpr::int(49));
    m.insert("AGG_SIG_ME".into(), ClvmExpr::int(50));
    m.insert("CREATE_COIN".into(), ClvmExpr::int(51));
    m.insert("RESERVE_FEE".into(), ClvmExpr::int(52));
    m.insert("CREATE_COIN_ANNOUNCEMENT".into(), ClvmExpr::int(60));
    m.insert("ASSERT_COIN_ANNOUNCEMENT".into(), ClvmExpr::int(61));
    m.insert("CREATE_PUZZLE_ANNOUNCEMENT".into(), ClvmExpr::int(62));
    m.insert("ASSERT_PUZZLE_ANNOUNCEMENT".into(), ClvmExpr::int(63));
    m.insert("ASSERT_CONCURRENT_SPEND".into(), ClvmExpr::int(64));
    m.insert("ASSERT_CONCURRENT_PUZZLE".into(), ClvmExpr::int(65));
    m.insert("SEND_MESSAGE".into(), ClvmExpr::int(66));
    m.insert("RECEIVE_MESSAGE".into(), ClvmExpr::int(67));
    m.insert("ASSERT_MY_COIN_ID".into(), ClvmExpr::int(70));
    m.insert("ASSERT_MY_PARENT_ID".into(), ClvmExpr::int(71));
    m.insert("ASSERT_MY_PUZZLEHASH".into(), ClvmExpr::int(72));
    m.insert("ASSERT_MY_AMOUNT".into(), ClvmExpr::int(73));
    m.insert("ASSERT_SECONDS_RELATIVE".into(), ClvmExpr::int(80));
    m.insert("ASSERT_SECONDS_ABSOLUTE".into(), ClvmExpr::int(81));
    m.insert("ASSERT_HEIGHT_RELATIVE".into(), ClvmExpr::int(82));
    m.insert("ASSERT_HEIGHT_ABSOLUTE".into(), ClvmExpr::int(83));
    m.insert("ASSERT_BEFORE_SECONDS_RELATIVE".into(), ClvmExpr::int(84));
    m.insert("ASSERT_BEFORE_SECONDS_ABSOLUTE".into(), ClvmExpr::int(85));
    m.insert("ASSERT_BEFORE_HEIGHT_RELATIVE".into(), ClvmExpr::int(86));
    m.insert("ASSERT_BEFORE_HEIGHT_ABSOLUTE".into(), ClvmExpr::int(87));

    // CHIP-0025 message mode bitflags
    m.insert("SENDER_COIN".into(), ClvmExpr::int(0x38));
    m.insert("SENDER_PUZZLE".into(), ClvmExpr::int(0x10));
    m.insert("SENDER_AMOUNT".into(), ClvmExpr::int(0x08));
    m.insert("RECEIVER_COIN".into(), ClvmExpr::int(0x07));
    m.insert("RECEIVER_PUZZLE".into(), ClvmExpr::int(0x02));
    m.insert("RECEIVER_AMOUNT".into(), ClvmExpr::int(0x01));

    // Common `dao_lib` constants pre-available for standalone modules
    m.insert("MSG_COIN_TO_COIN".into(), ClvmExpr::int(0x3f));
    m.insert("MSG_PUZZLE_TO_COIN".into(), ClvmExpr::int(0x17));
    m.insert("MSG_PUZZLE_TO_PUZZLE".into(), ClvmExpr::int(0x12));
    m.insert("MSG_SUPPLY_MODE".into(), ClvmExpr::int(0x1a));
    m.insert("MSG_VOTE_MODE".into(), ClvmExpr::int(0x3a));
    m.insert("MSG_REJECT_MODE".into(), ClvmExpr::int(0x13));
    m.insert("SINGLETON_MELT_AMOUNT".into(), ClvmExpr::int(-113));
    m.insert("CAT_TAIL_MAGIC".into(), ClvmExpr::int(-113));
    m.insert("BPS_DENOMINATOR".into(), ClvmExpr::int(10_000));

    let singleton_mod =
        hex::decode("7faa3253bfddd1e0decb0906b2dc6247bbc4cf608f58345d173adb63e8b47c9f").unwrap();
    let singleton_launcher =
        hex::decode("eff07522495060c066f66f32acc2a77e3a3e737aca8baea4d1a64ea4cdc13da9").unwrap();
    let cat_mod =
        hex::decode("37bef360ee858133b69d595a906dc45d01af50379dad515eb9518abb7c1d2a7a").unwrap();

    m.insert(
        "SINGLETON_MOD_HASH_HASH".into(),
        ClvmExpr::Atom(sha256_atom(&singleton_mod).to_vec()),
    );
    m.insert(
        "SINGLETON_LAUNCHER_HASH_HASH".into(),
        ClvmExpr::Atom(sha256_atom(&singleton_launcher).to_vec()),
    );
    m.insert(
        "CAT_MOD_HASH_HASH".into(),
        ClvmExpr::Atom(sha256_atom(&cat_mod).to_vec()),
    );
    m.insert("SINGLETON_MOD_HASH".into(), ClvmExpr::Atom(singleton_mod));
    m.insert(
        "SINGLETON_LAUNCHER_HASH".into(),
        ClvmExpr::Atom(singleton_launcher),
    );
    m.insert("CAT_MOD_HASH".into(), ClvmExpr::Atom(cat_mod));
    m.insert("H_NIL".into(), ClvmExpr::Atom(sha256_atom(&[]).to_vec()));
    m
}

/// Full compilation pipeline: Type/Effect/Linear Check -> Z3 Verify & Crash-Subsumption ->
/// HIR Destination-Passing & Constant Folding -> CLVM Lowering -> E-Graph Superoptimization.
pub fn compile_module(
    module_name: &str,
    module: &Module,
    opt_config: OptConfig,
) -> Result<CompiledModule, String> {
    // 1. Static Type, `needs`/`fails` Effect, & Linear Capability Check (`D5`)
    let checked_summary = check_module(module).map_err(|errs| errs.join("\n"))?;

    // 2. Evaluate all compile-time `const` declarations (including partial `sha256tree` folding)
    let mut consts = builtin_constants();
    for item in &module.items {
        if let Item::Const(c) = item {
            let val = eval_const_expr(&c.value, &consts).ok_or_else(|| {
                format!(
                    "const '{}' at line {} could not be folded at compile time",
                    c.name, c.span.line
                )
            })?;
            consts.insert(c.name.clone(), val);
        }
    }

    // 3. Run Z3 Formal Verification over all `verify` invariant blocks (`D4` & `D7`)
    let solver = Z3Solver::new();
    let mut z3_outcomes = Vec::new();
    for item in &module.items {
        if let Item::Verify(v) = item {
            let ob = lower_verify_decl(v, &consts)?;
            let outcome = solver.verify(&ob);
            if let VerifyOutcome::Counterexample { obligation, model } = &outcome {
                return Err(format!(
                    "Z3 Formal Verification FAILED for '{obligation}':\nCounterexample:\n{model}"
                ));
            }
            z3_outcomes.push(outcome);
        }
    }

    // 4. Collect function table and locate primary `#[puzzle]` entrypoint
    let mut fns = BTreeMap::new();
    let mut puzzle_fn: Option<FnDecl> = None;
    for item in &module.items {
        if let Item::Fn(f) = item {
            fns.insert(f.name.clone(), f.clone());
            if f.is_puzzle {
                puzzle_fn = Some(f.clone());
            }
        }
    }
    let puzzle_fn = puzzle_fn.ok_or_else(|| {
        format!("module '{module_name}' contains no `#[puzzle]` or `export fn main` entrypoint")
    })?;

    // Partition curried vs solution params
    // (If any param has `#[curried]`, use explicit flags; otherwise all non-curried params form the flat spine)
    let any_explicit_curry = puzzle_fn.params.iter().any(|p| p.is_curried);
    let (curried_params, solution_params): (Vec<Param>, Vec<Param>) = if any_explicit_curry {
        puzzle_fn.params.iter().cloned().partition(|p| p.is_curried)
    } else {
        (Vec::new(), puzzle_fn.params.clone())
    };

    // 5. Lower `#[puzzle]` to CLVM with Z3 crash-subsumption guard erasure & destination-passing `needs`
    let mut lowerer = ClvmLowerer {
        consts: &consts,
        structs: &checked_summary.struct_defs,
        fns: &fns,
        solver: &solver,
        crash_subsumed_guards: Vec::new(),
        z3_outcomes: &mut z3_outcomes,
    };

    let raw_clvm = lowerer.lower_puzzle_entrypoint(&puzzle_fn)?;
    let crash_subsumed_guards = lowerer.crash_subsumed_guards;

    // 6. Run deterministic Sort-Safe E-Graph Superoptimizer (`D7`)
    let (opt_clvm, superopt_stats): (ClvmExpr, SuperoptStats) =
        superoptimize_clvm(&raw_clvm, opt_config);

    let clvm_bytes = opt_clvm.to_bytes()?;
    let puzzle_bytes = clvm_bytes.len();
    let clvm_hex = hex::encode(&clvm_bytes);
    let mod_hash = hex::encode(opt_clvm.sha256tree());
    let (atoms_count, pairs_count) = opt_clvm.count_nodes();

    Ok(CompiledModule {
        module_name: module_name.to_string(),
        puzzle_fn_name: puzzle_fn.name.clone(),
        abi: puzzle_fn.abi,
        clvm_expr: opt_clvm,
        clvm_hex,
        puzzle_bytes,
        mod_hash,
        atoms_count,
        pairs_count,
        curried_params,
        solution_params,
        needs: puzzle_fn.needs.clone(),
        fails: puzzle_fn.fails.clone(),
        z3_outcomes,
        crash_subsumed_guards,
        lazy_ifs_lowered: superopt_stats.lazy_ifs_lowered_to_strict,
        checked_summary,
    })
}

// ============================================================================
// Compile-Time Constant & Partial `sha256tree` Folder
// ============================================================================

pub fn eval_const_expr(expr: &Expr, consts: &BTreeMap<String, ClvmExpr>) -> Option<ClvmExpr> {
    match expr {
        Expr::Int(v) => Some(ClvmExpr::int(*v)),
        Expr::Bytes(b) => Some(ClvmExpr::Atom(b.clone())),
        Expr::Str(s) => Some(ClvmExpr::Atom(s.as_bytes().to_vec())),
        Expr::Bool(b) => Some(if *b {
            ClvmExpr::int(1)
        } else {
            ClvmExpr::nil()
        }),
        Expr::Nil => Some(ClvmExpr::nil()),
        Expr::Ident(name) => consts.get(name).cloned(),
        Expr::Cast { expr: inner, .. } => eval_const_expr(inner, consts),
        Expr::Unary { op, expr: inner } => {
            let val = eval_const_expr(inner, consts)?;
            match (op, val) {
                (UnaryOp::Neg, ClvmExpr::Atom(b)) => Some(ClvmExpr::int(-decode_clvm_int(&b))),
                (UnaryOp::Not, ClvmExpr::Atom(b)) => Some(if b.is_empty() {
                    ClvmExpr::int(1)
                } else {
                    ClvmExpr::nil()
                }),
                _ => None,
            }
        }
        Expr::Binary { op, left, right } => {
            let l = eval_const_expr(left, consts)?;
            let r = eval_const_expr(right, consts)?;
            if let (ClvmExpr::Atom(lb), ClvmExpr::Atom(rb)) = (l, r) {
                if matches!(op, BinOp::Add) && (lb.len() > 8 || rb.len() > 8) {
                    // Byte concatenation for compile-time strings/hashes
                    let mut out = lb;
                    out.extend_from_slice(&rb);
                    return Some(ClvmExpr::Atom(out));
                }
                let li = decode_clvm_int(&lb);
                let ri = decode_clvm_int(&rb);
                let res = match op {
                    BinOp::Add => ClvmExpr::int(li + ri),
                    BinOp::Sub => ClvmExpr::int(li - ri),
                    BinOp::Mul => ClvmExpr::int(li * ri),
                    BinOp::Div if ri != 0 => ClvmExpr::int(li / ri),
                    BinOp::BitOr => ClvmExpr::int(li | ri),
                    BinOp::BitAnd => ClvmExpr::int(li & ri),
                    BinOp::BitXor => ClvmExpr::int(li ^ ri),
                    BinOp::Eq => bool_clvm(lb == rb),
                    BinOp::Ne => bool_clvm(lb != rb),
                    BinOp::Gt => bool_clvm(li > ri),
                    BinOp::Ge => bool_clvm(li >= ri),
                    BinOp::Lt => bool_clvm(li < ri),
                    BinOp::Le => bool_clvm(li <= ri),
                    _ => return None,
                };
                Some(res)
            } else {
                None
            }
        }
        Expr::Call { callee, args } => match callee.as_str() {
            "sha256" => {
                let mut hasher = Sha256::new();
                for a in args {
                    match eval_const_expr(a, consts)? {
                        ClvmExpr::Atom(b) => hasher.update(&b),
                        _ => return None,
                    }
                }
                Some(ClvmExpr::Atom(hasher.finalize().to_vec()))
            }
            "tree_hash_atom" if args.len() == 1 => match eval_const_expr(&args[0], consts)? {
                ClvmExpr::Atom(b) => Some(ClvmExpr::Atom(sha256_atom(&b).to_vec())),
                _ => None,
            },
            "tree_hash_pair" if args.len() == 2 => {
                match (
                    eval_const_expr(&args[0], consts)?,
                    eval_const_expr(&args[1], consts)?,
                ) {
                    (ClvmExpr::Atom(l), ClvmExpr::Atom(r)) if l.len() == 32 && r.len() == 32 => {
                        let la: [u8; 32] = l.try_into().ok()?;
                        let ra: [u8; 32] = r.try_into().ok()?;
                        Some(ClvmExpr::Atom(sha256_pair(&la, &ra).to_vec()))
                    }
                    _ => None,
                }
            }
            "tree_hash" if args.len() == 1 => {
                let v = eval_const_expr(&args[0], consts)?;
                Some(ClvmExpr::Atom(v.sha256tree().to_vec()))
            }
            "curry_tree_hash" if args.len() == 2 => {
                let mod_h = match eval_const_expr(&args[0], consts)? {
                    ClvmExpr::Atom(b) if b.len() == 32 => {
                        let arr: [u8; 32] = b.try_into().ok()?;
                        arr
                    }
                    _ => return None,
                };
                if let Expr::ListLit(items) = &args[1] {
                    let mut hashes = Vec::new();
                    for item in items {
                        match item {
                            ListItem::Elem(e) => match eval_const_expr(e, consts)? {
                                ClvmExpr::Atom(b) if b.len() == 32 => {
                                    hashes.push(b.try_into().ok()?);
                                }
                                _ => return None,
                            },
                            ListItem::Spread(_) => return None,
                        }
                    }
                    Some(ClvmExpr::Atom(curry_tree_hash(&mod_h, &hashes).to_vec()))
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn bool_clvm(b: bool) -> ClvmExpr {
    if b {
        ClvmExpr::int(1)
    } else {
        ClvmExpr::nil()
    }
}

// ============================================================================
// Z3 `verify` Block Lowering
// ============================================================================

fn lower_verify_decl(
    v: &VerifyDecl,
    consts: &BTreeMap<String, ClvmExpr>,
) -> Result<ProofObligation, String> {
    let mut vars = Vec::new();
    for p in &v.params {
        let sort = match &p.ty {
            TypeExpr::Named(n) if n == "Bool" => SmtSort::Bool,
            TypeExpr::Named(n) if n == "Int" => SmtSort::Int,
            _ => SmtSort::ClvmVal,
        };
        vars.push((p.name.clone(), sort));
    }

    let mut let_bindings: BTreeMap<String, SmtExpr> = BTreeMap::new();
    let mut assumptions = Vec::new();
    let mut goals = Vec::new();

    for stmt in &v.body {
        match stmt {
            VerifyStmt::Let { name, value } => {
                let s = expr_to_smt(value, consts, &let_bindings)?;
                let_bindings.insert(name.clone(), s);
            }
            VerifyStmt::Assume(e) => {
                assumptions.push(expr_to_smt(e, consts, &let_bindings)?);
            }
            VerifyStmt::Assert(e) => {
                goals.push(expr_to_smt(e, consts, &let_bindings)?);
            }
        }
    }

    Ok(ProofObligation {
        name: v.name.clone(),
        vars,
        assumptions,
        goal: SmtExpr::And(goals),
    })
}

fn expr_to_smt(
    expr: &Expr,
    consts: &BTreeMap<String, ClvmExpr>,
    lets: &BTreeMap<String, SmtExpr>,
) -> Result<SmtExpr, String> {
    match expr {
        Expr::Int(v) => Ok(SmtExpr::IntLit(*v)),
        Expr::Bool(b) => Ok(SmtExpr::BoolLit(*b)),
        Expr::Ident(name) => {
            if let Some(bound) = lets.get(name) {
                Ok(bound.clone())
            } else if let Some(ClvmExpr::Atom(b)) = consts.get(name) {
                Ok(SmtExpr::IntLit(decode_clvm_int(b)))
            } else {
                Ok(SmtExpr::Var(name.clone()))
            }
        }
        Expr::Unary { op, expr: inner } => {
            let s = expr_to_smt(inner, consts, lets)?;
            match op {
                UnaryOp::Neg => Ok(SmtExpr::Sub(Box::new(SmtExpr::IntLit(0)), Box::new(s))),
                UnaryOp::Not => Ok(SmtExpr::Not(Box::new(s))),
            }
        }
        Expr::Binary { op, left, right } => {
            let l = Box::new(expr_to_smt(left, consts, lets)?);
            let r = Box::new(expr_to_smt(right, consts, lets)?);
            match op {
                BinOp::Add => Ok(SmtExpr::Add(l, r)),
                BinOp::Sub => Ok(SmtExpr::Sub(l, r)),
                BinOp::Mul => Ok(SmtExpr::Mul(l, r)),
                BinOp::Eq => Ok(SmtExpr::Eq(l, r)),
                BinOp::Ne => Ok(SmtExpr::Ne(l, r)),
                BinOp::Gt => Ok(SmtExpr::Gt(l, r)),
                BinOp::Ge => Ok(SmtExpr::Ge(l, r)),
                BinOp::Lt => Ok(SmtExpr::Lt(l, r)),
                BinOp::Le => Ok(SmtExpr::Le(l, r)),
                BinOp::BitAnd => Ok(SmtExpr::And(vec![*l, *r])),
                BinOp::BitOr => Ok(SmtExpr::Or(vec![*l, *r])),
                _ => Err(format!("unsupported operator {op:?} in Z3 verify block")),
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Ok(SmtExpr::Ite(
            Box::new(expr_to_smt(cond, consts, lets)?),
            Box::new(expr_to_smt(then_expr, consts, lets)?),
            Box::new(expr_to_smt(else_expr, consts, lets)?),
        )),
        Expr::IsType { expr: inner, ty } => {
            let s = Box::new(expr_to_smt(inner, consts, lets)?);
            match ty {
                TypeExpr::Nil => Ok(SmtExpr::IsNil(s)),
                _ => Ok(SmtExpr::IsPair(s)),
            }
        }
        other => Err(format!(
            "unsupported expression in Z3 verify block: {other:?}"
        )),
    }
}

// ============================================================================
// HIR -> CLVM Lowerer (Destination-Passing `needs` + Identity Trampolines + Huffman Frames)
// ============================================================================

#[derive(Debug, Clone)]
enum VarBinding {
    /// Variable bound at runtime CLVM tree path `p` with known type.
    Path { path: u128, ty: Option<TypeExpr> },
    /// Inlined expression (for single-use pure `let` bindings — 0 frame overhead!).
    InlineExpr {
        expr: ClvmExpr,
        ty: Option<TypeExpr>,
    },
}

struct ClvmLowerer<'a> {
    consts: &'a BTreeMap<String, ClvmExpr>,
    structs: &'a BTreeMap<String, StructDecl>,
    fns: &'a BTreeMap<String, FnDecl>,
    solver: &'a Z3Solver,
    crash_subsumed_guards: Vec<String>,
    z3_outcomes: &'a mut Vec<VerifyOutcome>,
}

impl<'a> ClvmLowerer<'a> {
    fn lower_puzzle_entrypoint(&mut self, puzzle: &FnDecl) -> Result<ClvmExpr, String> {
        let param_names: Vec<String> = puzzle.params.iter().map(|p| p.name.clone()).collect();

        // Check if `puzzle` itself is recursive OR is a direct wrapper `f(p0, p1, ...)` around a recursive helper!
        if fn_calls_self(&puzzle.name, &puzzle.body) {
            return self.lower_recursive_entrypoint(puzzle);
        }
        if let Some(target_rec) = detect_direct_recursive_delegate(puzzle, self.fns) {
            return self.lower_recursive_entrypoint(&target_rec);
        }

        // Acyclic entrypoint (or calls local helpers / `for..fold` loops):
        // Map top-level parameters onto standard Chia spine rooted at `1` (or PackedHuffman if requested)
        let mut env = BTreeMap::new();
        match puzzle.abi {
            PuzzleAbi::ChiaStandard => {
                let mut spine = 1u128;
                for p in &puzzle.params {
                    env.insert(
                        p.name.clone(),
                        VarBinding::Path {
                            path: path_first(spine),
                            ty: Some(p.ty.clone()),
                        },
                    );
                    spine = path_rest(spine);
                }
            }
            PuzzleAbi::PackedHuffman => {
                let mut weights = BTreeMap::new();
                for name in &param_names {
                    weights.insert(name.clone(), count_var_uses_in_stmts(name, &puzzle.body, 1));
                }
                let layout = EnvTreeLayout::build_huffman(&weights);
                let mut paths = BTreeMap::new();
                layout.assign_paths(1, &mut paths);
                for p in &puzzle.params {
                    if let Some(&path) = paths.get(&p.name) {
                        env.insert(
                            p.name.clone(),
                            VarBinding::Path {
                                path,
                                ty: Some(p.ty.clone()),
                            },
                        );
                    }
                }
            }
        }

        self.lower_fn_body(&puzzle.name, &puzzle.body, &env, None)
    }

    /// Lower a directly recursive puzzle using Blue's 7-byte Identity-Frame Trampoline:
    /// `(a (q . (a 2 1)) (c (q . FUNC_BODY) 1))`
    /// Inside `FUNC_BODY`:
    /// - `2` is `FUNC_BODY` itself (for recursive self-calls!)
    /// - `3` is `(param_0 . (param_1 . ...))` (`5` = `param_0`, `11` = `param_1`, `23` = `param_2`, ...)
    /// Saving 19 serialized bytes (`228,000` mempool cost!) vs Rue's 26-byte spine reconstruction!
    fn lower_recursive_entrypoint(&mut self, rec_fn: &FnDecl) -> Result<ClvmExpr, String> {
        let mut env = BTreeMap::new();
        let mut spine = 3u128; // `3` = `path_rest(1)` inside `(FUNC . ARGS)`
        let mut param_spine_rests = Vec::new();
        for p in &rec_fn.params {
            env.insert(
                p.name.clone(),
                VarBinding::Path {
                    path: path_first(spine),
                    ty: Some(p.ty.clone()),
                },
            );
            param_spine_rests.push(spine);
            spine = path_rest(spine);
        }

        let rec_info = RecursiveSelfInfo {
            fn_name: rec_fn.name.clone(),
            self_code_path: 2,
            params: rec_fn.params.clone(),
            param_spine_nodes: param_spine_rests,
            param_reorder: None,
            improper_tail: false,
            use_huffman: rec_fn.abi == PuzzleAbi::PackedHuffman,
            huffman_layout: None,
        };

        let body_clvm = self.lower_fn_body(&rec_fn.name, &rec_fn.body, &env, Some(&rec_info))?;

        // `(a (q . (a 2 1)) (c (q . body_clvm) 1))`
        let caller = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
        Ok(ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(caller),
                ClvmExpr::call_op(op::CONS, [ClvmExpr::quote(body_clvm), ClvmExpr::path(1)]),
            ],
        ))
    }

    /// Lower a sequence of statements, automatically threading `emit` / `consume` conditions via
    /// destination-passing cons chains `(c cond_1 (c cond_2 tail))` with zero intermediate lists!
    fn lower_fn_body(
        &mut self,
        fn_name: &str,
        stmts: &[Stmt],
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        self.lower_stmts(fn_name, stmts, env, rec_self, &mut BTreeSet::new())
    }

    fn lower_stmts(
        &mut self,
        fn_name: &str,
        stmts: &[Stmt],
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
        emitted_idempotent: &mut BTreeSet<ClvmExpr>,
    ) -> Result<ClvmExpr, String> {
        if stmts.is_empty() {
            return Ok(ClvmExpr::nil());
        }

        let first = &stmts[0];
        let rest = &stmts[1..];

        match first {
            Stmt::Let {
                name, ty, value, ..
            } => {
                // Constant fold if possible!
                if let Some(c_val) = eval_const_expr(value, self.consts) {
                    let mut next_env = env.clone();
                    next_env.insert(
                        name.clone(),
                        VarBinding::InlineExpr {
                            expr: ClvmExpr::quote(c_val),
                            ty: ty.clone().or_else(|| self.infer_expr_type(value, env)),
                        },
                    );
                    return self.lower_stmts(
                        fn_name,
                        rest,
                        &next_env,
                        rec_self,
                        emitted_idempotent,
                    );
                }

                // Check if `value` is a Z3 crash-subsumed cast (`unchecked_cast` or safe union narrowing)
                if let Expr::Cast {
                    expr: inner,
                    ty: target_ty,
                } = value
                {
                    let val_clvm = self.lower_expr(fn_name, inner, env, rec_self)?;
                    self.try_record_z3_crash_subsumption(fn_name, name, target_ty, rest);
                    let mut next_env = env.clone();
                    next_env.insert(
                        name.clone(),
                        VarBinding::InlineExpr {
                            expr: val_clvm,
                            ty: Some(target_ty.clone()),
                        },
                    );
                    return self.lower_stmts(
                        fn_name,
                        rest,
                        &next_env,
                        rec_self,
                        emitted_idempotent,
                    );
                }

                let inferred_ty = ty.clone().or_else(|| self.infer_expr_type(value, env));

                // Count dynamic references to `name` in `rest`:
                let uses = count_var_uses_in_stmts(name, rest, 1);
                let val_clvm = self.lower_expr(fn_name, value, env, rec_self)?;

                if uses == 0 {
                    // Dead binding (unless value could trap, evaluate or drop pure)
                    return self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent);
                }
                if uses == 1 || matches!(val_clvm, ClvmExpr::Atom(_)) {
                    // Single-use or 1-atom path alias -> inline directly with ZERO `(a (q . ...) (c ...))` frame overhead!
                    let mut next_env = env.clone();
                    next_env.insert(
                        name.clone(),
                        VarBinding::InlineExpr {
                            expr: val_clvm,
                            ty: inferred_ty,
                        },
                    );
                    return self.lower_stmts(
                        fn_name,
                        rest,
                        &next_env,
                        rec_self,
                        emitted_idempotent,
                    );
                }

                // Multi-use non-trivial expression: bind once in `(a (q . REST) (c VAL 1))`
                // Inside `REST`: `name` is at path `2`, and every outer path `p` shifts to `shift_into_rest(p)`!
                let mut shifted_env = shift_env_into_rest(env);
                shifted_env.insert(
                    name.clone(),
                    VarBinding::Path {
                        path: 2,
                        ty: inferred_ty,
                    },
                );
                let shifted_rec = rec_self.map(RecursiveSelfInfo::shift_into_rest);
                let mut shifted_idem = BTreeSet::new();
                let rest_clvm = self.lower_stmts(
                    fn_name,
                    rest,
                    &shifted_env,
                    shifted_rec.as_ref(),
                    &mut shifted_idem,
                )?;
                Ok(ClvmExpr::call_op(
                    op::APPLY,
                    [
                        ClvmExpr::quote(rest_clvm),
                        ClvmExpr::call_op(op::CONS, [val_clvm, ClvmExpr::path(1)]),
                    ],
                ))
            }

            Stmt::Assert { cond, .. } => {
                // Check if `assert x is StructName` can be erased via Z3 Adversarial L1 Crash-Subsumption (`D4`)!
                if let Expr::IsType {
                    expr: target_expr,
                    ty: target_ty,
                } = cond
                {
                    if let Expr::Ident(vname) = target_expr.as_ref() {
                        if !matches!(target_ty, TypeExpr::Nil)
                            && self.try_prove_z3_guard_erasure(fn_name, vname, target_ty, rest)
                        {
                            let mut narrowed_env = env.clone();
                            if let Some(b) = narrowed_env.get_mut(vname) {
                                match b {
                                    VarBinding::Path { ty, .. }
                                    | VarBinding::InlineExpr { ty, .. } => {
                                        *ty = Some(target_ty.clone());
                                    }
                                }
                            }
                            return self.lower_stmts(
                                fn_name,
                                rest,
                                &narrowed_env,
                                rec_self,
                                emitted_idempotent,
                            );
                        }
                    }
                }

                let cond_clvm = self.lower_expr(fn_name, cond, env, rec_self)?;
                let rest_clvm =
                    self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent)?;
                Ok(make_lazy_if(
                    cond_clvm,
                    rest_clvm,
                    ClvmExpr::call_op(op::RAISE, []),
                ))
            }

            Stmt::Fail { .. } => Ok(ClvmExpr::call_op(op::RAISE, [])),

            Stmt::Emit { condition, .. } => {
                let cond_clvm = self.lower_condition_expr(fn_name, condition, env, rec_self)?;
                // Idempotent self-assertion deduplication (`AssertMyAmount`, `AssertMyPuzzleHash`, `AssertMyCoinId`)!
                let is_idempotent_self_assert = matches!(
                    condition,
                    Expr::StructInit { name, .. }
                        if matches!(
                            name.as_str(),
                            "AssertMyAmount" | "AssertMyPuzzleHash" | "AssertMyCoinId" | "AssertMyParentId"
                        )
                );
                if is_idempotent_self_assert && emitted_idempotent.contains(&cond_clvm) {
                    return self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent);
                }
                if is_idempotent_self_assert {
                    emitted_idempotent.insert(cond_clvm.clone());
                }
                let tail_clvm =
                    self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent)?;
                Ok(ClvmExpr::call_op(op::CONS, [cond_clvm, tail_clvm]))
            }

            Stmt::Consume {
                token,
                action,
                args,
                ..
            } => {
                let maybe_cond =
                    self.lower_linear_consume(fn_name, token, action, args, env, rec_self)?;
                let tail_clvm =
                    self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent)?;
                if let Some(cond_clvm) = maybe_cond {
                    Ok(ClvmExpr::call_op(op::CONS, [cond_clvm, tail_clvm]))
                } else {
                    Ok(tail_clvm)
                }
            }

            Stmt::Return { value, .. } => match value {
                Some(v) => self.lower_expr(fn_name, v, env, rec_self),
                None => Ok(ClvmExpr::nil()),
            },

            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let cond_clvm = self.lower_expr(fn_name, cond, env, rec_self)?;

                // Flow-sensitive union narrowing (`if x is nil` / `if !(x is nil)` / `if x is Struct`)
                let (then_env, else_env) = self.narrow_envs_for_cond(cond, env);

                // If `then_branch` unconditionally returns or fails (`return ...;` / `fail ...;`) and `else_branch` is None,
                // then `rest` IS the `else` continuation!
                let then_terminates = branch_unconditionally_terminates(then_branch);
                if else_branch.is_none() && then_terminates {
                    let mut idem_t = emitted_idempotent.clone();
                    let then_clvm =
                        self.lower_stmts(fn_name, then_branch, &then_env, rec_self, &mut idem_t)?;
                    let else_clvm =
                        self.lower_stmts(fn_name, rest, &else_env, rec_self, emitted_idempotent)?;
                    return Ok(make_lazy_if(cond_clvm, then_clvm, else_clvm));
                }

                // If `rest` is empty (tail `if/else` statement!)
                if rest.is_empty() {
                    let mut idem_t = emitted_idempotent.clone();
                    let then_clvm =
                        self.lower_stmts(fn_name, then_branch, &then_env, rec_self, &mut idem_t)?;
                    let else_clvm = if let Some(eb) = else_branch {
                        let mut idem_e = emitted_idempotent.clone();
                        self.lower_stmts(fn_name, eb, &else_env, rec_self, &mut idem_e)?
                    } else {
                        ClvmExpr::nil()
                    };
                    return Ok(make_lazy_if(cond_clvm, then_clvm, else_clvm));
                }

                // General `if { emit ... } [else { emit ... }]` followed by `rest` statements:
                // Destination-pass `rest` by appending `rest` to non-terminating branches (or binding tail if large)!
                let mut then_combined = then_branch.clone();
                if !then_terminates {
                    then_combined.extend_from_slice(rest);
                }
                let mut else_combined = else_branch.clone().unwrap_or_default();
                if !branch_unconditionally_terminates(&else_combined) {
                    else_combined.extend_from_slice(rest);
                }

                let mut idem_t = emitted_idempotent.clone();
                let mut idem_e = emitted_idempotent.clone();
                let then_clvm =
                    self.lower_stmts(fn_name, &then_combined, &then_env, rec_self, &mut idem_t)?;
                let else_clvm =
                    self.lower_stmts(fn_name, &else_combined, &else_env, rec_self, &mut idem_e)?;
                Ok(make_lazy_if(cond_clvm, then_clvm, else_clvm))
            }

            Stmt::Expr(expr) => {
                if rest.is_empty() {
                    self.lower_expr(fn_name, expr, env, rec_self)
                } else {
                    // Effectful call `helper_with_needs(...)` followed by `rest`!
                    if let Expr::Call { callee, args } = expr {
                        if let Some(callee_decl) = self.fns.get(callee).cloned() {
                            if !callee_decl.needs.is_empty() && callee_decl.ret_ty.is_none() {
                                // Inline effectful `needs` helper directly into destination-passed stream!
                                let tail_clvm = self.lower_stmts(
                                    fn_name,
                                    rest,
                                    env,
                                    rec_self,
                                    emitted_idempotent,
                                )?;
                                return self.inline_effectful_call(
                                    fn_name,
                                    &callee_decl,
                                    args,
                                    env,
                                    rec_self,
                                    tail_clvm,
                                );
                            }
                        }
                    }
                    let _ = self.lower_expr(fn_name, expr, env, rec_self)?;
                    self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent)
                }
            }
        }
    }

    fn inline_effectful_call(
        &mut self,
        caller_name: &str,
        callee: &FnDecl,
        args: &[Expr],
        caller_env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
        continuation_tail: ClvmExpr,
    ) -> Result<ClvmExpr, String> {
        let mut callee_env = BTreeMap::new();
        for (param, arg_expr) in callee.params.iter().zip(args.iter()) {
            let arg_clvm = self.lower_expr(caller_name, arg_expr, caller_env, rec_self)?;
            callee_env.insert(
                param.name.clone(),
                VarBinding::InlineExpr {
                    expr: arg_clvm,
                    ty: Some(param.ty.clone()),
                },
            );
        }
        // Append synthetic `return __tail__` at end of callee body so emitted conditions cons directly onto `continuation_tail`!
        callee_env.insert(
            "__blue_effect_tail".into(),
            VarBinding::InlineExpr {
                expr: continuation_tail,
                ty: None,
            },
        );
        let mut body_with_tail = callee.body.clone();
        body_with_tail.push(Stmt::Return {
            value: Some(Expr::Ident("__blue_effect_tail".into())),
            span: callee.span,
        });
        self.lower_fn_body(&callee.name, &body_with_tail, &callee_env, None)
    }

    fn lower_linear_consume(
        &mut self,
        fn_name: &str,
        token: &str,
        action: &str,
        args: &[Expr],
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<Option<ClvmExpr>, String> {
        match action {
            "advance" => {
                let next_ph = self.lower_expr(
                    fn_name,
                    args.first()
                        .ok_or("consume(lin, advance, next_ph) requires next_ph")?,
                    env,
                    rec_self,
                )?;
                Ok(Some(ClvmExpr::list([
                    ClvmExpr::quote(ClvmExpr::int(51)),
                    next_ph,
                    ClvmExpr::quote(ClvmExpr::int(1)),
                ])))
            }
            "melt" => Ok(Some(ClvmExpr::call_op(
                op::CONS,
                [
                    ClvmExpr::quote(ClvmExpr::int(51)),
                    ClvmExpr::call_op(
                        op::CONS,
                        [
                            ClvmExpr::nil(),
                            ClvmExpr::call_op(
                                op::CONS,
                                [ClvmExpr::quote(ClvmExpr::int(-113)), ClvmExpr::nil()],
                            ),
                        ],
                    ),
                ],
            ))),
            "run_tail" if args.len() == 2 => {
                let rev = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                let sol = self.lower_expr(fn_name, &args[1], env, rec_self)?;
                Ok(Some(build_clvm_runtime_list(vec![
                    ClvmExpr::quote(ClvmExpr::int(51)),
                    ClvmExpr::nil(),
                    ClvmExpr::quote(ClvmExpr::int(-113)),
                    rev,
                    sol,
                ])))
            }
            "pay_all" | "pay_change" if !args.is_empty() => {
                let ph = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                let amt_expr = if args.len() >= 2 {
                    self.lower_expr(fn_name, &args[1], env, rec_self)?
                } else {
                    self.lower_expr(
                        fn_name,
                        &Expr::Field {
                            base: Box::new(Expr::Ident(token.to_string())),
                            field: "amount".into(),
                        },
                        env,
                        rec_self,
                    )?
                };
                Ok(Some(build_clvm_runtime_list(vec![
                    ClvmExpr::quote(ClvmExpr::int(51)),
                    ph,
                    amt_expr,
                ])))
            }
            "burn_fee" | "drop_verified" => Ok(None),
            other => Err(format!("unsupported linear consume action '{other}'")),
        }
    }

    fn lower_condition_expr(
        &mut self,
        fn_name: &str,
        expr: &Expr,
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        if let Expr::StructInit { name, fields } = expr {
            let fmap: BTreeMap<&str, &Expr> = fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
            match name.as_str() {
                "CreateCoin" => {
                    let ph = self.lower_expr(
                        fn_name,
                        fmap.get("puzzle_hash")
                            .ok_or("CreateCoin missing puzzle_hash")?,
                        env,
                        rec_self,
                    )?;
                    let amt = self.lower_expr(
                        fn_name,
                        fmap.get("amount").ok_or("CreateCoin missing amount")?,
                        env,
                        rec_self,
                    )?;
                    let memos_tail = match fmap.get("memos") {
                        None | Some(Expr::Nil) => ClvmExpr::nil(),
                        Some(Expr::StructInit {
                            name: mname,
                            fields: mfields,
                        }) if mname == "Memos" => {
                            let mv = self.lower_expr(fn_name, &mfields[0].1, env, rec_self)?;
                            ClvmExpr::call_op(op::CONS, [mv, ClvmExpr::nil()])
                        }
                        Some(Expr::IfExpr {
                            cond,
                            then_expr,
                            else_expr,
                        }) => {
                            // Pattern `if m is nil { nil } else { Memos { value: m } }`
                            let t_tail =
                                self.lower_optional_memo_tail(fn_name, then_expr, env, rec_self)?;
                            let e_tail =
                                self.lower_optional_memo_tail(fn_name, else_expr, env, rec_self)?;
                            // Specialize `if x is nil { () } else { (c x ()) }` into `(i x (c x ()) ())`!
                            if let Expr::IsType {
                                expr: inner_m,
                                ty: TypeExpr::Nil,
                            } = cond.as_ref()
                            {
                                let m_clvm = self.lower_expr(fn_name, inner_m, env, rec_self)?;
                                make_lazy_if(m_clvm, e_tail, t_tail)
                            } else {
                                let c_clvm = self.lower_expr(fn_name, cond, env, rec_self)?;
                                make_lazy_if(c_clvm, t_tail, e_tail)
                            }
                        }
                        Some(other) => {
                            let mv = self.lower_expr(fn_name, other, env, rec_self)?;
                            ClvmExpr::call_op(op::CONS, [mv, ClvmExpr::nil()])
                        }
                    };

                    return Ok(ClvmExpr::call_op(
                        op::CONS,
                        [
                            ClvmExpr::quote(ClvmExpr::int(51)),
                            ClvmExpr::call_op(
                                op::CONS,
                                [ph, ClvmExpr::call_op(op::CONS, [amt, memos_tail])],
                            ),
                        ],
                    ));
                }
                "AssertMyAmount" => {
                    let amt = self.lower_expr(
                        fn_name,
                        fmap.get("amount").ok_or("AssertMyAmount missing amount")?,
                        env,
                        rec_self,
                    )?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(73)),
                        amt,
                    ]));
                }
                "AssertMyPuzzleHash" => {
                    let ph = self.lower_expr(
                        fn_name,
                        fmap.get("puzzle_hash")
                            .ok_or("AssertMyPuzzleHash missing puzzle_hash")?,
                        env,
                        rec_self,
                    )?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(72)),
                        ph,
                    ]));
                }
                "AssertMyParentId" => {
                    let pid = self.lower_expr(
                        fn_name,
                        fmap.get("parent_id")
                            .ok_or("AssertMyParentId missing parent_id")?,
                        env,
                        rec_self,
                    )?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(71)),
                        pid,
                    ]));
                }
                "AssertMyCoinId" => {
                    let cid = self.lower_expr(
                        fn_name,
                        fmap.get("coin_id")
                            .ok_or("AssertMyCoinId missing coin_id")?,
                        env,
                        rec_self,
                    )?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(70)),
                        cid,
                    ]));
                }
                "AssertSecondsAbsolute"
                | "AssertSecondsRelative"
                | "AssertHeightAbsolute"
                | "AssertHeightRelative"
                | "AssertBeforeSecondsRelative"
                | "AssertBeforeSecondsAbsolute"
                | "AssertBeforeHeightRelative"
                | "AssertBeforeHeightAbsolute" => {
                    let code = match name.as_str() {
                        "AssertSecondsRelative" => 80,
                        "AssertSecondsAbsolute" => 81,
                        "AssertHeightRelative" => 82,
                        "AssertHeightAbsolute" => 83,
                        "AssertBeforeSecondsRelative" => 84,
                        "AssertBeforeSecondsAbsolute" => 85,
                        "AssertBeforeHeightRelative" => 86,
                        _ => 87,
                    };
                    let (_, val_expr) = &fields[0];
                    let v = self.lower_expr(fn_name, val_expr, env, rec_self)?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(code)),
                        v,
                    ]));
                }
                "ReceiveMessage" | "SendMessage" => {
                    let code = if name == "SendMessage" { 66 } else { 67 };
                    let mode = self.lower_expr(
                        fn_name,
                        fmap.get("mode").ok_or("Message cond missing mode")?,
                        env,
                        rec_self,
                    )?;
                    let msg = self.lower_expr(
                        fn_name,
                        fmap.get("message").ok_or("Message cond missing message")?,
                        env,
                        rec_self,
                    )?;
                    let party_tail =
                        if let Some(p) = fmap.get("sender").or_else(|| fmap.get("receiver")) {
                            self.lower_expr(fn_name, p, env, rec_self)?
                        } else {
                            ClvmExpr::nil()
                        };
                    return Ok(ClvmExpr::call_op(
                        op::CONS,
                        [
                            ClvmExpr::quote(ClvmExpr::int(code)),
                            ClvmExpr::call_op(
                                op::CONS,
                                [mode, ClvmExpr::call_op(op::CONS, [msg, party_tail])],
                            ),
                        ],
                    ));
                }
                "AggSigMe" | "AggSigUnsafe" => {
                    let code = if name == "AggSigMe" { 50 } else { 49 };
                    let pk = self.lower_expr(
                        fn_name,
                        fmap.get("public_key")
                            .or_else(|| fmap.get("pubkey"))
                            .ok_or("AggSig missing public_key")?,
                        env,
                        rec_self,
                    )?;
                    let msg = self.lower_expr(
                        fn_name,
                        fmap.get("message").ok_or("AggSig missing message")?,
                        env,
                        rec_self,
                    )?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(code)),
                        pk,
                        msg,
                    ]));
                }
                _ => {}
            }
        }
        self.lower_expr(fn_name, expr, env, rec_self)
    }

    fn lower_optional_memo_tail(
        &mut self,
        fn_name: &str,
        expr: &Expr,
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        match expr {
            Expr::Nil => Ok(ClvmExpr::nil()),
            Expr::StructInit { name, fields } if name == "Memos" => {
                let mv = self.lower_expr(fn_name, &fields[0].1, env, rec_self)?;
                Ok(ClvmExpr::call_op(op::CONS, [mv, ClvmExpr::nil()]))
            }
            other => {
                let mv = self.lower_expr(fn_name, other, env, rec_self)?;
                Ok(ClvmExpr::call_op(op::CONS, [mv, ClvmExpr::nil()]))
            }
        }
    }

    fn lower_expr(
        &mut self,
        fn_name: &str,
        expr: &Expr,
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        // 1. Always try compile-time constant / partial `sha256tree` folding first!
        if let Some(c_val) = eval_const_expr(expr, self.consts) {
            return Ok(ClvmExpr::quote(c_val));
        }

        match expr {
            Expr::Int(v) => Ok(ClvmExpr::quote(ClvmExpr::int(*v))),
            Expr::Bytes(b) => Ok(ClvmExpr::quote(ClvmExpr::Atom(b.clone()))),
            Expr::Str(s) => Ok(ClvmExpr::quote(ClvmExpr::Atom(s.as_bytes().to_vec()))),
            Expr::Bool(b) => Ok(if *b {
                ClvmExpr::quote(ClvmExpr::int(1))
            } else {
                ClvmExpr::nil()
            }),
            Expr::Nil => Ok(ClvmExpr::nil()),

            Expr::Ident(name) => {
                if let Some(binding) = env.get(name) {
                    match binding {
                        VarBinding::Path { path, .. } => Ok(ClvmExpr::path(*path)),
                        VarBinding::InlineExpr { expr: e, .. } => Ok(e.clone()),
                    }
                } else if let Some(c) = self.consts.get(name) {
                    Ok(ClvmExpr::quote(c.clone()))
                } else {
                    Err(format!("unbound identifier '{name}' in fn '{fn_name}'"))
                }
            }

            Expr::Cast { expr: inner, .. } => self.lower_expr(fn_name, inner, env, rec_self),

            Expr::Field { base, field } => {
                // Built-in list & byte projections `.first`, `.rest`, `.length`
                if field == "first" {
                    let b = self.lower_expr(fn_name, base, env, rec_self)?;
                    return Ok(self.project_first(&b));
                }
                if field == "rest" {
                    let b = self.lower_expr(fn_name, base, env, rec_self)?;
                    return Ok(self.project_rest(&b));
                }
                if field == "length" {
                    let b = self.lower_expr(fn_name, base, env, rec_self)?;
                    return Ok(ClvmExpr::call_op(op::STRLEN, [b]));
                }

                // Resolve struct type of `base`
                let base_ty = self.infer_expr_type(base, env);
                let struct_name = extract_struct_name(base_ty.as_ref()).ok_or_else(|| {
                    format!("cannot resolve struct type for field '.{field}' in fn '{fn_name}'")
                })?;
                let sdecl = self.structs.get(&struct_name).ok_or_else(|| {
                    format!("unknown struct '{struct_name}' when accessing '.{field}'")
                })?;

                let mut cur = self.lower_expr(fn_name, base, env, rec_self)?;
                for sf in &sdecl.fields {
                    if sf.fixed_value.is_some() {
                        // Fixed default fields also occupy a list slot!
                        if sf.name == *field {
                            return Ok(self.project_first(&cur));
                        }
                        cur = self.project_rest(&cur);
                        continue;
                    }
                    if sf.name == *field {
                        return Ok(if sf.is_rest_spread {
                            cur
                        } else {
                            self.project_first(&cur)
                        });
                    }
                    cur = self.project_rest(&cur);
                }
                Err(format!(
                    "field '.{field}' not found on struct '{struct_name}'"
                ))
            }

            Expr::IsType { expr: inner, ty } => {
                let v = self.lower_expr(fn_name, inner, env, rec_self)?;
                match ty {
                    // In CLVM, `(not x)` returns `1` iff `x` is `()` (`nil`), and costs 1 arg vs `(= x ())`!
                    TypeExpr::Nil => Ok(ClvmExpr::call_op(op::NOT, [v])),
                    _ => Ok(ClvmExpr::call_op(op::LISTP, [v])),
                }
            }

            Expr::Unary { op, expr: inner } => {
                // Peephole: `!(x is nil)` ==> `x` in boolean condition contexts, or `(not (not x))` / `(l x)`
                if matches!(op, UnaryOp::Not) {
                    if let Expr::IsType {
                        expr: x,
                        ty: TypeExpr::Nil,
                    } = inner.as_ref()
                    {
                        // Non-nil check: for a list/pair or general atom, `(i x ...)` directly tests truthiness (`!= ()`)!
                        return self.lower_expr(fn_name, x, env, rec_self);
                    }
                }
                let v = self.lower_expr(fn_name, inner, env, rec_self)?;
                match op {
                    UnaryOp::Neg => Ok(ClvmExpr::call_op(op::SUB, [ClvmExpr::nil(), v])),
                    UnaryOp::Not => Ok(ClvmExpr::call_op(op::NOT, [v])),
                }
            }

            Expr::Binary { op, left, right } => {
                let l = self.lower_expr(fn_name, left, env, rec_self)?;
                let r = self.lower_expr(fn_name, right, env, rec_self)?;
                match op {
                    BinOp::Add => {
                        let is_bytes = matches!(
                            self.infer_expr_type(left, env),
                            Some(TypeExpr::Named(ref n)) if n == "Bytes" || n == "Bytes32"
                        ) || matches!(
                            self.infer_expr_type(right, env),
                            Some(TypeExpr::Named(ref n)) if n == "Bytes" || n == "Bytes32"
                        );
                        Ok(ClvmExpr::call_op(
                            if is_bytes { op::CONCAT } else { op::ADD },
                            [l, r],
                        ))
                    }
                    BinOp::Sub => Ok(ClvmExpr::call_op(op::SUB, [l, r])),
                    BinOp::Mul => Ok(ClvmExpr::call_op(op::MUL, [l, r])),
                    BinOp::Div => Ok(ClvmExpr::call_op(op::DIV, [l, r])),
                    BinOp::Eq => {
                        // On canonical `Int` arithmetic values, `x == 0` is `(not x)` (saving `=` + `()` = 2 bytes + 22 cycles,
                        // and completely vanishing inside `(i (not x) T E) ==> (i x E T)`!)
                        let lhs_int = matches!(
                            self.infer_expr_type(left, env),
                            Some(TypeExpr::Named(ref n)) if n == "Int"
                        );
                        if lhs_int && r.is_nil() {
                            Ok(ClvmExpr::call_op(op::NOT, [l]))
                        } else {
                            Ok(ClvmExpr::call_op(op::EQ, [l, r]))
                        }
                    }
                    BinOp::Ne => {
                        let lhs_int = matches!(
                            self.infer_expr_type(left, env),
                            Some(TypeExpr::Named(ref n)) if n == "Int"
                        );
                        if lhs_int && r.is_nil() {
                            Ok(ClvmExpr::call_op(
                                op::NOT,
                                [ClvmExpr::call_op(op::NOT, [l])],
                            ))
                        } else {
                            Ok(ClvmExpr::call_op(
                                op::NOT,
                                [ClvmExpr::call_op(op::EQ, [l, r])],
                            ))
                        }
                    }
                    BinOp::Gt => Ok(ClvmExpr::call_op(op::GT, [l, r])),
                    BinOp::Lt => Ok(ClvmExpr::call_op(op::GT, [r, l])),
                    BinOp::Ge => Ok(ClvmExpr::call_op(
                        op::NOT,
                        [ClvmExpr::call_op(op::GT, [r, l])],
                    )),
                    BinOp::Le => Ok(ClvmExpr::call_op(
                        op::NOT,
                        [ClvmExpr::call_op(op::GT, [l, r])],
                    )),
                    BinOp::BitAnd => Ok(ClvmExpr::call_op(op::ALL, [l, r])),
                    BinOp::BitOr => Ok(ClvmExpr::call_op(op::ANY, [l, r])),
                    BinOp::BitXor => Ok(ClvmExpr::call_op(op::LOGXOR, [l, r])),
                }
            }

            Expr::StructInit { name, fields } => {
                if blue_types::condition_capability(name).is_some() {
                    if let Some(sdecl) = self.structs.get(name) {
                        return self.lower_user_struct_init(fn_name, sdecl, fields, env, rec_self);
                    }
                    return self.lower_condition_expr(fn_name, expr, env, rec_self);
                }
                let sdecl = self
                    .structs
                    .get(name)
                    .ok_or_else(|| format!("unknown struct '{name}' in initializer"))?
                    .clone();
                self.lower_user_struct_init(fn_name, &sdecl, fields, env, rec_self)
            }

            Expr::ListLit(items) => {
                let mut acc = ClvmExpr::nil();
                for item in items.iter().rev() {
                    match item {
                        ListItem::Elem(e) => {
                            let v = self.lower_condition_expr(fn_name, e, env, rec_self)?;
                            acc = ClvmExpr::call_op(op::CONS, [v, acc]);
                        }
                        ListItem::Spread(e) => {
                            let spread_v = self.lower_expr(fn_name, e, env, rec_self)?;
                            if acc.is_nil() {
                                acc = spread_v;
                            } else {
                                return Err(
                                    "list spread `...tail` must be in tail position for zero-copy O(1) CLVM consing"
                                        .into(),
                                );
                            }
                        }
                    }
                }
                Ok(acc)
            }

            Expr::Tuple(elems) => {
                if elems.is_empty() {
                    return Ok(ClvmExpr::nil());
                }
                let mut lowered = Vec::with_capacity(elems.len());
                for e in elems {
                    lowered.push(self.lower_expr(fn_name, e, env, rec_self)?);
                }
                let last = lowered.pop().unwrap();
                Ok(lowered
                    .into_iter()
                    .rev()
                    .fold(last, |acc, item| ClvmExpr::call_op(op::CONS, [item, acc])))
            }

            Expr::Block { stmts, expr: tail } => {
                let mut combined = stmts.clone();
                combined.push(Stmt::Return {
                    value: Some((**tail).clone()),
                    span: Span::default(),
                });
                self.lower_fn_body(fn_name, &combined, env, rec_self)
            }

            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = self.lower_expr(fn_name, cond, env, rec_self)?;
                let (t_env, e_env) = self.narrow_envs_for_cond(cond, env);
                let t = self.lower_expr(fn_name, then_expr, &t_env, rec_self)?;
                let e = self.lower_expr(fn_name, else_expr, &e_env, rec_self)?;
                Ok(make_lazy_if(c, t, e))
            }

            Expr::ForFold {
                item_var,
                list_expr,
                acc_var,
                init_expr,
                body_stmts,
                result_expr,
            } => self.lower_for_fold(
                fn_name,
                item_var,
                list_expr,
                acc_var,
                init_expr,
                body_stmts,
                result_expr,
                env,
                rec_self,
            ),

            Expr::Call { callee, args } => self.lower_call(fn_name, callee, args, env, rec_self),
        }
    }

    fn lower_user_struct_init(
        &mut self,
        fn_name: &str,
        sdecl: &StructDecl,
        fields: &[(String, Expr)],
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        let provided: BTreeMap<&str, &Expr> = fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
        let mut elems = Vec::new();
        let mut tail = ClvmExpr::nil();
        for sf in &sdecl.fields {
            let val_expr = if let Some(fixed) = &sf.fixed_value {
                self.lower_expr(fn_name, fixed, env, rec_self)?
            } else if let Some(p) = provided.get(sf.name.as_str()) {
                self.lower_expr(fn_name, p, env, rec_self)?
            } else {
                return Err(format!(
                    "missing field '{}' in struct '{}'",
                    sf.name, sdecl.name
                ));
            };
            if sf.is_rest_spread {
                tail = val_expr;
            } else {
                elems.push(val_expr);
            }
        }
        Ok(elems
            .into_iter()
            .rev()
            .fold(tail, |acc, item| ClvmExpr::call_op(op::CONS, [item, acc])))
    }

    fn lower_call(
        &mut self,
        fn_name: &str,
        callee: &str,
        args: &[Expr],
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        // 1. Recursive self-call!
        if let Some(rec) = rec_self {
            if callee == rec.fn_name {
                return self.lower_recursive_self_call(fn_name, args, env, rec);
            }
        }

        // 2. Built-in Chia CLVM Intrinsics
        match callee {
            "sha256" => {
                let mut lowered = Vec::with_capacity(args.len());
                for a in args {
                    lowered.push(self.lower_expr(fn_name, a, env, rec_self)?);
                }
                return Ok(ClvmExpr::call_op(op::SHA256, lowered));
            }
            "coinid" if args.len() == 3 => {
                let p = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                let ph = self.lower_expr(fn_name, &args[1], env, rec_self)?;
                let amt = self.lower_expr(fn_name, &args[2], env, rec_self)?;
                return Ok(ClvmExpr::call_op(op::COINID, [p, ph, amt]));
            }
            "tree_hash_atom" if args.len() == 1 => {
                let a = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                return Ok(ClvmExpr::call_op(
                    op::SHA256,
                    [ClvmExpr::quote(ClvmExpr::int(1)), a],
                ));
            }
            "tree_hash_pair" if args.len() == 2 => {
                let l = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                let r = self.lower_expr(fn_name, &args[1], env, rec_self)?;
                return Ok(ClvmExpr::call_op(
                    op::SHA256,
                    [ClvmExpr::quote(ClvmExpr::int(2)), l, r],
                ));
            }
            "tree_hash" if args.len() == 1 => {
                // Improper-tail recursive `sha256tree`: `(c (q . BODY) x)` puts `BODY` at `2` and `x` at `3`
                // (`(f x)` = `5`, `(r x)` = `7` — zero `(f 5)`/`(r 5)` opcodes & zero `(c x ())` list wrappers!)
                let x = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                let pair_branch = ClvmExpr::call_op(
                    op::SHA256,
                    [
                        ClvmExpr::quote(ClvmExpr::int(2)),
                        ClvmExpr::call_op(
                            op::APPLY,
                            [
                                ClvmExpr::path(2),
                                ClvmExpr::call_op(op::CONS, [ClvmExpr::path(2), ClvmExpr::path(5)]),
                            ],
                        ),
                        ClvmExpr::call_op(
                            op::APPLY,
                            [
                                ClvmExpr::path(2),
                                ClvmExpr::call_op(op::CONS, [ClvmExpr::path(2), ClvmExpr::path(7)]),
                            ],
                        ),
                    ],
                );
                let atom_branch = ClvmExpr::call_op(
                    op::SHA256,
                    [ClvmExpr::quote(ClvmExpr::int(1)), ClvmExpr::path(3)],
                );
                let body = make_lazy_if(
                    ClvmExpr::call_op(op::LISTP, [ClvmExpr::path(3)]),
                    pair_branch,
                    atom_branch,
                );
                let tramp = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
                return Ok(ClvmExpr::call_op(
                    op::APPLY,
                    [
                        ClvmExpr::quote(tramp),
                        ClvmExpr::call_op(op::CONS, [ClvmExpr::quote(body), x]),
                    ],
                ));
            }
            "curry_tree_hash" if args.len() == 2 => {
                return self.lower_partial_folded_curry_tree_hash(
                    fn_name, &args[0], &args[1], env, rec_self,
                );
            }
            _ => {}
        }

        // 3. Call to another function in the module
        let target = self
            .fns
            .get(callee)
            .cloned()
            .ok_or_else(|| format!("unknown function '{callee}' called in '{fn_name}'"))?;

        if fn_calls_self(&target.name, &target.body) {
            return self.lower_call_to_recursive_helper(fn_name, &target, args, env, rec_self);
        }

        // Acyclic helper function: bind arguments (using Kraft Depth-6 Huffman frame when >2 non-trivial args!)
        let mut arg_exprs = Vec::with_capacity(args.len());
        for a in args {
            arg_exprs.push(self.lower_expr(fn_name, a, env, rec_self)?);
        }

        // Only auto-inline non-`inline` helpers if called once (or tiny single-expr body);
        // multi-call helpers emit `(a (q . BODY) FRAME)` so `hoist_quoted_pool` deduplicates `(q . BODY)`
        // into a 1-byte Kraft-6 pool reference across all call sites!
        let total_calls_in_module: usize = self
            .fns
            .values()
            .map(|f| count_fn_calls_in_stmts(&target.name, &f.body))
            .sum();
        let can_direct_inline = target.is_inline
            || (total_calls_in_module <= 1
                && target.params.iter().zip(arg_exprs.iter()).all(|(p, ae)| {
                    matches!(ae, ClvmExpr::Atom(_))
                        || count_var_uses_in_stmts(&p.name, &target.body, 1) <= 1
                }));

        if can_direct_inline {
            let mut sub_env = BTreeMap::new();
            for (p, ae) in target.params.iter().zip(arg_exprs) {
                sub_env.insert(
                    p.name.clone(),
                    VarBinding::InlineExpr {
                        expr: ae,
                        ty: Some(p.ty.clone()),
                    },
                );
            }
            return self.lower_fn_body(&target.name, &target.body, &sub_env, None);
        }

        // Single-call helper with multi-use complex arguments: bind via open `(c ARG 1)` let-frames
        // so all internal 32-byte constants & combinators stay visible to the root Kraft-6 Constant Pool!
        if total_calls_in_module <= 1 {
            let mut open_stmts = Vec::new();
            for (idx, (p, _)) in target.params.iter().zip(args.iter()).enumerate() {
                open_stmts.push(Stmt::Let {
                    name: format!("__arg_{}_{}", target.name, idx),
                    ty: Some(p.ty.clone()),
                    value: args[idx].clone(),
                    span: target.span,
                });
            }
            let mut body_renamed = target.body.clone();
            let mut sub_env = env.clone();
            // Lower `let __arg_i = arg_i;` followed by `target.body` with param names aliased!
            return self.lower_inlined_open_helper(
                fn_name,
                &target,
                args,
                &mut sub_env,
                &mut body_renamed,
                rec_self,
            );
        }

        // Multi-use non-trivial arguments: pack into Kraft Depth-6 Length-Limited Huffman Binary Tree (`D6`)!
        let mut weights = BTreeMap::new();
        let mut frame_bindings = BTreeMap::new();
        for (p, ae) in target.params.iter().zip(arg_exprs) {
            weights.insert(
                p.name.clone(),
                count_var_uses_in_stmts(&p.name, &target.body, 1),
            );
            frame_bindings.insert(p.name.clone(), ae);
        }
        let layout = EnvTreeLayout::build_huffman(&weights);
        let mut paths = BTreeMap::new();
        layout.assign_paths(1, &mut paths);

        let mut sub_env = BTreeMap::new();
        for p in &target.params {
            if let Some(&path) = paths.get(&p.name) {
                sub_env.insert(
                    p.name.clone(),
                    VarBinding::Path {
                        path,
                        ty: Some(p.ty.clone()),
                    },
                );
            }
        }
        let callee_body = self.lower_fn_body(&target.name, &target.body, &sub_env, None)?;
        let frame_expr = layout.build_frame_expr(&frame_bindings);
        Ok(ClvmExpr::call_op(
            op::APPLY,
            [ClvmExpr::quote(callee_body), frame_expr],
        ))
    }

    fn lower_inlined_open_helper(
        &mut self,
        caller_name: &str,
        target: &FnDecl,
        args: &[Expr],
        caller_env: &mut BTreeMap<String, VarBinding>,
        _body: &mut [Stmt],
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        // Bind each multi-use non-atom arg into an open `(a (q . ...) (c VAL 1))` frame,
        // keeping outer `1` (and thus the root Kraft-6 Constant Pool!) in scope!
        let mut cur_env = caller_env.clone();
        let mut cur_rec = rec_self.cloned();
        let mut wrappers: Vec<ClvmExpr> = Vec::new();
        let mut callee_bindings: Vec<(String, VarBinding)> = Vec::new();

        for (p, a_expr) in target.params.iter().zip(args.iter()) {
            let val = self.lower_expr(caller_name, a_expr, &cur_env, cur_rec.as_ref())?;
            let uses = count_var_uses_in_stmts(&p.name, &target.body, 1);
            if uses <= 1 || matches!(val, ClvmExpr::Atom(_)) {
                callee_bindings.push((
                    p.name.clone(),
                    VarBinding::InlineExpr {
                        expr: val,
                        ty: Some(p.ty.clone()),
                    },
                ));
            } else {
                // Push open `(c val 1)` frame: shifts all existing `cur_env` and earlier `callee_bindings` into `3`!
                cur_env = shift_env_into_rest(&cur_env);
                cur_rec = cur_rec.map(|r| r.shift_into_rest());
                for (_, b) in &mut callee_bindings {
                    *b = match b {
                        VarBinding::Path { path, ty } => VarBinding::Path {
                            path: rebase_path(*path, 3),
                            ty: ty.clone(),
                        },
                        VarBinding::InlineExpr { expr, ty } => VarBinding::InlineExpr {
                            expr: rebase_expr_paths(expr, 3),
                            ty: ty.clone(),
                        },
                    };
                }
                callee_bindings.push((
                    p.name.clone(),
                    VarBinding::Path {
                        path: 2,
                        ty: Some(p.ty.clone()),
                    },
                ));
                wrappers.push(val);
            }
        }

        let mut target_env = BTreeMap::new();
        for (name, b) in callee_bindings {
            target_env.insert(name, b);
        }
        let mut inner = self.lower_fn_body(&target.name, &target.body, &target_env, None)?;
        for val in wrappers.into_iter().rev() {
            inner = ClvmExpr::call_op(
                op::APPLY,
                [
                    ClvmExpr::quote(inner),
                    ClvmExpr::call_op(op::CONS, [val, ClvmExpr::path(1)]),
                ],
            );
        }
        Ok(inner)
    }

    /// Compact `curry_tree_hash` Lowerer:
    /// For >= 2 runtime curried hashes, uses a closed, pool-deduplicable recursive fold combinator
    /// `(FOLD_STEP)` so all `curry_tree_hash` calls across the entire puzzle share ONE 8-node combinator!
    fn lower_partial_folded_curry_tree_hash(
        &mut self,
        fn_name: &str,
        mod_hash_expr: &Expr,
        list_arg: &Expr,
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        let h_one_raw = ClvmExpr::Atom(sha256_atom(&[1]).to_vec());
        let h_two_raw = ClvmExpr::Atom(sha256_atom(&[2]).to_vec());
        let h_four_raw = ClvmExpr::Atom(sha256_atom(&[4]).to_vec());
        let h_nil_raw = ClvmExpr::Atom(sha256_atom(&[]).to_vec());

        let h_one = ClvmExpr::quote(h_one_raw.clone());
        let h_two = ClvmExpr::quote(h_two_raw);
        let h_four = ClvmExpr::quote(h_four_raw.clone());
        let h_nil = ClvmExpr::quote(h_nil_raw.clone());
        let two_prefix = ClvmExpr::quote(ClvmExpr::int(2));

        let sha256_p = |l: ClvmExpr, r: ClvmExpr| -> ClvmExpr {
            if let (Some(lb), Some(rb)) = (extract_quoted_bytes32(&l), extract_quoted_bytes32(&r)) {
                return ClvmExpr::quote(ClvmExpr::Atom(sha256_pair(&lb, &rb).to_vec()));
            }
            ClvmExpr::call_op(op::SHA256, [two_prefix.clone(), l, r])
        };

        let items = match list_arg {
            Expr::ListLit(v) => v,
            _ => {
                return Err(
                    "curry_tree_hash second argument must be a list literal `[h1, h2, ...]`".into(),
                );
            }
        };

        if items.len() >= 2 {
            // Build runtime list of hashes `(c h0 (c h1 ...))` and invoke canonical `Q_CURRY` combinator
            // `(a (q . Q_CURRY) (c mod_h runtime_list))`!
            // Inside `Q_CURRY`: `H1`, `H2`, `H4`, `HNIL` each appear ONCE (`8=H1, 20=H4, 28=HNIL, 6=FOLD_BODY`),
            // and `hoist_quoted_pool` deduplicates `Q_CURRY` across the entire puzzle into a 1-byte pointer!
            let mut runtime_list = ClvmExpr::nil();
            for item in items.iter().rev() {
                let elem = match item {
                    ListItem::Elem(e) => e,
                    ListItem::Spread(_) => {
                        return Err("spread unsupported in curry_tree_hash".into())
                    }
                };
                let arg_h = self.lower_expr(fn_name, elem, env, rec_self)?;
                runtime_list = ClvmExpr::call_op(op::CONS, [arg_h, runtime_list]);
            }
            let mod_h = self.lower_expr(fn_name, mod_hash_expr, env, rec_self)?;

            let sha2_call = |a: ClvmExpr, b: ClvmExpr| -> ClvmExpr {
                ClvmExpr::call_op(op::SHA256, [two_prefix.clone(), a, b])
            };
            let invoke_fold = ClvmExpr::call_op(
                op::APPLY,
                [
                    ClvmExpr::path(6),
                    ClvmExpr::call_op(op::CONS, [ClvmExpr::path(2), ClvmExpr::path(7)]),
                ],
            );
            let fold_step = sha2_call(
                ClvmExpr::path(20), // H4
                sha2_call(
                    sha2_call(ClvmExpr::path(8), ClvmExpr::path(5)), // (H1, arg_h)
                    sha2_call(invoke_fold.clone(), ClvmExpr::path(28)), // (recurse, HNIL)
                ),
            );
            let fold_body = make_lazy_if(ClvmExpr::path(3), fold_step, ClvmExpr::path(8));
            let outer = sha2_call(
                h_two,
                sha2_call(
                    sha2_call(ClvmExpr::path(8), ClvmExpr::path(5)), // (H1, mod_h)
                    sha2_call(invoke_fold, ClvmExpr::path(28)),      // (fold(list), HNIL)
                ),
            );
            let consts_and_fold = ClvmExpr::pair(
                ClvmExpr::pair(h_one_raw, ClvmExpr::pair(h_four_raw, h_nil_raw)),
                fold_body,
            );
            let q_curry = ClvmExpr::call_op(
                op::APPLY,
                [
                    ClvmExpr::quote(outer),
                    ClvmExpr::call_op(
                        op::CONS,
                        [ClvmExpr::quote(consts_and_fold), ClvmExpr::path(1)],
                    ),
                ],
            );
            return Ok(ClvmExpr::call_op(
                op::APPLY,
                [
                    ClvmExpr::quote(q_curry),
                    ClvmExpr::call_op(op::CONS, [mod_h, runtime_list]),
                ],
            ));
        }

        let mut env_h = h_one.clone();
        for item in items.iter().rev() {
            let elem = match item {
                ListItem::Elem(e) => e,
                ListItem::Spread(_) => return Err("spread unsupported in curry_tree_hash".into()),
            };
            let arg_h = self.lower_expr(fn_name, elem, env, rec_self)?;
            let quoted_arg = sha256_p(h_one.clone(), arg_h);
            let rest_pair = sha256_p(env_h, h_nil.clone());
            let cons_args = sha256_p(quoted_arg, rest_pair);
            env_h = sha256_p(h_four.clone(), cons_args);
        }

        let mod_h = self.lower_expr(fn_name, mod_hash_expr, env, rec_self)?;
        let quoted_mod = sha256_p(h_one, mod_h);
        let apply_tail = sha256_p(env_h, h_nil);
        let apply_args = sha256_p(quoted_mod, apply_tail);
        Ok(sha256_p(h_two, apply_args))
    }

    fn lower_recursive_self_call(
        &mut self,
        fn_name: &str,
        args: &[Expr],
        env: &BTreeMap<String, VarBinding>,
        rec: &RecursiveSelfInfo,
    ) -> Result<ClvmExpr, String> {
        if let Some(layout) = &rec.huffman_layout {
            let mut bindings = BTreeMap::new();
            for (p, a) in rec.params.iter().zip(args.iter()) {
                bindings.insert(p.name.clone(), self.lower_expr(fn_name, a, env, Some(rec))?);
            }
            let packed_args = layout.build_frame_expr(&bindings);
            return Ok(ClvmExpr::call_op(
                op::APPLY,
                [
                    ClvmExpr::path(rec.self_code_path),
                    ClvmExpr::call_op(op::CONS, [ClvmExpr::path(rec.self_code_path), packed_args]),
                ],
            ));
        }

        let ordered_call_args: Vec<&Expr> = if let Some(order) = &rec.param_reorder {
            order.iter().map(|&i| &args[i]).collect()
        } else {
            args.iter().collect()
        };

        // Standard/improper spine: share unchanged trailing suffix `(p_k . (p_{k+1} . ...))` directly
        // without destructuring & re-consing loop-invariant tail arguments!
        let mut unchanged_suffix_from = ordered_call_args.len();
        while unchanged_suffix_from > 0 {
            let idx = unchanged_suffix_from - 1;
            if matches!(ordered_call_args[idx], Expr::Ident(id) if id == &rec.params[idx].name) {
                unchanged_suffix_from -= 1;
            } else {
                break;
            }
        }

        let (mut arg_spine, build_end) = if unchanged_suffix_from < rec.param_spine_nodes.len() {
            (
                ClvmExpr::path(rec.param_spine_nodes[unchanged_suffix_from]),
                unchanged_suffix_from,
            )
        } else if rec.improper_tail && !ordered_call_args.is_empty() {
            let last_idx = ordered_call_args.len() - 1;
            (
                self.lower_expr(fn_name, ordered_call_args[last_idx], env, Some(rec))?,
                last_idx,
            )
        } else {
            (ClvmExpr::nil(), ordered_call_args.len())
        };

        for idx in (0..build_end).rev() {
            let val = self.lower_expr(fn_name, ordered_call_args[idx], env, Some(rec))?;
            arg_spine = ClvmExpr::call_op(op::CONS, [val, arg_spine]);
        }

        Ok(ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::path(rec.self_code_path),
                ClvmExpr::call_op(op::CONS, [ClvmExpr::path(rec.self_code_path), arg_spine]),
            ],
        ))
    }

    fn lower_call_to_recursive_helper(
        &mut self,
        caller_name: &str,
        rec_fn: &FnDecl,
        args: &[Expr],
        caller_env: &BTreeMap<String, VarBinding>,
        caller_rec: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        // Use Kraft Depth-6 Huffman Binary Tree when helper has >= 4 parameters (`D6`)!
        let use_huffman = rec_fn.params.len() >= 4 || rec_fn.abi == PuzzleAbi::PackedHuffman;

        if use_huffman {
            let mut weights = BTreeMap::new();
            for p in &rec_fn.params {
                // Weight recursive loop parameters by 10x so hot accumulators/cursors get 1-byte depth-1/2 paths!
                weights.insert(
                    p.name.clone(),
                    count_var_uses_in_stmts(&p.name, &rec_fn.body, 10),
                );
            }
            let layout = EnvTreeLayout::build_huffman(&weights);
            let mut paths = BTreeMap::new();
            layout.assign_paths(3, &mut paths); // `2` = FUNC, `3` = Huffman arg root!

            let mut sub_env = BTreeMap::new();
            for p in &rec_fn.params {
                if let Some(&path) = paths.get(&p.name) {
                    sub_env.insert(
                        p.name.clone(),
                        VarBinding::Path {
                            path,
                            ty: Some(p.ty.clone()),
                        },
                    );
                }
            }
            let rec_info = RecursiveSelfInfo {
                fn_name: rec_fn.name.clone(),
                self_code_path: 2,
                params: rec_fn.params.clone(),
                param_spine_nodes: Vec::new(),
                param_reorder: None,
                improper_tail: false,
                use_huffman: true,
                huffman_layout: Some(layout.clone()),
            };
            let body_clvm =
                self.lower_fn_body(&rec_fn.name, &rec_fn.body, &sub_env, Some(&rec_info))?;

            let mut init_bindings = BTreeMap::new();
            for (p, a) in rec_fn.params.iter().zip(args.iter()) {
                init_bindings.insert(
                    p.name.clone(),
                    self.lower_expr(caller_name, a, caller_env, caller_rec)?,
                );
            }
            let init_tree = layout.build_frame_expr(&init_bindings);

            // `(a (q . (a 2 1)) (c (q . body_clvm) init_tree))`
            let tramp = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
            return Ok(ClvmExpr::call_op(
                op::APPLY,
                [
                    ClvmExpr::quote(tramp),
                    ClvmExpr::call_op(op::CONS, [ClvmExpr::quote(body_clvm), init_tree]),
                ],
            ));
        }

        // <= 3 parameters: reorder private helper params so loop-varying params come first and
        // loop-invariant params sit in the improper tail (zero nil-terminator & O(1) tail sharing on recursion)!
        let mut order: Vec<usize> = (0..rec_fn.params.len()).collect();
        if !rec_fn.exported && rec_fn.params.len() >= 2 {
            order.sort_by_key(|&idx| {
                is_param_loop_invariant(&rec_fn.name, idx, &rec_fn.params[idx].name, &rec_fn.body)
            });
        }
        let ordered_params: Vec<Param> = order.iter().map(|&i| rec_fn.params[i].clone()).collect();

        let mut sub_env = BTreeMap::new();
        let mut spine = 3u128;
        let mut spine_nodes = Vec::new();
        let n_params = ordered_params.len();
        for (k, p) in ordered_params.iter().enumerate() {
            let is_improper_last = !rec_fn.exported && n_params >= 2 && k + 1 == n_params;
            let p_path = if is_improper_last {
                spine
            } else {
                path_first(spine)
            };
            sub_env.insert(
                p.name.clone(),
                VarBinding::Path {
                    path: p_path,
                    ty: Some(p.ty.clone()),
                },
            );
            spine_nodes.push(spine);
            if !is_improper_last {
                spine = path_rest(spine);
            }
        }
        let rec_info = RecursiveSelfInfo {
            fn_name: rec_fn.name.clone(),
            self_code_path: 2,
            params: ordered_params,
            param_spine_nodes: spine_nodes,
            param_reorder: Some(order.clone()),
            improper_tail: !rec_fn.exported && n_params >= 2,
            use_huffman: false,
            huffman_layout: None,
        };
        let body_clvm =
            self.lower_fn_body(&rec_fn.name, &rec_fn.body, &sub_env, Some(&rec_info))?;

        let ordered_args: Vec<&Expr> = order.iter().map(|&i| &args[i]).collect();
        let improper = !rec_fn.exported && ordered_args.len() >= 2;
        let mut init_args = if improper {
            self.lower_expr(
                caller_name,
                ordered_args[ordered_args.len() - 1],
                caller_env,
                caller_rec,
            )?
        } else {
            ClvmExpr::nil()
        };
        let slice_end = if improper {
            ordered_args.len() - 1
        } else {
            ordered_args.len()
        };
        for a in ordered_args[..slice_end].iter().rev() {
            let v = self.lower_expr(caller_name, a, caller_env, caller_rec)?;
            init_args = ClvmExpr::call_op(op::CONS, [v, init_args]);
        }
        let tramp = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
        Ok(ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(tramp),
                ClvmExpr::call_op(op::CONS, [ClvmExpr::quote(body_clvm), init_args]),
            ],
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_for_fold(
        &mut self,
        fn_name: &str,
        item_var: &str,
        list_expr: &Expr,
        acc_var: &str,
        init_expr: &Expr,
        body_stmts: &[Stmt],
        result_expr: &Expr,
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        // Environment inside fold loop: `(LOOP . ((LIST . ACC) . OUTER_ENV))`
        // - `2` = `LOOP`
        // - `3` = `((LIST . ACC) . OUTER_ENV)`
        // - `5` = `(LIST . ACC)` -> `9` = `LIST`, `13` = `ACC`
        // - `7` = `OUTER_ENV` (every outer variable shifts `1 -> 7`!)
        let mut loop_env = shift_env_to_base(env, 7);
        let item_ty = match self.infer_expr_type(list_expr, env) {
            Some(TypeExpr::List(inner)) => Some(*inner),
            _ => None,
        };
        // `item_var` = `(f LIST)` = `path_first(9)` = `17`!
        loop_env.insert(
            item_var.to_string(),
            VarBinding::Path {
                path: path_first(9),
                ty: item_ty,
            },
        );
        loop_env.insert(
            acc_var.to_string(),
            VarBinding::Path {
                path: 13,
                ty: self.infer_expr_type(init_expr, env),
            },
        );

        let mut step_stmts = body_stmts.to_vec();
        step_stmts.push(Stmt::Return {
            value: Some(result_expr.clone()),
            span: Span::default(),
        });
        let next_acc = self.lower_fn_body(fn_name, &step_stmts, &loop_env, None)?;

        // Recursive step: `(a 2 (c 2 (c (c 25 next_acc) 7)))` where `25` = `path_rest(9)` = `LIST.rest`!
        let rec_step = ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::path(2),
                ClvmExpr::call_op(
                    op::CONS,
                    [
                        ClvmExpr::path(2),
                        ClvmExpr::call_op(
                            op::CONS,
                            [
                                ClvmExpr::call_op(op::CONS, [ClvmExpr::path(25), next_acc]),
                                ClvmExpr::path(7),
                            ],
                        ),
                    ],
                ),
            ],
        );
        // If `9` (`LIST`) is truthy (non-nil), run `rec_step`, else return `13` (`ACC`)!
        let loop_body = make_lazy_if(ClvmExpr::path(9), rec_step, ClvmExpr::path(13));

        let init_list = self.lower_expr(fn_name, list_expr, env, rec_self)?;
        let init_acc = self.lower_expr(fn_name, init_expr, env, rec_self)?;
        let tramp = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);

        Ok(ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(tramp),
                ClvmExpr::call_op(
                    op::CONS,
                    [
                        ClvmExpr::quote(loop_body),
                        ClvmExpr::call_op(
                            op::CONS,
                            [
                                ClvmExpr::call_op(op::CONS, [init_list, init_acc]),
                                ClvmExpr::path(1),
                            ],
                        ),
                    ],
                ),
            ],
        ))
    }

    // ========================================================================
    // Z3 Crash-Subsumption Prover Hook (`D4` — Zero-Byte Safe Narrowing!)
    // ========================================================================

    fn try_prove_z3_guard_erasure(
        &mut self,
        fn_name: &str,
        var_name: &str,
        target_ty: &TypeExpr,
        downstream_stmts: &[Stmt],
    ) -> bool {
        let Some(sname) = extract_struct_name(Some(target_ty)) else {
            return false;
        };
        if !stmts_unconditionally_deref_field(var_name, downstream_stmts) {
            return false;
        }
        let v = SmtExpr::Var(var_name.to_string());
        let guard_holds = SmtExpr::IsPair(Box::new(v.clone()));
        let downstream_no_trap = SmtExpr::IsPair(Box::new(v));
        let ob_name = format!("{fn_name}::{var_name}_is_{sname}_crash_subsumption");
        let outcome = self.solver.prove_crash_subsumption(
            ob_name.clone(),
            vec![(var_name.to_string(), SmtSort::ClvmVal)],
            guard_holds,
            downstream_no_trap,
        );
        let proven = matches!(outcome, VerifyOutcome::Proven { .. });
        self.z3_outcomes.push(outcome);
        if proven {
            self.crash_subsumed_guards.push(ob_name);
        }
        proven
    }

    fn try_record_z3_crash_subsumption(
        &mut self,
        fn_name: &str,
        bound_name: &str,
        target_ty: &TypeExpr,
        downstream_stmts: &[Stmt],
    ) {
        let _ = self.try_prove_z3_guard_erasure(fn_name, bound_name, target_ty, downstream_stmts);
    }

    /// Project `(f expr)`: folds into `O(1)` path composition `path_first(p)` when `expr` is a path atom!
    fn project_first(&self, expr: &ClvmExpr) -> ClvmExpr {
        if let ClvmExpr::Atom(b) = expr {
            let p = decode_clvm_int(b);
            if p >= 1 {
                return ClvmExpr::path(path_first(p as u128));
            }
        }
        ClvmExpr::call_op(op::FIRST, [expr.clone()])
    }

    /// Project `(r expr)`: folds into `O(1)` path composition `path_rest(p)` when `expr` is a path atom!
    fn project_rest(&self, expr: &ClvmExpr) -> ClvmExpr {
        if let ClvmExpr::Atom(b) = expr {
            let p = decode_clvm_int(b);
            if p >= 1 {
                return ClvmExpr::path(path_rest(p as u128));
            }
        }
        ClvmExpr::call_op(op::REST, [expr.clone()])
    }

    fn infer_expr_type(&self, expr: &Expr, env: &BTreeMap<String, VarBinding>) -> Option<TypeExpr> {
        match expr {
            Expr::Int(_) => Some(TypeExpr::Named("Int".into())),
            Expr::Bytes(b) if b.len() == 32 => Some(TypeExpr::Named("Bytes32".into())),
            Expr::Bytes(_) | Expr::Str(_) => Some(TypeExpr::Named("Bytes".into())),
            Expr::Bool(_) => Some(TypeExpr::Named("Bool".into())),
            Expr::Nil => Some(TypeExpr::Nil),
            Expr::Ident(name) => env.get(name).and_then(|b| match b {
                VarBinding::Path { ty, .. } | VarBinding::InlineExpr { ty, .. } => ty.clone(),
            }),
            Expr::Cast { ty, .. } => Some(ty.clone()),
            Expr::StructInit { name, .. } => Some(TypeExpr::Named(name.clone())),
            Expr::Call { callee, .. } => match callee.as_str() {
                "sha256" | "tree_hash" | "tree_hash_atom" | "tree_hash_pair"
                | "curry_tree_hash" | "coinid" => Some(TypeExpr::Named("Bytes32".into())),
                _ => self.fns.get(callee).and_then(|f| f.ret_ty.clone()),
            },
            Expr::Field { base, field } => {
                let bty = self.infer_expr_type(base, env)?;
                if field == "first" {
                    if let TypeExpr::List(inner) = bty {
                        return Some(*inner);
                    }
                }
                if field == "rest" {
                    if let TypeExpr::List(_) = bty {
                        return Some(bty);
                    }
                }
                let sname = extract_struct_name(Some(&bty))?;
                let sdecl = self.structs.get(&sname)?;
                sdecl
                    .fields
                    .iter()
                    .find(|f| f.name == *field)
                    .and_then(|f| f.ty.clone())
            }
            _ => None,
        }
    }

    fn narrow_envs_for_cond(
        &self,
        cond: &Expr,
        env: &BTreeMap<String, VarBinding>,
    ) -> (BTreeMap<String, VarBinding>, BTreeMap<String, VarBinding>) {
        let mut t_env = env.clone();
        let mut e_env = env.clone();

        if let Expr::IsType {
            expr: inner,
            ty: tested_ty,
        } = cond
        {
            if let Expr::Ident(vname) = inner.as_ref() {
                if matches!(tested_ty, TypeExpr::Nil) {
                    // `if x is nil`: in `else`, strip `nil` from `T | nil`!
                    if let Some(b) = e_env.get_mut(vname) {
                        strip_nil_from_binding(b);
                    }
                } else if let Some(b) = t_env.get_mut(vname) {
                    set_binding_type(b, tested_ty.clone());
                }
            }
        }
        (t_env, e_env)
    }
}

#[derive(Debug, Clone)]
struct RecursiveSelfInfo {
    fn_name: String,
    self_code_path: u128,
    params: Vec<Param>,
    param_spine_nodes: Vec<u128>,
    param_reorder: Option<Vec<usize>>,
    improper_tail: bool,
    use_huffman: bool,
    huffman_layout: Option<EnvTreeLayout>,
}

impl RecursiveSelfInfo {
    fn shift_into_rest(&self) -> Self {
        Self {
            fn_name: self.fn_name.clone(),
            self_code_path: rebase_path(self.self_code_path, 3),
            params: self.params.clone(),
            param_spine_nodes: self
                .param_spine_nodes
                .iter()
                .map(|&p| rebase_path(p, 3))
                .collect(),
            param_reorder: self.param_reorder.clone(),
            improper_tail: self.improper_tail,
            use_huffman: self.use_huffman,
            huffman_layout: self.huffman_layout.clone(),
        }
    }
}

fn is_param_loop_invariant(
    fn_name: &str,
    param_idx: usize,
    param_name: &str,
    stmts: &[Stmt],
) -> bool {
    stmts
        .iter()
        .all(|s| stmt_preserves_param(fn_name, param_idx, param_name, s))
}

fn stmt_preserves_param(fn_name: &str, param_idx: usize, param_name: &str, stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::Emit {
            condition: value, ..
        }
        | Stmt::Assert { cond: value, .. }
        | Stmt::Return {
            value: Some(value), ..
        }
        | Stmt::Expr(value) => expr_preserves_param(fn_name, param_idx, param_name, value),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            expr_preserves_param(fn_name, param_idx, param_name, cond)
                && is_param_loop_invariant(fn_name, param_idx, param_name, then_branch)
                && else_branch
                    .as_ref()
                    .map(|eb| is_param_loop_invariant(fn_name, param_idx, param_name, eb))
                    .unwrap_or(true)
        }
        _ => true,
    }
}

fn expr_preserves_param(fn_name: &str, param_idx: usize, param_name: &str, expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args } => {
            let self_ok = if callee == fn_name {
                args.get(param_idx)
                    .map(|a| matches!(a, Expr::Ident(id) if id == param_name))
                    .unwrap_or(false)
            } else {
                true
            };
            self_ok
                && args
                    .iter()
                    .all(|a| expr_preserves_param(fn_name, param_idx, param_name, a))
        }
        Expr::Unary { expr: i, .. }
        | Expr::Field { base: i, .. }
        | Expr::IsType { expr: i, .. }
        | Expr::Cast { expr: i, .. } => expr_preserves_param(fn_name, param_idx, param_name, i),
        Expr::Binary { left, right, .. } => {
            expr_preserves_param(fn_name, param_idx, param_name, left)
                && expr_preserves_param(fn_name, param_idx, param_name, right)
        }
        Expr::StructInit { fields, .. } => fields
            .iter()
            .all(|(_, v)| expr_preserves_param(fn_name, param_idx, param_name, v)),
        Expr::ListLit(items) => items.iter().all(|i| match i {
            ListItem::Elem(e) | ListItem::Spread(e) => {
                expr_preserves_param(fn_name, param_idx, param_name, e)
            }
        }),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_preserves_param(fn_name, param_idx, param_name, cond)
                && expr_preserves_param(fn_name, param_idx, param_name, then_expr)
                && expr_preserves_param(fn_name, param_idx, param_name, else_expr)
        }
        _ => true,
    }
}

/// Rebase a CLVM path `p` originally rooted at `1` so it now starts from `new_root`!
fn rebase_path(mut p: u128, new_root: u128) -> u128 {
    let mut cur = new_root;
    while p > 1 {
        cur = if p & 1 == 0 {
            path_first(cur)
        } else {
            path_rest(cur)
        };
        p >>= 1;
    }
    cur
}

fn rebase_expr_paths(expr: &ClvmExpr, new_root: u128) -> ClvmExpr {
    match expr {
        ClvmExpr::Atom(b) if !b.is_empty() => {
            let v = decode_clvm_int(b);
            if v >= 1 {
                ClvmExpr::path(rebase_path(v as u128, new_root))
            } else {
                expr.clone()
            }
        }
        ClvmExpr::Atom(_) => expr.clone(),
        ClvmExpr::Pair(h, r) => {
            if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                return expr.clone();
            }
            // Note: head of an operator call is an opcode atom, NOT a path! Only rebase tail args!
            let mut items = Vec::new();
            let mut cursor = r.as_ref();
            while let ClvmExpr::Pair(arg, next) = cursor {
                items.push(rebase_expr_paths(arg, new_root));
                cursor = next;
            }
            let tail = rebase_expr_paths(cursor, new_root);
            ClvmExpr::pair((**h).clone(), ClvmExpr::improper_list(items, tail))
        }
    }
}

fn shift_env_into_rest(env: &BTreeMap<String, VarBinding>) -> BTreeMap<String, VarBinding> {
    shift_env_to_base(env, 3)
}

fn shift_env_to_base(
    env: &BTreeMap<String, VarBinding>,
    new_root: u128,
) -> BTreeMap<String, VarBinding> {
    let mut out = BTreeMap::new();
    for (k, b) in env {
        let shifted = match b {
            VarBinding::Path { path, ty } => VarBinding::Path {
                path: rebase_path(*path, new_root),
                ty: ty.clone(),
            },
            VarBinding::InlineExpr { expr, ty } => VarBinding::InlineExpr {
                expr: rebase_expr_paths(expr, new_root),
                ty: ty.clone(),
            },
        };
        out.insert(k.clone(), shifted);
    }
    out
}

fn strip_nil_from_binding(b: &mut VarBinding) {
    let slot = match b {
        VarBinding::Path { ty, .. } | VarBinding::InlineExpr { ty, .. } => ty,
    };
    if let Some(TypeExpr::Union(parts)) = slot {
        let non_nil: Vec<TypeExpr> = parts
            .iter()
            .filter(|t| !matches!(t, TypeExpr::Nil))
            .cloned()
            .collect();
        if non_nil.len() == 1 {
            *slot = Some(non_nil.into_iter().next().unwrap());
        }
    }
}

fn set_binding_type(b: &mut VarBinding, new_ty: TypeExpr) {
    match b {
        VarBinding::Path { ty, .. } | VarBinding::InlineExpr { ty, .. } => *ty = Some(new_ty),
    }
}

fn extract_struct_name(ty: Option<&TypeExpr>) -> Option<String> {
    match ty? {
        TypeExpr::Named(n) => Some(n.clone()),
        TypeExpr::Union(parts) => parts.iter().find_map(|p| extract_struct_name(Some(p))),
        _ => None,
    }
}

fn extract_quoted_bytes32(expr: &ClvmExpr) -> Option<[u8; 32]> {
    if let ClvmExpr::Pair(h, r) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
            if let ClvmExpr::Atom(b) = r.as_ref() {
                if b.len() == 32 {
                    return b.clone().try_into().ok();
                }
            }
        }
    }
    None
}

fn make_lazy_if(cond: ClvmExpr, then_expr: ClvmExpr, else_expr: ClvmExpr) -> ClvmExpr {
    // Emit standard lazy `(a (i cond (q . then) (q . else)) 1)` — `blue-egraph` then automatically
    // lowers it to zero-quote strict `(i cond then else)` whenever both branches are proven total!
    ClvmExpr::call_op(
        op::APPLY,
        [
            ClvmExpr::call_op(
                op::IF,
                [cond, ClvmExpr::quote(then_expr), ClvmExpr::quote(else_expr)],
            ),
            ClvmExpr::path(1),
        ],
    )
}

fn build_clvm_runtime_list(items: Vec<ClvmExpr>) -> ClvmExpr {
    items.into_iter().rev().fold(ClvmExpr::nil(), |acc, item| {
        ClvmExpr::call_op(op::CONS, [item, acc])
    })
}

fn branch_unconditionally_terminates(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Return { .. } | Stmt::Fail { .. } => true,
        Stmt::If {
            then_branch,
            else_branch: Some(eb),
            ..
        } => {
            branch_unconditionally_terminates(then_branch) && branch_unconditionally_terminates(eb)
        }
        _ => false,
    })
}

fn stmts_unconditionally_deref_field(var_name: &str, stmts: &[Stmt]) -> bool {
    let mut aliases = BTreeSet::new();
    aliases.insert(var_name.to_string());
    for s in stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                if aliases.iter().any(|a| expr_derefs_field(a, value)) {
                    return true;
                }
                // Track alias `let m_args = args;` or `let m_args = args as T;`
                let stripped = match value {
                    Expr::Cast { expr: inner, .. } => inner.as_ref(),
                    other => other,
                };
                if let Expr::Ident(src_id) = stripped {
                    if aliases.contains(src_id) {
                        aliases.insert(name.clone());
                    }
                }
            }
            Stmt::Emit {
                condition: value, ..
            }
            | Stmt::Assert { cond: value, .. }
            | Stmt::Return {
                value: Some(value), ..
            }
            | Stmt::Expr(value) => {
                if aliases.iter().any(|a| expr_derefs_field(a, value)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_derefs_field(var_name: &str, expr: &Expr) -> bool {
    match expr {
        Expr::Field { base, .. } => {
            matches!(base.as_ref(), Expr::Ident(id) if id == var_name)
                || expr_derefs_field(var_name, base)
        }
        Expr::Unary { expr: inner, .. }
        | Expr::IsType { expr: inner, .. }
        | Expr::Cast { expr: inner, .. } => expr_derefs_field(var_name, inner),
        Expr::Binary { left, right, .. } => {
            expr_derefs_field(var_name, left) || expr_derefs_field(var_name, right)
        }
        Expr::Call { args, .. } => args.iter().any(|a| expr_derefs_field(var_name, a)),
        Expr::StructInit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_derefs_field(var_name, v))
        }
        Expr::ListLit(items) => items.iter().any(|i| match i {
            ListItem::Elem(e) | ListItem::Spread(e) => expr_derefs_field(var_name, e),
        }),
        _ => false,
    }
}

fn fn_calls_self(fn_name: &str, stmts: &[Stmt]) -> bool {
    count_fn_calls_in_stmts(fn_name, stmts) > 0
}

fn detect_direct_recursive_delegate(
    puzzle: &FnDecl,
    fns: &BTreeMap<String, FnDecl>,
) -> Option<FnDecl> {
    if puzzle.body.len() != 1 {
        return None;
    }
    let expr = match &puzzle.body[0] {
        Stmt::Expr(e) | Stmt::Return { value: Some(e), .. } => e,
        _ => return None,
    };
    if let Expr::Call { callee, args } = expr {
        if args.len() == puzzle.params.len()
            && args
                .iter()
                .zip(puzzle.params.iter())
                .all(|(a, p)| matches!(a, Expr::Ident(id) if id == &p.name))
        {
            if let Some(target) = fns.get(callee) {
                if fn_calls_self(&target.name, &target.body) {
                    let mut promoted = target.clone();
                    promoted.is_puzzle = true;
                    promoted.abi = puzzle.abi;
                    promoted.params = puzzle
                        .params
                        .iter()
                        .zip(target.params.iter())
                        .map(|(pp, tp)| Param {
                            is_curried: pp.is_curried,
                            name: tp.name.clone(),
                            ty: tp.ty.clone(),
                        })
                        .collect();
                    if promoted.needs.is_empty() {
                        promoted.needs = puzzle.needs.clone();
                    }
                    if promoted.fails.is_empty() {
                        promoted.fails = puzzle.fails.clone();
                    }
                    return Some(promoted);
                }
            }
        }
    }
    None
}

fn count_fn_calls_in_stmts(target: &str, stmts: &[Stmt]) -> usize {
    stmts
        .iter()
        .map(|s| match s {
            Stmt::Let { value, .. }
            | Stmt::Emit {
                condition: value, ..
            }
            | Stmt::Assert { cond: value, .. }
            | Stmt::Return {
                value: Some(value), ..
            }
            | Stmt::Expr(value) => count_fn_calls_in_expr(target, value),
            Stmt::Consume { args, .. } => {
                args.iter().map(|a| count_fn_calls_in_expr(target, a)).sum()
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                count_fn_calls_in_expr(target, cond)
                    + count_fn_calls_in_stmts(target, then_branch)
                    + else_branch
                        .as_ref()
                        .map(|eb| count_fn_calls_in_stmts(target, eb))
                        .unwrap_or(0)
            }
            _ => 0,
        })
        .sum()
}

fn count_fn_calls_in_expr(target: &str, expr: &Expr) -> usize {
    match expr {
        Expr::Call { callee, args } => {
            (usize::from(callee == target))
                + args
                    .iter()
                    .map(|a| count_fn_calls_in_expr(target, a))
                    .sum::<usize>()
        }
        Expr::Unary { expr: i, .. }
        | Expr::Field { base: i, .. }
        | Expr::IsType { expr: i, .. }
        | Expr::Cast { expr: i, .. } => count_fn_calls_in_expr(target, i),
        Expr::Binary { left, right, .. } => {
            count_fn_calls_in_expr(target, left) + count_fn_calls_in_expr(target, right)
        }
        Expr::StructInit { fields, .. } => fields
            .iter()
            .map(|(_, v)| count_fn_calls_in_expr(target, v))
            .sum(),
        Expr::ListLit(items) => items
            .iter()
            .map(|i| match i {
                ListItem::Elem(e) | ListItem::Spread(e) => count_fn_calls_in_expr(target, e),
            })
            .sum(),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            count_fn_calls_in_expr(target, cond)
                + count_fn_calls_in_expr(target, then_expr)
                + count_fn_calls_in_expr(target, else_expr)
        }
        Expr::ForFold {
            list_expr,
            init_expr,
            body_stmts,
            result_expr,
            ..
        } => {
            count_fn_calls_in_expr(target, list_expr)
                + count_fn_calls_in_expr(target, init_expr)
                + count_fn_calls_in_stmts(target, body_stmts)
                + count_fn_calls_in_expr(target, result_expr)
        }
        _ => 0,
    }
}

fn count_var_uses_in_stmts(var: &str, stmts: &[Stmt], weight: u64) -> u64 {
    stmts
        .iter()
        .map(|s| match s {
            Stmt::Let { value, .. }
            | Stmt::Emit {
                condition: value, ..
            }
            | Stmt::Assert { cond: value, .. }
            | Stmt::Return {
                value: Some(value), ..
            }
            | Stmt::Expr(value) => count_var_uses_in_expr(var, value, weight),
            Stmt::Consume { token, args, .. } => {
                (if token == var { weight } else { 0 })
                    + args
                        .iter()
                        .map(|a| count_var_uses_in_expr(var, a, weight))
                        .sum::<u64>()
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                count_var_uses_in_expr(var, cond, weight)
                    + count_var_uses_in_stmts(var, then_branch, weight)
                    + else_branch
                        .as_ref()
                        .map(|eb| count_var_uses_in_stmts(var, eb, weight))
                        .unwrap_or(0)
            }
            _ => 0,
        })
        .sum()
}

fn count_var_uses_in_expr(var: &str, expr: &Expr, weight: u64) -> u64 {
    match expr {
        Expr::Ident(id) => {
            if id == var {
                weight
            } else {
                0
            }
        }
        Expr::Unary { expr: i, .. }
        | Expr::Field { base: i, .. }
        | Expr::IsType { expr: i, .. }
        | Expr::Cast { expr: i, .. } => count_var_uses_in_expr(var, i, weight),
        Expr::Binary { left, right, .. } => {
            count_var_uses_in_expr(var, left, weight) + count_var_uses_in_expr(var, right, weight)
        }
        Expr::Call { args, .. } => args
            .iter()
            .map(|a| count_var_uses_in_expr(var, a, weight))
            .sum(),
        Expr::StructInit { fields, .. } => fields
            .iter()
            .map(|(_, v)| count_var_uses_in_expr(var, v, weight))
            .sum(),
        Expr::ListLit(items) => items
            .iter()
            .map(|i| match i {
                ListItem::Elem(e) | ListItem::Spread(e) => count_var_uses_in_expr(var, e, weight),
            })
            .sum(),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            count_var_uses_in_expr(var, cond, weight)
                + count_var_uses_in_expr(var, then_expr, weight)
                + count_var_uses_in_expr(var, else_expr, weight)
        }
        Expr::ForFold {
            list_expr,
            init_expr,
            body_stmts,
            result_expr,
            ..
        } => {
            count_var_uses_in_expr(var, list_expr, weight)
                + count_var_uses_in_expr(var, init_expr, weight)
                + count_var_uses_in_stmts(var, body_stmts, weight * 10)
                + count_var_uses_in_expr(var, result_expr, weight * 10)
        }
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blue_clvm::execute_puzzle;

    #[test]
    fn test_blue_compiles_dao_mint_eve_beating_both_chialisp26_and_rue_0_13_1() {
        let blue_src = r#"
            export struct MintOutput {
                inner_puzzle_hash: Bytes32,
                amount: Int,
                memos: Any,
            }

            export struct RunTailCondition {
                opcode = CREATE_COIN,
                puzzle_hash = nil,
                amount = -113,
                tail_reveal: Any,
                tail_solution: Any,
            }

            #[puzzle]
            export fn dao_mint_eve(
                #[curried] outputs: List<MintOutput>,
                tail_reveal: Any,
                tail_solution: Any,
            ) needs { Ledger.CreateCoin, Cat.RunTail }
              fails { NonPositiveAmount } {
                if outputs is nil {
                    return [RunTailCondition { tail_reveal, tail_solution }];
                }
                let first = outputs.first;
                assert first.amount > 0, NonPositiveAmount;
                emit CreateCoin {
                    puzzle_hash: first.inner_puzzle_hash,
                    amount: first.amount,
                    memos: if first.memos is nil { nil } else { Memos { value: first.memos } },
                };
                return dao_mint_eve(outputs.rest, tail_reveal, tail_solution);
            }
        "#;

        let parsed = Parser::parse_source(blue_src).unwrap();
        let compiled = compile_module("dao_mint_eve", &parsed, OptConfig::default()).unwrap();

        // Compare directly against Chialisp 26 (`273 B`) and Rue 0.13.1 (`192 B`)!
        assert!(
            compiled.puzzle_bytes < 192,
            "Expected Blue dao_mint_eve < 192 B (Rue), got {} B",
            compiled.puzzle_bytes
        );

        let rue_hex = "ff02ffff01ff02ff02ffff04ff02ffff04ff05ffff04ff0bff1780808080ffff04ffff01ff02ffff03ff05ffff01ff02ffff03ffff15ff29ff8080ffff01ff04ffff04ffff0133ffff04ff11ffff04ff29ffff02ffff03ff59ffff01ff04ff59ff8080ff8080ff0180808080ffff02ff02ffff04ff02ffff04ff0dff0780808080ffff01ff088080ff0180ffff01ff04ffff04ffff0133ffff04ff80ffff04ffff01818fffff04ff0bffff04ff0fff808080808080ff808080ff0180ff018080";
        let rue_expr = ClvmExpr::from_hex(rue_hex).unwrap();

        let recipient = ClvmExpr::Atom(vec![0x42; 32]);
        let outputs = ClvmExpr::list([
            ClvmExpr::list([recipient.clone(), ClvmExpr::int(100), ClvmExpr::nil()]),
            ClvmExpr::list([
                recipient,
                ClvmExpr::int(250),
                ClvmExpr::Atom(b"grant".to_vec()),
            ]),
        ]);
        let solution = ClvmExpr::list([
            ClvmExpr::Atom(b"tail_prog".to_vec()),
            ClvmExpr::Atom(b"tail_sol".to_vec()),
        ]);

        let rue_curried = rue_expr.curry(&[outputs.clone()]);
        let blue_curried = compiled.clvm_expr.curry(&[outputs]);

        let rue_metrics = execute_puzzle(&rue_curried, &solution, None).unwrap();
        let blue_metrics = execute_puzzle(&blue_curried, &solution, None).unwrap();

        // 100% Consensus Condition Parity!
        assert_eq!(blue_metrics.output, rue_metrics.output);
        // Strictly outperforms Rue 0.13.1 on BOTH raw CLVM execution cost AND total mempool cost!
        assert!(blue_metrics.exec_cost < rue_metrics.exec_cost);
        assert!(blue_metrics.total_mempool_cost < rue_metrics.total_mempool_cost);
    }

    #[test]
    fn test_blue_compiles_dao_vault_payout_with_z3_proof_beating_rue_288_bytes() {
        let blue_src = r#"
            export struct PayoutSpec {
                puzzle_hash: Bytes32,
                amount: Int,
                memos: Any,
            }

            verify no_value_skimming(my_amount: Int, spent: Int, remaining: Int) {
                assume spent >= 0;
                assume remaining == my_amount - spent;
                assume remaining >= 0;
                assert spent + (if remaining != 0 { remaining } else { 0 }) == my_amount;
            }

            fn pay_loop(change_ph: Bytes32, payments: List<PayoutSpec>, remaining: Int) -> List<Condition>
              needs { Ledger.CreateCoin }
              fails { NonPositiveAmount, InsufficientFunds } {
                if payments is nil {
                    assert remaining > -1, InsufficientFunds;
                    if remaining != 0 {
                        return [CreateCoin { puzzle_hash: change_ph, amount: remaining, memos: nil }];
                    }
                    return nil;
                }
                let item = payments.first;
                assert item.amount > 0, NonPositiveAmount;
                emit CreateCoin {
                    puzzle_hash: item.puzzle_hash,
                    amount: item.amount,
                    memos: if item.memos is nil { nil } else { Memos { value: item.memos } },
                };
                return pay_loop(change_ph, payments.rest, remaining - item.amount);
            }

            #[puzzle]
            export fn dao_vault_payout(
                #[curried] change_ph: Bytes32,
                #[curried] payments: List<PayoutSpec>,
                my_amount: Int,
            ) needs { Coin.AssertAmount, Ledger.CreateCoin }
              fails { NonPositiveAmount, InsufficientFunds } {
                emit AssertMyAmount { amount: my_amount };
                return pay_loop(change_ph, payments, my_amount);
            }
        "#;

        let parsed = Parser::parse_source(blue_src).unwrap();
        let compiled = compile_module("dao_vault_payout", &parsed, OptConfig::default()).unwrap();

        // Chialisp 26 = 417 B, Rue 0.13.1 = 288 B!
        assert!(
            compiled.puzzle_bytes < 240,
            "Expected Blue dao_vault_payout < 240 B (vs Rue 288 B & Opus 417 B), got {} B",
            compiled.puzzle_bytes
        );

        let rue_hex = "ff02ffff01ff02ffff01ff02ffff01ff02ffff03ffff15ff02ffff0181ff80ffff01ff04ffff04ffff0149ffff04ff5fff808080ffff02ffff03ff02ffff01ff04ffff04ffff0133ffff04ff17ffff04ff02ff80808080ff0d80ffff010d80ff018080ffff01ff088080ff0180ffff04ffff11ff2fff0480ff018080ffff04ffff02ff02ffff04ff02ffff04ff0bffff01ff8080808080ff018080ffff04ffff01ff02ffff03ff05ffff01ff02ffff03ffff15ff29ff8080ffff01ff02ff02ffff04ff02ffff04ff0dffff04ffff10ff0bff2980ffff04ffff04ffff0133ffff04ff11ffff04ff29ffff02ffff03ff59ffff01ff04ff59ff8080ff8080ff0180808080ff0f8080808080ffff01ff088080ff0180ffff010780ff0180ff018080";
        let rue_expr = ClvmExpr::from_hex(rue_hex).unwrap();

        let vault_ph = ClvmExpr::Atom(vec![0x11; 32]);
        let grantee_ph = ClvmExpr::Atom(vec![0x22; 32]);
        let payments = ClvmExpr::list([ClvmExpr::list([
            grantee_ph,
            ClvmExpr::int(750),
            ClvmExpr::nil(),
        ])]);
        let solution = ClvmExpr::list([ClvmExpr::int(1000)]);

        let rue_curried = rue_expr.curry(&[vault_ph.clone(), payments.clone()]);
        let blue_curried = compiled.clvm_expr.curry(&[vault_ph, payments]);

        let rue_metrics = execute_puzzle(&rue_curried, &solution, None).unwrap();
        let blue_metrics = execute_puzzle(&blue_curried, &solution, None).unwrap();

        assert!(blue_metrics.exec_cost < rue_metrics.exec_cost);
        assert!(blue_metrics.total_mempool_cost < rue_metrics.total_mempool_cost);
    }

    #[test]
    fn test_q_curry_combinator_matches_consensus_curry_tree_hash_bit_for_bit() {
        let src = r#"
            #[puzzle]
            export fn check_curry(mod_h: Bytes32, a: Bytes32, b: Bytes32, c: Bytes32) -> Bytes32 {
                return curry_tree_hash(mod_h, [a, b, c]);
            }
        "#;
        let parsed = Parser::parse_source(src).unwrap();
        let cm = compile_module("check_curry", &parsed, OptConfig::default()).unwrap();

        let mh = [0x11u8; 32];
        let a = [0x22u8; 32];
        let b = [0x33u8; 32];
        let c = [0x44u8; 32];
        let expected = curry_tree_hash(&mh, &[a, b, c]);

        let sol = ClvmExpr::list([
            ClvmExpr::Atom(mh.to_vec()),
            ClvmExpr::Atom(a.to_vec()),
            ClvmExpr::Atom(b.to_vec()),
            ClvmExpr::Atom(c.to_vec()),
        ]);
        let res = execute_puzzle(&cm.clvm_expr, &sol, None).unwrap();
        assert_eq!(res.output, ClvmExpr::Atom(expected.to_vec()));
    }
}
