//! High-Level IR (HIR) Compiler, Compile-Time Partial `sha256tree` Constant Folder,
//! Z3 Crash-Subsumption Guard Eraser (`D4`), Automatic `needs` Destination-Passing
//! Condition Threader, Kraft Depth-6 Huffman Internal Frame Lowering (`D6`), and
//! Sort-Safe Deterministic E-Graph Superoptimizer Driver (`D7`).

mod closures;
mod vcgen;

use blue_clvm::{
    curry_tree_hash, decode_clvm_int, execute_puzzle, op, path_first, path_rest,
    runtime_curry_expr, sha256_atom, sha256_pair, ClvmExpr, ClvmTarget, EnvTreeLayout,
    COST_PER_BYTE,
};
use blue_egraph::{superoptimize_clvm, OptConfig};
use blue_syntax::*;
use blue_types::{check_module, CheckedModuleSummary};
use blue_verify::{
    SmtExpr, SmtSort, TranslationProofReceipt, VerifyOutcome, Z3Solver,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompiledModule {
    pub module_name: String,
    pub puzzle_fn_name: String,
    pub abi: PuzzleAbi,
    #[serde(default)]
    pub target: ClvmTarget,
    #[serde(default)]
    pub delegates_arbitrary_conditions: bool,
    #[serde(default)]
    pub quantum_posture: String,
    #[serde(default)]
    pub uses_shrincs: bool,
    #[serde(skip, default = "ClvmExpr::nil")]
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
    #[serde(default)]
    pub curried_preconditions: Vec<String>,
    pub max_cost: Option<u64>,
    #[serde(default)]
    pub symbolic_max_cost: u64,
    pub z3_outcomes: Vec<VerifyOutcome>,
    pub crash_subsumed_guards: Vec<String>,
    pub lazy_ifs_lowered: usize,
    pub const_prefixes_coalesced: usize,
    pub translation_receipt: TranslationProofReceipt,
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
    m.insert("ASSERT_MY_BIRTH_SECONDS".into(), ClvmExpr::int(74));
    m.insert("ASSERT_MY_BIRTH_HEIGHT".into(), ClvmExpr::int(75));
    m.insert("ASSERT_EPHEMERAL".into(), ClvmExpr::int(76));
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

/// Wire layout definitions for built-in Chia conditions when projected as structs (e.g. `c: SendMessage`).
fn builtin_condition_struct(name: &str) -> Option<StructDecl> {
    let field = |fname: &str, ty: TypeExpr, is_rest_spread: bool| StructField {
        name: fname.to_string(),
        ty: Some(ty),
        fixed_value: None,
        is_rest_spread,
        is_ghost: false,
        ghost_invariant: None,
    };
    let fixed_op = |code: i128| StructField {
        name: "opcode".to_string(),
        ty: Some(TypeExpr::Named("Int".into())),
        fixed_value: Some(Expr::Int(code)),
        is_rest_spread: false,
        is_ghost: false,
        ghost_invariant: None,
    };
    let fields = match name {
        "SendMessage" => vec![
            fixed_op(66),
            field("mode", TypeExpr::Named("Int".into()), false),
            field("message", TypeExpr::Named("Bytes32".into()), false),
            field(
                "receiver",
                TypeExpr::List(Box::new(TypeExpr::Named("Any".into()))),
                true,
            ),
        ],
        "ReceiveMessage" => vec![
            fixed_op(67),
            field("mode", TypeExpr::Named("Int".into()), false),
            field("message", TypeExpr::Named("Bytes32".into()), false),
            field(
                "sender",
                TypeExpr::List(Box::new(TypeExpr::Named("Any".into()))),
                true,
            ),
        ],
        "CreateCoin" => vec![
            fixed_op(51),
            field("puzzle_hash", TypeExpr::Named("Bytes32".into()), false),
            field("amount", TypeExpr::Named("Int".into()), false),
            field(
                "memos",
                TypeExpr::List(Box::new(TypeExpr::Named("Any".into()))),
                true,
            ),
        ],
        "CreateCoinAnnouncement" => vec![
            fixed_op(60),
            field("message", TypeExpr::Named("Bytes".into()), false),
        ],
        "AssertCoinAnnouncement" => vec![
            fixed_op(61),
            field("id", TypeExpr::Named("Bytes32".into()), false),
        ],
        "CreatePuzzleAnnouncement" => vec![
            fixed_op(62),
            field("message", TypeExpr::Named("Bytes".into()), false),
        ],
        "AssertPuzzleAnnouncement" => vec![
            fixed_op(63),
            field("id", TypeExpr::Named("Bytes32".into()), false),
        ],
        "AssertConcurrentSpend" => vec![
            fixed_op(64),
            field("coin_id", TypeExpr::Named("Bytes32".into()), false),
        ],
        "AssertConcurrentPuzzle" => vec![
            fixed_op(65),
            field("puzzle_hash", TypeExpr::Named("Bytes32".into()), false),
        ],
        "ReserveFee" => vec![
            fixed_op(52),
            field("amount", TypeExpr::Named("Int".into()), false),
        ],
        "AggSigParent" | "AggSigPuzzle" | "AggSigAmount" | "AggSigPuzzleAmount"
        | "AggSigParentAmount" | "AggSigParentPuzzle" | "AggSigUnsafe" | "AggSigMe" => {
            let code = match name {
                "AggSigParent" => 43,
                "AggSigPuzzle" => 44,
                "AggSigAmount" => 45,
                "AggSigPuzzleAmount" => 46,
                "AggSigParentAmount" => 47,
                "AggSigParentPuzzle" => 48,
                "AggSigUnsafe" => 49,
                _ => 50,
            };
            vec![
                fixed_op(code),
                field("public_key", TypeExpr::Named("PublicKey".into()), false),
                field("message", TypeExpr::Named("Bytes".into()), false),
            ]
        }
        "AssertMyCoinId" => vec![
            fixed_op(70),
            field("coin_id", TypeExpr::Named("Bytes32".into()), false),
        ],
        "AssertMyParentId" => vec![
            fixed_op(71),
            field("parent_id", TypeExpr::Named("Bytes32".into()), false),
        ],
        "AssertMyPuzzleHash" => vec![
            fixed_op(72),
            field("puzzle_hash", TypeExpr::Named("Bytes32".into()), false),
        ],
        "AssertMyAmount" => vec![
            fixed_op(73),
            field("amount", TypeExpr::Named("Int".into()), false),
        ],
        "AssertMyBirthSeconds" => vec![
            fixed_op(74),
            field("seconds", TypeExpr::Named("Int".into()), false),
        ],
        "AssertMyBirthHeight" => vec![
            fixed_op(75),
            field("height", TypeExpr::Named("Int".into()), false),
        ],
        "AssertEphemeral" => vec![fixed_op(76)],
        "AssertSecondsRelative" => vec![
            fixed_op(80),
            field("seconds", TypeExpr::Named("Int".into()), false),
        ],
        "AssertSecondsAbsolute" => vec![
            fixed_op(81),
            field("seconds", TypeExpr::Named("Int".into()), false),
        ],
        "AssertHeightRelative" => vec![
            fixed_op(82),
            field("height", TypeExpr::Named("Int".into()), false),
        ],
        "AssertHeightAbsolute" => vec![
            fixed_op(83),
            field("height", TypeExpr::Named("Int".into()), false),
        ],
        "AssertBeforeSecondsRelative" => vec![
            fixed_op(84),
            field("seconds", TypeExpr::Named("Int".into()), false),
        ],
        "AssertBeforeSecondsAbsolute" => vec![
            fixed_op(85),
            field("seconds", TypeExpr::Named("Int".into()), false),
        ],
        "AssertBeforeHeightRelative" => vec![
            fixed_op(86),
            field("height", TypeExpr::Named("Int".into()), false),
        ],
        "AssertBeforeHeightAbsolute" => vec![
            fixed_op(87),
            field("height", TypeExpr::Named("Int".into()), false),
        ],
        "Remark" => vec![
            fixed_op(1),
            field("rest", TypeExpr::Named("Any".into()), true),
        ],
        "Softfork" => vec![
            fixed_op(90),
            field("cost", TypeExpr::Named("Int".into()), false),
            field("rest", TypeExpr::Named("Any".into()), true),
        ],
        _ => return None,
    };
    Some(StructDecl {
        exported: false,
        is_linear: false,
        name: name.to_string(),
        fields,
        span: Span::default(),
    })
}

fn item_name(item: &Item) -> Option<&str> {
    match item {
        Item::Const(c) => Some(&c.name),
        Item::Struct(s) => Some(&s.name),
        Item::TypeAlias(t) => Some(&t.name),
        Item::Fn(f) => Some(&f.name),
        Item::Verify(_) | Item::Test(_) => None,
    }
}

fn item_is_exported(item: &Item) -> bool {
    match item {
        Item::Const(c) => c.exported,
        Item::Struct(s) => s.exported,
        Item::TypeAlias(t) => t.exported,
        Item::Fn(f) => f.exported,
        Item::Verify(_) | Item::Test(_) => false,
    }
}

fn set_item_name(item: &mut Item, new_name: String) {
    match item {
        Item::Const(c) => c.name = new_name,
        Item::Struct(s) => s.name = new_name,
        Item::TypeAlias(t) => t.name = new_name,
        Item::Fn(f) => f.name = new_name,
        Item::Verify(_) | Item::Test(_) => {}
    }
}

fn rewrite_type_symbols(ty: &mut TypeExpr, map: &BTreeMap<String, String>) {
    match ty {
        TypeExpr::Named(n) => {
            if let Some(mapped) = map.get(n) {
                *n = mapped.clone();
            }
        }
        TypeExpr::List(inner) => rewrite_type_symbols(inner, map),
        TypeExpr::Tuple(elems) | TypeExpr::Union(elems) => {
            for e in elems {
                rewrite_type_symbols(e, map);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                rewrite_type_symbols(&mut p.ty, map);
            }
            rewrite_type_symbols(ret, map);
        }
        TypeExpr::Nil | TypeExpr::Unit => {}
    }
}

fn rewrite_expr_symbols(
    expr: &mut Expr,
    map: &BTreeMap<String, String>,
    locals: &BTreeSet<String>,
) {
    match expr {
        Expr::Ident(name) => {
            if !locals.contains(name) {
                if let Some(mapped) = map.get(name) {
                    *name = mapped.clone();
                }
            }
        }
        Expr::Field { base, .. } => rewrite_expr_symbols(base, map, locals),
        Expr::Index { base, index } => {
            rewrite_expr_symbols(base, map, locals);
            rewrite_expr_symbols(index, map, locals);
        }
        Expr::Slice { base, start, end } => {
            rewrite_expr_symbols(base, map, locals);
            if let Some(s) = start {
                rewrite_expr_symbols(s, map, locals);
            }
            if let Some(e) = end {
                rewrite_expr_symbols(e, map, locals);
            }
        }
        Expr::Unary { expr: inner, .. } => rewrite_expr_symbols(inner, map, locals),
        Expr::IsType { expr: inner, ty } | Expr::Cast { expr: inner, ty } => {
            rewrite_expr_symbols(inner, map, locals);
            rewrite_type_symbols(ty, map);
        }
        Expr::Binary { left, right, .. } => {
            rewrite_expr_symbols(left, map, locals);
            rewrite_expr_symbols(right, map, locals);
        }
        Expr::Call { callee, args } => {
            if !locals.contains(callee) {
                if let Some(mapped) = map.get(callee) {
                    *callee = mapped.clone();
                }
            }
            for a in args {
                rewrite_expr_symbols(a, map, locals);
            }
        }
        Expr::Invoke { callee, args } => {
            rewrite_expr_symbols(callee, map, locals);
            for it in args {
                let (ListItem::Elem(e) | ListItem::Spread(e)) = it;
                rewrite_expr_symbols(e, map, locals);
            }
        }
        Expr::StructInit { name, fields } => {
            if let Some(mapped) = map.get(name) {
                *name = mapped.clone();
            }
            for (_, fe) in fields {
                rewrite_expr_symbols(fe, map, locals);
            }
        }
        Expr::ListLit(items) => {
            for it in items {
                let (ListItem::Elem(e) | ListItem::Spread(e)) = it;
                rewrite_expr_symbols(e, map, locals);
            }
        }
        Expr::Tuple(elems) => {
            for e in elems {
                rewrite_expr_symbols(e, map, locals);
            }
        }
        Expr::Block { stmts, expr: tail } => {
            let mut sub_locals = locals.clone();
            rewrite_stmts_symbols(stmts, map, &mut sub_locals);
            rewrite_expr_symbols(tail, map, &sub_locals);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            rewrite_expr_symbols(cond, map, locals);
            rewrite_expr_symbols(then_expr, map, locals);
            rewrite_expr_symbols(else_expr, map, locals);
        }
        Expr::ForFold {
            item_var,
            list_expr,
            acc_var,
            init_expr,
            body_stmts,
            result_expr,
        } => {
            rewrite_expr_symbols(list_expr, map, locals);
            rewrite_expr_symbols(init_expr, map, locals);
            let mut sub_locals = locals.clone();
            sub_locals.insert(item_var.clone());
            sub_locals.insert(acc_var.clone());
            rewrite_stmts_symbols(body_stmts, map, &mut sub_locals);
            rewrite_expr_symbols(result_expr, map, &sub_locals);
        }
        Expr::ForMap {
            item_var,
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
        } => {
            rewrite_expr_symbols(list_expr, map, locals);
            let mut sub_locals = locals.clone();
            sub_locals.insert(item_var.clone());
            if let Some(fc) = filter_cond {
                rewrite_expr_symbols(fc, map, &sub_locals);
            }
            rewrite_stmts_symbols(body_stmts, map, &mut sub_locals);
            rewrite_expr_symbols(result_expr, map, &sub_locals);
        }
        Expr::Lambda {
            params,
            ret_ty,
            body,
        } => {
            let mut sub_locals = locals.clone();
            for p in params {
                rewrite_type_symbols(&mut p.ty, map);
                sub_locals.insert(p.name.clone());
            }
            if let Some(rt) = ret_ty {
                rewrite_type_symbols(rt, map);
            }
            rewrite_expr_symbols(body, map, &sub_locals);
        }
        _ => {}
    }
}

fn rewrite_stmts_symbols(
    stmts: &mut [Stmt],
    map: &BTreeMap<String, String>,
    locals: &mut BTreeSet<String>,
) {
    for st in stmts {
        match st {
            Stmt::Let {
                name, ty, value, ..
            } => {
                rewrite_expr_symbols(value, map, locals);
                if let Some(t) = ty {
                    rewrite_type_symbols(t, map);
                }
                locals.insert(name.clone());
            }
            Stmt::LetStructDestructure {
                struct_name,
                bindings,
                value,
                ..
            } => {
                rewrite_expr_symbols(value, map, locals);
                if let Some(mapped) = map.get(struct_name) {
                    *struct_name = mapped.clone();
                }
                for (_, alias) in bindings {
                    locals.insert(alias.clone());
                }
            }
            Stmt::Prove { expr, .. }
            | Stmt::Emit {
                condition: expr, ..
            }
            | Stmt::Assert { cond: expr, .. }
            | Stmt::Expr(expr) => rewrite_expr_symbols(expr, map, locals),
            Stmt::Consume { args, .. } => {
                for a in args {
                    rewrite_expr_symbols(a, map, locals);
                }
            }
            Stmt::Return {
                value: Some(expr), ..
            } => rewrite_expr_symbols(expr, map, locals),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                rewrite_expr_symbols(cond, map, locals);
                let mut t_loc = locals.clone();
                rewrite_stmts_symbols(then_branch, map, &mut t_loc);
                if let Some(eb) = else_branch {
                    let mut e_loc = locals.clone();
                    rewrite_stmts_symbols(eb, map, &mut e_loc);
                }
            }
            Stmt::Fail { .. } | Stmt::Return { value: None, .. } => {}
        }
    }
}

fn rewrite_item_symbols(item: &mut Item, map: &BTreeMap<String, String>) {
    match item {
        Item::Const(c) => {
            rewrite_type_symbols(&mut c.ty, map);
            rewrite_expr_symbols(&mut c.value, map, &BTreeSet::new());
        }
        Item::Struct(s) => {
            let mut field_locals = BTreeSet::new();
            for sf in &mut s.fields {
                if !sf.is_ghost {
                    field_locals.insert(sf.name.clone());
                }
                if let Some(t) = &mut sf.ty {
                    rewrite_type_symbols(t, map);
                }
                if let Some(fv) = &mut sf.fixed_value {
                    rewrite_expr_symbols(fv, map, &BTreeSet::new());
                }
            }
            for sf in &mut s.fields {
                if let Some(inv) = &mut sf.ghost_invariant {
                    rewrite_expr_symbols(inv, map, &field_locals);
                }
            }
        }
        Item::TypeAlias(ta) => rewrite_type_symbols(&mut ta.target, map),
        Item::Fn(f) => {
            let mut locals = BTreeSet::new();
            for p in &mut f.params {
                rewrite_type_symbols(&mut p.ty, map);
                locals.insert(p.name.clone());
            }
            if let Some(rt) = &mut f.ret_ty {
                rewrite_type_symbols(rt, map);
            }
            for req in &mut f.requires {
                rewrite_expr_symbols(req, map, &locals);
            }
            if let Some(dec) = &mut f.decreases {
                rewrite_expr_symbols(dec, map, &locals);
            }
            let mut ens_locals = locals.clone();
            ens_locals.insert("result".to_string());
            for ens in &mut f.ensures {
                rewrite_expr_symbols(ens, map, &ens_locals);
            }
            rewrite_stmts_symbols(&mut f.body, map, &mut locals);
        }
        Item::Verify(_) | Item::Test(_) => {}
    }
}

#[derive(Debug, Clone)]
enum ImportSelector {
    AllExported,
    Symbols(BTreeSet<String>),
}

/// Parse a `.blue` file and transitively merge items from relative `import` modules,
/// isolating private (`!exported`) & unselected symbols via `__priv_<stem>__<name>` namespace mangling (`MOD-01`).
pub fn load_module_with_imports(file: &Path) -> Result<Module, String> {
    let base_dir = file.parent().unwrap_or_else(|| Path::new("."));
    let src = fs::read_to_string(file).map_err(|e| format!("read {}: {e}", file.display()))?;
    let raw_root = Parser::parse_source(&src)
        .map_err(|e| format!("parse error in {}: {e}", file.display()))?;
    let root = match blue_syntax::expand_std_imports(&raw_root)? {
        Some(expanded) => expanded,
        None => raw_root,
    };
    if root.imports.is_empty() {
        return Ok(root);
    }

    let mut active_chain = BTreeSet::new();
    if let Ok(canon) = file.canonicalize() {
        active_chain.insert(canon);
    } else {
        active_chain.insert(file.to_path_buf());
    }

    let mut loaded_modules: BTreeMap<PathBuf, Vec<Item>> = BTreeMap::new();
    let dep_items = resolve_imports_for_module(
        base_dir,
        &root.imports,
        &mut active_chain,
        &mut loaded_modules,
    )?;

    let mut defined_names: BTreeSet<String> = root
        .items
        .iter()
        .filter_map(|it| item_name(it).map(str::to_string))
        .collect();

    let mut merged_items = Vec::new();
    for it in dep_items {
        if let Some(n) = item_name(&it) {
            if defined_names.insert(n.to_string()) {
                merged_items.push(it);
            }
        }
    }
    merged_items.extend(root.items);

    Ok(Module {
        is_total: root.is_total,
        is_pqc_strict: root.is_pqc_strict,
        imports: Vec::new(),
        items: merged_items,
    })
}

fn resolve_imports_for_module(
    base_dir: &Path,
    imports: &[String],
    active_chain: &mut BTreeSet<PathBuf>,
    cache: &mut BTreeMap<PathBuf, Vec<Item>>,
) -> Result<Vec<Item>, String> {
    // Group selectors by target module stem in declaration order
    let mut stem_order: Vec<String> = Vec::new();
    let mut selectors: BTreeMap<String, ImportSelector> = BTreeMap::new();

    for imp in imports {
        let mut parts = imp.splitn(2, "::");
        let raw_stem = parts.next().unwrap_or("").trim();
        let stem = raw_stem.split('.').next().unwrap_or(raw_stem).trim();
        if stem.is_empty() {
            continue;
        }
        if stem.contains('/') || stem.contains('\\') || stem == ".." {
            return Err(format!("invalid import path '{imp}': traversal outside module directory is forbidden"));
        }
        if !selectors.contains_key(stem) {
            stem_order.push(stem.to_string());
        }
        let sel_part = parts.next().map(str::trim);
        match sel_part {
            None | Some("*") => {
                selectors.insert(stem.to_string(), ImportSelector::AllExported);
            }
            Some(sym_spec) => {
                let cleaned = sym_spec.trim_matches(|c| c == '{' || c == '}');
                for tok in cleaned.split(',') {
                    let sym = tok.trim();
                    if sym.is_empty() {
                        continue;
                    }
                    if sym == "*" {
                        selectors.insert(stem.to_string(), ImportSelector::AllExported);
                    } else {
                        match selectors.entry(stem.to_string()) {
                            std::collections::btree_map::Entry::Occupied(mut e) => {
                                if let ImportSelector::Symbols(set) = e.get_mut() {
                                    set.insert(sym.to_string());
                                }
                            }
                            std::collections::btree_map::Entry::Vacant(v) => {
                                let mut s = BTreeSet::new();
                                s.insert(sym.to_string());
                                v.insert(ImportSelector::Symbols(s));
                            }
                        }
                    }
                }
            }
        }
    }

    let mut out = Vec::new();
    let mut explicit_imported_from: BTreeMap<String, String> = BTreeMap::new();

    for stem in stem_order {
        let candidate = base_dir.join(format!("{stem}.blue"));
        if !candidate.exists() {
            return Err(format!(
                "cannot resolve imported module '{stem}' (expected {})",
                candidate.display()
            ));
        }
        let key = candidate
            .canonicalize()
            .unwrap_or_else(|_| candidate.clone());
        if active_chain.contains(&key) {
            continue;
        }
        if !cache.contains_key(&key) {
            active_chain.insert(key.clone());
            let src = fs::read_to_string(&candidate)
                .map_err(|e| format!("read imported {}: {e}", candidate.display()))?;
            let raw_parsed = Parser::parse_source(&src)
                .map_err(|e| format!("parse error in imported {}: {e}", candidate.display()))?;
            let parsed = match blue_syntax::expand_std_imports(&raw_parsed)? {
                Some(expanded) => expanded,
                None => raw_parsed,
            };
            let mut mod_items = if !parsed.imports.is_empty() {
                resolve_imports_for_module(base_dir, &parsed.imports, active_chain, cache)?
            } else {
                Vec::new()
            };
            // Namespace-mangle all private (`!exported`) items defined inside `stem`!
            let mut priv_rename = BTreeMap::new();
            let mut local_items = Vec::new();
            let dep_is_total = parsed.is_total;
            for mut item in parsed.items {
                let keep = match &mut item {
                    Item::Const(_) | Item::Struct(_) | Item::TypeAlias(_) => true,
                    Item::Fn(f) if !f.is_puzzle => {
                        if dep_is_total && !f.is_partial {
                            f.is_total = true;
                        }
                        true
                    }
                    _ => false,
                };
                if keep {
                    if let Some(n) = item_name(&item) {
                        if !item_is_exported(&item) {
                            priv_rename.insert(n.to_string(), format!("__priv_{stem}__{n}"));
                        }
                    }
                    local_items.push(item);
                }
            }
            if !priv_rename.is_empty() {
                for it in &mut local_items {
                    if let Some(old_n) = item_name(it).map(str::to_string) {
                        if let Some(new_n) = priv_rename.get(&old_n) {
                            set_item_name(it, new_n.clone());
                        }
                    }
                    rewrite_item_symbols(it, &priv_rename);
                }
            }
            mod_items.extend(local_items);
            active_chain.remove(&key);
            cache.insert(key.clone(), mod_items);
        }

        let mut mod_items = cache[&key].clone();
        if let Some(ImportSelector::Symbols(wanted)) = selectors.get(&stem) {
            // Verify every explicitly requested symbol is actually exported by `stem`!
            for sym in wanted {
                let exists_exported = mod_items
                    .iter()
                    .any(|it| item_is_exported(it) && item_name(it) == Some(sym.as_str()));
                if !exists_exported {
                    return Err(format!(
                        "cannot import '{sym}' from '{stem}': symbol does not exist or is not declared `export`"
                    ));
                }
                if let Some(prev_mod) = explicit_imported_from.insert(sym.clone(), stem.clone()) {
                    if prev_mod != stem {
                        return Err(format!(
                            "ambiguous import of '{sym}' from both '{prev_mod}' and '{stem}'"
                        ));
                    }
                }
            }
            // Mangle unselected exported items in `mod_items` so selective `import foo::Bar;` exposes ONLY `Bar`!
            let mut unselected_map = BTreeMap::new();
            for it in &mod_items {
                if let Some(n) = item_name(it) {
                    if !n.starts_with("__priv_") && !wanted.contains(n) {
                        unselected_map.insert(n.to_string(), format!("__priv_{stem}__{n}"));
                    }
                }
            }
            if !unselected_map.is_empty() {
                for it in &mut mod_items {
                    if let Some(old_n) = item_name(it).map(str::to_string) {
                        if let Some(new_n) = unselected_map.get(&old_n) {
                            set_item_name(it, new_n.clone());
                        }
                    }
                    rewrite_item_symbols(it, &unselected_map);
                }
            }
        }
        out.extend(mod_items);
    }

    Ok(out)
}

/// Full compilation pipeline: Type/Effect/Linear Check -> Z3 Verify & Crash-Subsumption ->
/// Fast VCGen totality & contract check for a module without running full CLVM codegen or E-Graph saturation.
/// Used by `blue-migrate` to automatically promote migrated modules or functions to `#![total]` / `#[total]`.
pub fn check_module_totality(module: &Module) -> Result<(), String> {
    let std_storage;
    let module = match blue_syntax::expand_std_imports(module)? {
        Some(expanded) => {
            std_storage = expanded;
            &std_storage
        }
        None => module,
    };
    let checked_summary = check_module(module).map_err(|errs| errs.join("\n"))?;
    let mut consts = builtin_constants();
    let mut byte_consts = builtin_byte_const_set();
    for item in &module.items {
        if let Item::Const(c) = item {
            if is_named_bytes_type(&c.ty) {
                byte_consts.insert(c.name.clone());
            }
            let val = match (&c.ty, &c.value) {
                (TypeExpr::Named(n), Expr::Int(v))
                    if (n == "Bytes" || n == "Bytes32" || n == "Bytes48") && *v >= 128 =>
                {
                    encode_unsigned_big_endian_bytes(*v as u128)
                }
                _ => eval_const_expr_typed(&c.value, &consts, &byte_consts).ok_or_else(|| {
                    format!("const '{}' is not a compile-time constant", c.name)
                })?,
            };
            consts.insert(c.name.clone(), val);
        }
    }
    let solver = Z3Solver::new();
    let _ = vcgen::verify_module_functions(
        module,
        &consts,
        &checked_summary.struct_defs,
        &solver,
    )?;
    Ok(())
}

/// HIR Destination-Passing & Constant Folding -> CLVM Lowering -> E-Graph Superoptimization.
pub fn compile_module(
    module_name: &str,
    module: &Module,
    opt_config: OptConfig,
) -> Result<CompiledModule, String> {
    compile_module_with_mode(module_name, module, opt_config, true)
}

/// Compile a module with full static type/effect/linearity checks, `D4` crash-subsumption,
/// and e-graph superoptimization (producing bit-for-bit identical CLVM bytecode and `mod_hash`),
/// skipping function VCGen and per-puzzle relational translation validation (for fast `--target hf2`
/// byte-savings hints and interactive execution tracing).
pub fn compile_module_bytecode_only(
    module_name: &str,
    module: &Module,
    opt_config: OptConfig,
) -> Result<CompiledModule, String> {
    compile_module_with_mode(module_name, module, opt_config, false)
}

fn compile_module_with_mode(
    module_name: &str,
    module: &Module,
    opt_config: OptConfig,
    run_full_proofs: bool,
) -> Result<CompiledModule, String> {
    let std_storage;
    let module = match blue_syntax::expand_std_imports(module)? {
        Some(expanded) => {
            std_storage = expanded;
            &std_storage
        }
        None => module,
    };
    // 1. Static Type, `needs`/`fails` Effect, & Linear Capability Check (`D5`)
    let checked_summary = check_module(module).map_err(|errs| errs.join("\n"))?;

    // 2. Evaluate all compile-time `const` declarations (including partial `sha256tree` folding)
    let mut consts = builtin_constants();
    let mut const_types = builtin_const_type_map();
    let mut byte_consts = builtin_byte_const_set();
    for item in &module.items {
        if let Item::Const(c) = item {
            if is_named_bytes_type(&c.ty) {
                byte_consts.insert(c.name.clone());
            }
            const_types.insert(c.name.clone(), c.ty.clone());
            let val = match (&c.ty, &c.value) {
                (TypeExpr::Named(n), Expr::Int(v))
                    if (n == "Bytes" || n == "Bytes32" || n == "Bytes48") && *v >= 128 =>
                {
                    encode_unsigned_big_endian_bytes(*v as u128)
                }
                _ => eval_const_expr_typed(&c.value, &consts, &byte_consts).ok_or_else(|| {
                    format!(
                        "const '{}' at line {} could not be folded at compile time",
                        c.name, c.span.line
                    )
                })?,
            };
            consts.insert(c.name.clone(), val);
        }
    }

    // 3. Run Z3 Formal Verification over all `verify` blocks + Function-Level VCGen (`requires`/`ensures`/`ghost`/`prove!`/`#[total]`)
    let solver = Z3Solver::new();
    let mut z3_outcomes = Vec::new();
    let mut trust_axioms = Vec::new();
    if run_full_proofs {
        let mut verify_obs = Vec::new();
        for item in &module.items {
            if let Item::Verify(v) = item {
                verify_obs.push(vcgen::lower_verify_decl_v014(
                    v,
                    module,
                    &consts,
                    &checked_summary.struct_defs,
                )?);
            }
        }
        for outcome in solver.verify_batch(&verify_obs) {
            if let VerifyOutcome::Counterexample { obligation, model } = &outcome {
                return Err(format!(
                    "Z3 Formal Verification FAILED for '{obligation}':\nCounterexample:\n{model}"
                ));
            }
            z3_outcomes.push(outcome);
        }
        let (fn_vc_outcomes, fn_axioms) = vcgen::verify_module_functions(
            module,
            &consts,
            &checked_summary.struct_defs,
            &solver,
        )?;
        z3_outcomes.extend(fn_vc_outcomes);
        trust_axioms = fn_axioms;
    }

    // 4. Collect function table and locate primary `#[puzzle]` entrypoint (falling back to a sole `export fn` for library modules like `shrincs_lib`)
    let mut fns = BTreeMap::new();
    let mut puzzle_fn: Option<FnDecl> = None;
    let mut exported_fns: Vec<FnDecl> = Vec::new();
    for item in &module.items {
        if let Item::Fn(f) = item {
            if f.is_spec {
                continue;
            }
            fns.insert(f.name.clone(), f.clone());
            if f.is_puzzle {
                puzzle_fn = Some(f.clone());
            } else if f.exported {
                exported_fns.push(f.clone());
            }
        }
    }
    if puzzle_fn.is_none() && exported_fns.len() == 1 {
        let mut sole = exported_fns.pop().unwrap();
        sole.is_puzzle = true;
        puzzle_fn = Some(sole);
    }
    let puzzle_fn = puzzle_fn.ok_or_else(|| {
        format!("module '{module_name}' contains no `#[puzzle]` or `export fn main` entrypoint")
    })?;

    // Closures: validate BLS point literals, then inline `let f = fn(..) => ..; f(x)` call sites.
    validate_bls_literals_in_module(
        module,
        &consts,
        &byte_consts,
        &checked_summary.struct_defs,
        &fns,
    )?;
    let mut puzzle_fn = puzzle_fn;
    let cost_puzzle_snapshot = puzzle_fn.clone();
    let cost_fns_snapshot = fns.clone();
    let curried_preconditions = vcgen::partition_puzzle_requires(&mut puzzle_fn);
    fns.insert(puzzle_fn.name.clone(), puzzle_fn.clone());
    let mut lambda_inline_counter = 0usize;
    closures::inline_direct_lambda_calls(&mut puzzle_fn.body, &mut lambda_inline_counter);
    for f in fns.values_mut() {
        closures::inline_direct_lambda_calls(&mut f.body, &mut lambda_inline_counter);
    }

    prune_unreachable_fns(&puzzle_fn, &mut fns);
    inline_mutual_recursive_helpers(&mut fns);
    prune_unreachable_fns(&puzzle_fn, &mut fns);
    let total_curry_args: usize = fns
        .values()
        .map(|f| count_curry_args_in_stmts(&f.body))
        .sum();

    // Partition curried vs solution params
    // (If any param has `#[curried]`, use explicit flags; otherwise all non-curried params form the flat spine)
    let any_explicit_curry = puzzle_fn.params.iter().any(|p| p.is_curried);
    let (curried_params, solution_params): (Vec<Param>, Vec<Param>) = if any_explicit_curry {
        puzzle_fn.params.iter().cloned().partition(|p| p.is_curried)
    } else {
        (Vec::new(), puzzle_fn.params.clone())
    };
    let untrusted_solution_vars: BTreeSet<String> =
        solution_params.iter().map(|p| p.name.clone()).collect();
    let canonical_int_vars =
        compute_canonical_int_vars(&puzzle_fn, &fns, &consts, &byte_consts);

    // 5. Lower `#[puzzle]` to CLVM with Z3 crash-subsumption guard erasure & destination-passing `needs`,
    //    evaluating exact post-egraph cost delta across `{inline curry, Q_CURRY}` x `{pooled sha256tree, type-unrolled tree_hash}`!
    let mut modes: Vec<(bool, bool)> = vec![(false, false), (false, true)];
    if total_curry_args >= 1 {
        modes.push((true, false));
        modes.push((true, true));
    }

    type CandidateBundle = (
        ClvmExpr,
        ClvmExpr,
        blue_egraph::SuperoptStats,
        Vec<String>,
        Vec<VerifyOutcome>,
        u64,
    );
    let mut best_bundle: Option<CandidateBundle> = None;

    for (use_q_curry, unroll_th) in modes {
        let mut cand_outcomes = z3_outcomes.clone();
        let mut lowerer = ClvmLowerer {
            consts: &consts,
            const_types: &const_types,
            byte_consts: &byte_consts,
            structs: &checked_summary.struct_defs,
            fns: &fns,
            use_q_curry_combinator: use_q_curry,
            unroll_structural_tree_hash: unroll_th,
            solver: &solver,
            crash_subsumed_guards: Vec::new(),
            z3_outcomes: &mut cand_outcomes,
            target: opt_config.target,
            lambda_counter: 0,
            untrusted_solution_vars: untrusted_solution_vars.clone(),
            canonical_int_vars: canonical_int_vars.clone(),
            active_fn_stack: Vec::new(),
            lowered_node_count: 0,
        };
        let raw_cand = lowerer.lower_puzzle_entrypoint(&puzzle_fn)?;
        let guards_cand = lowerer.crash_subsumed_guards;
        let (opt_cand, stats_cand) = superoptimize_clvm(&raw_cand, opt_config);
        let (_, cand_pairs) = opt_cand.count_nodes();
        let cand_bytes = opt_cand.serialized_len() as u64;
        // Favor inline over Q_CURRY on tiny <= 3-byte ties
        let tie_penalty = if use_q_curry {
            3 * opt_config.byte_weight
        } else {
            0
        };
        let score = cand_bytes * opt_config.byte_weight.max(1)
            + (cand_pairs as u64) * opt_config.exec_weight
            + tie_penalty;

        if best_bundle.as_ref().is_none_or(|b| score < b.5) {
            best_bundle = Some((
                raw_cand,
                opt_cand,
                stats_cand,
                guards_cand,
                cand_outcomes,
                score,
            ));
        }
    }

    let (raw_clvm, opt_clvm, superopt_stats, crash_subsumed_guards, final_z3_outcomes, _) =
        best_bundle.unwrap();

    let clvm_bytes = opt_clvm.to_bytes()?;
    let puzzle_bytes = clvm_bytes.len();

    // Enforce symbolic worst-case `#[max_cost(N)]` mempool ceiling (`D11` & `v0.14.0`)
    let symbolic_max_cost = vcgen::compute_symbolic_max_cost(
        &cost_puzzle_snapshot,
        &cost_fns_snapshot,
        &consts,
        puzzle_bytes,
        module.is_total,
        opt_config.target,
    )?;
    if let Some(ceiling) = puzzle_fn.max_cost {
        let min_byte_cost = (puzzle_bytes as u64) * COST_PER_BYTE;
        let worst_exec = symbolic_max_cost.saturating_sub(min_byte_cost);
        if symbolic_max_cost > ceiling {
            return Err(format!(
                "#[max_cost({ceiling})] violated on '{}': symbolic worst-case mempool cost is {symbolic_max_cost} (byte_cost={min_byte_cost} [{puzzle_bytes} B * {COST_PER_BYTE}] + worst_path_exec_cost={worst_exec} on target={})",
                puzzle_fn.name,
                opt_config.target.tag()
            ));
        }
    }

    let clvm_hex = hex::encode(&clvm_bytes);
    let mod_hash = hex::encode(opt_clvm.sha256tree());
    let (atoms_count, pairs_count) = opt_clvm.count_nodes();

    let translation_receipt = if run_full_proofs {
        solver.prove_relational_translation_validation(
            module_name,
            &mod_hash,
            &raw_clvm,
            &opt_clvm,
            superopt_stats.lazy_ifs_lowered_to_strict,
            superopt_stats.spine_reconstructions_fused,
            superopt_stats.const_prefixes_coalesced,
            trust_axioms,
        )?
    } else {
        solver.prove_translation_validation(
            module_name,
            &mod_hash,
            superopt_stats.lazy_ifs_lowered_to_strict,
            superopt_stats.spine_reconstructions_fused,
            superopt_stats.const_prefixes_coalesced,
        )?
    };

    let delegates_arbitrary_conditions = puzzle_has_dynamic_delegation(&puzzle_fn);
    let (quantum_posture, uses_shrincs) =
        classify_module_quantum_posture(module, &puzzle_fn, &curried_params, &solution_params);

    Ok(CompiledModule {
        module_name: module_name.to_string(),
        puzzle_fn_name: puzzle_fn.name.clone(),
        abi: puzzle_fn.abi,
        target: opt_config.target,
        delegates_arbitrary_conditions,
        quantum_posture,
        uses_shrincs,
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
        curried_preconditions,
        max_cost: puzzle_fn.max_cost,
        symbolic_max_cost,
        z3_outcomes: final_z3_outcomes,
        crash_subsumed_guards,
        lazy_ifs_lowered: superopt_stats.lazy_ifs_lowered_to_strict,
        const_prefixes_coalesced: superopt_stats.const_prefixes_coalesced,
        translation_receipt,
        checked_summary,
    })
}

/// Synthesizes structurally valid `(curried_args, solution_expr)` matching a compiled
/// `.blue` puzzle's `#[curried]` and runtime solution parameter AST signatures so direct
/// puzzle traces never fail with `PathIntoAtom` when no manual solution hex is provided.
pub fn synthesize_direct_trace_inputs(
    module: &Module,
    compiled: &CompiledModule,
) -> (Vec<ClvmExpr>, ClvmExpr) {
    let mut aliases = BTreeMap::new();
    let mut consts = builtin_constants();
    let mut param_cast_hints = BTreeMap::new();

    fn collect_cast_hints_in_expr(e: &Expr, out: &mut BTreeMap<String, TypeExpr>) {
        match e {
            Expr::Cast { expr, ty } => {
                if let Expr::Ident(name) = expr.as_ref() {
                    out.entry(name.clone()).or_insert_with(|| ty.clone());
                }
                collect_cast_hints_in_expr(expr, out);
            }
            Expr::Call { args, .. } | Expr::Tuple(args) => {
                for a in args {
                    collect_cast_hints_in_expr(a, out);
                }
            }
            Expr::ListLit(items) => {
                for it in items {
                    match it {
                        ListItem::Elem(a) | ListItem::Spread(a) => {
                            collect_cast_hints_in_expr(a, out);
                        }
                    }
                }
            }
            Expr::Invoke { callee, args } => {
                collect_cast_hints_in_expr(callee, out);
                for it in args {
                    match it {
                        ListItem::Elem(a) | ListItem::Spread(a) => {
                            collect_cast_hints_in_expr(a, out);
                        }
                    }
                }
            }
            Expr::StructInit { fields, .. } => {
                for (_, fe) in fields {
                    collect_cast_hints_in_expr(fe, out);
                }
            }
            Expr::Binary { left, right, .. } => {
                collect_cast_hints_in_expr(left, out);
                collect_cast_hints_in_expr(right, out);
            }
            Expr::Unary { expr: inner, .. }
            | Expr::Field { base: inner, .. }
            | Expr::IsType { expr: inner, .. } => {
                collect_cast_hints_in_expr(inner, out);
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                collect_cast_hints_in_expr(cond, out);
                collect_cast_hints_in_expr(then_expr, out);
                collect_cast_hints_in_expr(else_expr, out);
            }
            Expr::Block { stmts, expr } => {
                collect_cast_hints_in_stmts(stmts, out);
                collect_cast_hints_in_expr(expr, out);
            }
            _ => {}
        }
    }

    fn collect_cast_hints_in_stmts(stmts: &[Stmt], out: &mut BTreeMap<String, TypeExpr>) {
        for s in stmts {
            match s {
                Stmt::Let { value, .. } => collect_cast_hints_in_expr(value, out),
                Stmt::Return { value: Some(v), .. }
                | Stmt::Emit { condition: v, .. }
                | Stmt::Expr(v) => {
                    collect_cast_hints_in_expr(v, out);
                }
                Stmt::Assert { cond, .. } => collect_cast_hints_in_expr(cond, out),
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    collect_cast_hints_in_expr(cond, out);
                    collect_cast_hints_in_stmts(then_branch, out);
                    if let Some(eb) = else_branch {
                        collect_cast_hints_in_stmts(eb, out);
                    }
                }
                _ => {}
            }
        }
    }

    for item in &module.items {
        match item {
            Item::TypeAlias(ta) => {
                aliases.insert(ta.name.clone(), ta.target.clone());
            }
            Item::Const(c) => {
                if let Some(v) = eval_const_expr(&c.value, &consts) {
                    consts.insert(c.name.clone(), v);
                }
            }
            Item::Fn(f) if f.name == compiled.puzzle_fn_name => {
                collect_cast_hints_in_stmts(&f.body, &mut param_cast_hints);
            }
            _ => {}
        }
    }

    let self_mod_hash_bytes = hex::decode(&compiled.mod_hash)
        .ok()
        .filter(|b| b.len() == 32)
        .unwrap_or_else(|| vec![0x11; 32]);

    struct SynthCtx<'a> {
        structs: &'a BTreeMap<String, StructDecl>,
        aliases: &'a BTreeMap<String, TypeExpr>,
        consts: &'a BTreeMap<String, ClvmExpr>,
        param_cast_hints: &'a BTreeMap<String, TypeExpr>,
        self_mod_hash: Vec<u8>,
    }

    fn callable_inner_puzzle() -> ClvmExpr {
        // `(q . ((51 0x2222... 1)))` — valid quoted inner puzzle emitting a 1-mojo odd CREATE_COIN
        ClvmExpr::quote(ClvmExpr::list([ClvmExpr::list([
            ClvmExpr::int(51),
            ClvmExpr::Atom(vec![0x22; 32]),
            ClvmExpr::int(1),
        ])]))
    }

    fn deep_dummy_tree(depth: usize) -> ClvmExpr {
        if depth == 0 {
            ClvmExpr::Atom(vec![0x22; 32])
        } else {
            let sub = deep_dummy_tree(depth - 1);
            ClvmExpr::improper_list([sub.clone(), sub.clone(), sub.clone()], sub)
        }
    }

    fn synth_int_by_name(hint: &str) -> i128 {
        let h = hint.to_ascii_lowercase();
        if h.contains("exp") || h.contains("end") || h.contains("deadline") || h.contains("unlock")
        {
            2_000_000_000
        } else if h.contains("now") || h.contains("time") || h.contains("start") {
            1_750_000_000
        } else if h.contains("bid") || h.contains("new_amount") {
            12_000
        } else if h.contains("my_amount")
            || h.contains("balance")
            || h.contains("total")
            || h.contains("principal")
            || h.contains("reserve")
        {
            1_000
        } else if h.contains("payout")
            || h.contains("to_pay")
            || h.contains("share")
            || h.contains("amount")
            || h.contains("price")
            || h.contains("fee")
        {
            100
        } else if h.contains("dir") || h.contains("index") || h.contains("offset") {
            0
        } else {
            1
        }
    }

    fn synth_ty(ctx: &SynthCtx<'_>, ty: &TypeExpr, hint: &str, depth: usize) -> ClvmExpr {
        if depth > 6 {
            return ClvmExpr::nil();
        }
        let h = hint.to_ascii_lowercase();
        match ty {
            TypeExpr::Nil | TypeExpr::Unit => ClvmExpr::nil(),
            TypeExpr::Fn { .. } => callable_inner_puzzle(),
            TypeExpr::Tuple(elems) => {
                if elems.is_empty() {
                    ClvmExpr::nil()
                } else {
                    let mut built: Vec<ClvmExpr> = elems
                        .iter()
                        .enumerate()
                        .map(|(i, t)| synth_ty(ctx, t, &format!("{hint}_{i}"), depth + 1))
                        .collect();
                    let last = built.pop().unwrap();
                    ClvmExpr::improper_list(built, last)
                }
            }
            TypeExpr::List(inner) => {
                if depth <= 2
                    && (h.contains("payment")
                        || h.contains("output")
                        || h.contains("payout")
                        || h.contains("split"))
                {
                    ClvmExpr::list([synth_ty(ctx, inner, &format!("{hint}_item"), depth + 1)])
                } else {
                    ClvmExpr::nil()
                }
            }
            TypeExpr::Union(variants) => {
                for v in variants {
                    if !matches!(v, TypeExpr::Nil | TypeExpr::Unit) {
                        return synth_ty(ctx, v, hint, depth + 1);
                    }
                }
                ClvmExpr::nil()
            }
            TypeExpr::Named(name) => {
                if let Some(target) = ctx.aliases.get(name) {
                    return synth_ty(ctx, target, hint, depth + 1);
                }
                match name.as_str() {
                    "Int" | "MojoBalance" => ClvmExpr::int(synth_int_by_name(hint)),
                    "Bool" => ClvmExpr::int(if h.contains("hidden") || h.contains("revoke") {
                        0
                    } else {
                        1
                    }),
                    "Bytes32" => {
                        if h.contains("mod_hash") && !h.contains("hash_hash") {
                            ClvmExpr::Atom(ctx.self_mod_hash.clone())
                        } else if h.contains("hash_hash") {
                            ClvmExpr::Atom(
                                ClvmExpr::Atom(ctx.self_mod_hash.clone())
                                    .sha256tree()
                                    .to_vec(),
                            )
                        } else {
                            ClvmExpr::Atom(vec![0x22; 32])
                        }
                    }
                    "Bytes48" => ClvmExpr::Atom(vec![0x88; 48]),
                    "PublicKey" | "G1Element" => ClvmExpr::Atom(
                        hex::decode(
                            "97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb",
                        )
                        .unwrap(),
                    ),
                    "K1PublicKey" | "R1PublicKey" => {
                        let mut pk = vec![0x02];
                        pk.extend_from_slice(&[0x55; 32]);
                        ClvmExpr::Atom(pk)
                    }
                    "K1Signature" | "R1Signature" => ClvmExpr::Atom(vec![0x33; 64]),
                    "Signature" | "G2Element" => ClvmExpr::Atom(
                        hex::decode(
                            "93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8",
                        )
                        .unwrap(),
                    ),
                    "Bytes" | "String" => ClvmExpr::Atom(b"blue".to_vec()),
                    "Program" => callable_inner_puzzle(),
                    "SingletonLineage" => ClvmExpr::list([
                        ClvmExpr::Atom(vec![0x11; 32]),
                        ClvmExpr::Atom(vec![0x22; 32]),
                        ClvmExpr::int(1),
                    ]),
                    "Condition" => ClvmExpr::list([
                        ClvmExpr::int(51),
                        ClvmExpr::Atom(vec![0x22; 32]),
                        ClvmExpr::int(1),
                    ]),
                    "Any" => {
                        if let Some(cast_ty) = ctx.param_cast_hints.get(hint) {
                            return synth_ty(ctx, cast_ty, hint, depth + 1);
                        }
                        if (h.contains("puzzle")
                            || h.contains("prog")
                            || h.contains("tail")
                            || h.contains("reveal")
                            || h.contains("finalizer")
                            || h.contains("member"))
                            && !h.contains("hash")
                            && !h.contains("sol")
                        {
                            callable_inner_puzzle()
                        } else if h.contains("truth")
                            || h.contains("ephemeral")
                            || h.contains("state")
                            || h.contains("args")
                            || h.contains("proof")
                        {
                            deep_dummy_tree(3)
                        } else {
                            ClvmExpr::nil()
                        }
                    }
                    other => {
                        if let Some(sd) = ctx.structs.get(other) {
                            build_struct_expr(ctx, &sd.fields, depth + 1)
                        } else {
                            ClvmExpr::nil()
                        }
                    }
                }
            }
        }
    }

    fn build_struct_expr(
        ctx: &SynthCtx<'_>,
        fields: &[StructField],
        depth: usize,
    ) -> ClvmExpr {
        let runtime_fields: Vec<&StructField> = fields.iter().filter(|f| !f.is_ghost).collect();
        if runtime_fields.is_empty() {
            return ClvmExpr::nil();
        }
        let mut vals = Vec::with_capacity(runtime_fields.len());
        for f in &runtime_fields {
            let v = if let Some(fixed) = &f.fixed_value {
                eval_const_expr(fixed, ctx.consts).unwrap_or_else(ClvmExpr::nil)
            } else if let Some(fty) = &f.ty {
                synth_ty(ctx, fty, &f.name, depth + 1)
            } else {
                ClvmExpr::nil()
            };
            vals.push(v);
        }
        if runtime_fields.last().is_some_and(|f| f.is_rest_spread) && !vals.is_empty() {
            let tail = vals.pop().unwrap();
            ClvmExpr::improper_list(vals, tail)
        } else {
            ClvmExpr::list(vals)
        }
    }

    fn build_param_list(ctx: &SynthCtx<'_>, params: &[Param]) -> (Vec<ClvmExpr>, ClvmExpr) {
        if params.is_empty() {
            return (Vec::new(), ClvmExpr::nil());
        }
        let mut vals: Vec<ClvmExpr> = params
            .iter()
            .map(|p| synth_ty(ctx, &p.ty, &p.name, 0))
            .collect();
        let list_expr = if params.last().is_some_and(|p| p.is_rest_spread) {
            let mut head = vals.clone();
            let tail = head.pop().unwrap();
            ClvmExpr::improper_list(head, tail)
        } else {
            ClvmExpr::list(vals.clone())
        };
        if params.last().is_some_and(|p| p.is_rest_spread) && vals.last().is_some_and(ClvmExpr::is_nil)
        {
            vals.pop();
        }
        (vals, list_expr)
    }

    let ctx = SynthCtx {
        structs: &compiled.checked_summary.struct_defs,
        aliases: &aliases,
        consts: &consts,
        param_cast_hints: &param_cast_hints,
        self_mod_hash: self_mod_hash_bytes,
    };

    let (curried_args, _) = build_param_list(&ctx, &compiled.curried_params);
    let (_, solution_expr) = build_param_list(&ctx, &compiled.solution_params);
    (curried_args, solution_expr)
}

// ============================================================================
// Compile-Time Constant & Partial `sha256tree` Folder
// ============================================================================

const MAX_CONST_ATOM_BYTES: usize = 65_536;

fn is_named_bytes_type(ty: &TypeExpr) -> bool {
    matches!(
        ty,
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
            )
    )
}

fn builtin_byte_const_set() -> BTreeSet<String> {
    [
        "SINGLETON_MOD_HASH_HASH",
        "SINGLETON_LAUNCHER_HASH_HASH",
        "CAT_MOD_HASH_HASH",
        "SINGLETON_MOD_HASH",
        "SINGLETON_LAUNCHER_HASH",
        "CAT_MOD_HASH",
        "H_NIL",
    ]
    .into_iter()
    .map(str::to_string)
    .collect()
}

fn builtin_const_type_map() -> BTreeMap<String, TypeExpr> {
    let mut m = BTreeMap::new();
    for k in builtin_constants().keys() {
        if builtin_byte_const_set().contains(k) {
            m.insert(k.clone(), TypeExpr::Named("Bytes32".into()));
        } else {
            m.insert(k.clone(), TypeExpr::Named("Int".into()));
        }
    }
    m
}

fn is_const_bytes_expr(expr: &Expr, byte_consts: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Bytes(_) | Expr::Str(_) | Expr::Index { .. } | Expr::Slice { .. } => true,
        Expr::Ident(name) => byte_consts.contains(name),
        Expr::Cast { ty, .. } => is_named_bytes_type(ty),
        Expr::Call { callee, .. } => matches!(
            callee.as_str(),
            "sha256"
                | "tree_hash"
                | "tree_hash_atom"
                | "tree_hash_pair"
                | "curry_tree_hash"
                | "concat"
                | "substr"
        ),
        Expr::Binary {
            op: BinOp::Add,
            left,
            right,
        } => is_const_bytes_expr(left, byte_consts) || is_const_bytes_expr(right, byte_consts),
        _ => false,
    }
}

pub fn eval_const_expr(expr: &Expr, consts: &BTreeMap<String, ClvmExpr>) -> Option<ClvmExpr> {
    let byte_consts = builtin_byte_const_set();
    eval_const_expr_typed(expr, consts, &byte_consts)
}

fn eval_const_expr_typed(
    expr: &Expr,
    consts: &BTreeMap<String, ClvmExpr>,
    byte_consts: &BTreeSet<String>,
) -> Option<ClvmExpr> {
    match expr {
        Expr::Int(v) => Some(ClvmExpr::int(*v)),
        Expr::BigInt { bytes, .. } => Some(ClvmExpr::Atom(bytes.clone())),
        Expr::Bytes(b) => Some(ClvmExpr::Atom(b.clone())),
        Expr::Str(s) => Some(ClvmExpr::Atom(s.as_bytes().to_vec())),
        Expr::Bool(b) => Some(if *b {
            ClvmExpr::int(1)
        } else {
            ClvmExpr::nil()
        }),
        Expr::Nil => Some(ClvmExpr::nil()),
        Expr::Ident(name) => consts.get(name).cloned(),
        Expr::Cast { expr: inner, .. } => eval_const_expr_typed(inner, consts, byte_consts),
        Expr::Index { base, index } => {
            if let (ClvmExpr::Atom(b), ClvmExpr::Atom(ib)) = (
                eval_const_expr_typed(base, consts, byte_consts)?,
                eval_const_expr_typed(index, consts, byte_consts)?,
            ) {
                let i = blue_clvm::try_decode_clvm_int(&ib)?;
                if i >= 0 && usize::try_from(i).ok().is_some_and(|u| u < b.len()) {
                    return Some(ClvmExpr::Atom(vec![b[i as usize]]));
                }
            }
            None
        }
        Expr::Slice { base, start, end } => {
            if let ClvmExpr::Atom(b) = eval_const_expr_typed(base, consts, byte_consts)? {
                let s = match start {
                    Some(st) => match eval_const_expr_typed(st, consts, byte_consts)? {
                        ClvmExpr::Atom(sb) => {
                            let sv = blue_clvm::try_decode_clvm_int(&sb)?;
                            usize::try_from(sv).ok()?
                        }
                        _ => return None,
                    },
                    None => 0,
                };
                let e = match end {
                    Some(en) => match eval_const_expr_typed(en, consts, byte_consts)? {
                        ClvmExpr::Atom(eb) => {
                            let ev = blue_clvm::try_decode_clvm_int(&eb)?;
                            usize::try_from(ev).ok()?
                        }
                        _ => return None,
                    },
                    None => b.len(),
                };
                if s <= e && e <= b.len() {
                    return Some(ClvmExpr::Atom(b[s..e].to_vec()));
                }
            }
            None
        }
        Expr::Unary { op, expr: inner } => {
            let val = eval_const_expr_typed(inner, consts, byte_consts)?;
            match (op, val) {
                (UnaryOp::Neg, ClvmExpr::Atom(b)) => {
                    Some(ClvmExpr::Atom(blue_syntax::bigint::negate_clvm_int(&b)))
                }
                (UnaryOp::Not, ClvmExpr::Atom(b)) => Some(if b.is_empty() {
                    ClvmExpr::int(1)
                } else {
                    ClvmExpr::nil()
                }),
                _ => None,
            }
        }
        Expr::Binary { op, left, right } => {
            if matches!(op, BinOp::LogAnd) {
                let l = eval_const_expr_typed(left, consts, byte_consts)?;
                if l.is_nil() {
                    return Some(ClvmExpr::nil());
                }
                return eval_const_expr_typed(right, consts, byte_consts);
            }
            if matches!(op, BinOp::LogOr) {
                let l = eval_const_expr_typed(left, consts, byte_consts)?;
                if !l.is_nil() {
                    return Some(ClvmExpr::int(1));
                }
                return eval_const_expr_typed(right, consts, byte_consts);
            }
            let l = eval_const_expr_typed(left, consts, byte_consts)?;
            let r = eval_const_expr_typed(right, consts, byte_consts)?;
            if let (ClvmExpr::Atom(lb), ClvmExpr::Atom(rb)) = (l, r) {
                let is_byte_op =
                    is_const_bytes_expr(left, byte_consts) || is_const_bytes_expr(right, byte_consts);
                if matches!(op, BinOp::Add) && is_byte_op {
                    // Byte concatenation for compile-time strings/hashes/byte buffers (capped for DoS safety!)
                    let total_len = lb.len().checked_add(rb.len())?;
                    if total_len > MAX_CONST_ATOM_BYTES {
                        return None;
                    }
                    let mut out = lb;
                    out.extend_from_slice(&rb);
                    return Some(ClvmExpr::Atom(out));
                }
                if is_byte_op && matches!(op, BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le) {
                    return match op {
                        BinOp::Gt => Some(bool_clvm(lb > rb)),
                        BinOp::Ge => Some(bool_clvm(lb >= rb)),
                        BinOp::Lt => Some(bool_clvm(lb < rb)),
                        BinOp::Le => Some(bool_clvm(lb <= rb)),
                        _ => None,
                    };
                }
                if matches!(op, BinOp::Eq | BinOp::Ne) {
                    let lc = if is_byte_op {
                        lb
                    } else {
                        blue_syntax::bigint::minimize_clvm_int(lb)
                    };
                    let rc = if is_byte_op {
                        rb
                    } else {
                        blue_syntax::bigint::minimize_clvm_int(rb)
                    };
                    return Some(bool_clvm(if *op == BinOp::Eq {
                        lc == rc
                    } else {
                        lc != rc
                    }));
                }

                // Fast `i128` path when both operands fit losslessly and shift does not overflow `i128`!
                if let (Some(li), Some(ri)) = (
                    blue_clvm::try_decode_clvm_int(&lb),
                    blue_clvm::try_decode_clvm_int(&rb),
                ) {
                    let fast_res: Option<ClvmExpr> = match op {
                        BinOp::Add => li.checked_add(ri).map(ClvmExpr::int),
                        BinOp::Sub => li.checked_sub(ri).map(ClvmExpr::int),
                        BinOp::Mul => li.checked_mul(ri).map(ClvmExpr::int),
                        BinOp::Div if ri != 0 => floor_div_i128(li, ri).map(ClvmExpr::int),
                        BinOp::Mod if ri != 0 => floor_div_i128(li, ri)
                            .and_then(|q| q.checked_mul(ri))
                            .and_then(|qr| li.checked_sub(qr))
                            .map(ClvmExpr::int),
                        BinOp::Shl if (0..120).contains(&ri) => {
                            let shifted = li.wrapping_shl(ri as u32);
                            ((shifted >> ri) == li).then(|| ClvmExpr::int(shifted))
                        }
                        BinOp::Shl if (-120..0).contains(&ri) => {
                            Some(ClvmExpr::int(li >> (-ri)))
                        }
                        BinOp::Shr if (0..120).contains(&ri) => Some(ClvmExpr::int(li >> ri)),
                        BinOp::BitOr => Some(ClvmExpr::int(li | ri)),
                        BinOp::BitAnd => Some(ClvmExpr::int(li & ri)),
                        BinOp::BitXor => Some(ClvmExpr::int(li ^ ri)),
                        BinOp::Gt => Some(bool_clvm(li > ri)),
                        BinOp::Ge => Some(bool_clvm(li >= ri)),
                        BinOp::Lt => Some(bool_clvm(li < ri)),
                        BinOp::Le => Some(bool_clvm(li <= ri)),
                        _ => None,
                    };
                    if let Some(res) = fast_res {
                        return Some(res);
                    }
                }

                // Consensus-exact unbounded arbitrary-precision fallback via `clvmr`!
                let ql = ClvmExpr::quote(ClvmExpr::Atom(lb));
                let qr = ClvmExpr::quote(ClvmExpr::Atom(rb));
                let clvm_prog = match op {
                    BinOp::Add => ClvmExpr::call_op(op::ADD, [ql, qr]),
                    BinOp::Sub => ClvmExpr::call_op(op::SUB, [ql, qr]),
                    BinOp::Mul => ClvmExpr::call_op(op::MUL, [ql, qr]),
                    BinOp::Div => ClvmExpr::call_op(op::DIV, [ql, qr]),
                    BinOp::Mod => ClvmExpr::call_op(op::MOD, [ql, qr]),
                    BinOp::Shl => ClvmExpr::call_op(op::ASH, [ql, qr]),
                    BinOp::Shr => ClvmExpr::call_op(
                        op::ASH,
                        [ql, ClvmExpr::call_op(op::SUB, [ClvmExpr::nil(), qr])],
                    ),
                    BinOp::UShr => ClvmExpr::call_op(
                        op::LSH,
                        [ql, ClvmExpr::call_op(op::SUB, [ClvmExpr::nil(), qr])],
                    ),
                    BinOp::BitOr => ClvmExpr::call_op(op::LOGIOR, [ql, qr]),
                    BinOp::BitAnd => ClvmExpr::call_op(op::LOGAND, [ql, qr]),
                    BinOp::BitXor => ClvmExpr::call_op(op::LOGXOR, [ql, qr]),
                    BinOp::Gt => ClvmExpr::call_op(op::GT, [ql, qr]),
                    BinOp::Lt => ClvmExpr::call_op(op::GT, [qr, ql]),
                    BinOp::Ge => {
                        ClvmExpr::call_op(op::NOT, [ClvmExpr::call_op(op::GT, [qr, ql])])
                    }
                    BinOp::Le => {
                        ClvmExpr::call_op(op::NOT, [ClvmExpr::call_op(op::GT, [ql, qr])])
                    }
                    _ => return None,
                };
                let out = execute_puzzle(&clvm_prog, &ClvmExpr::nil(), None)
                    .ok()?
                    .output;
                if let ClvmExpr::Atom(ref b) = out {
                    if b.len() > MAX_CONST_ATOM_BYTES {
                        return None;
                    }
                }
                Some(out)
            } else {
                None
            }
        }
        Expr::Call { callee, args } => match callee.as_str() {
            "sha256" => {
                let mut hasher = Sha256::new();
                for a in args {
                    match eval_const_expr_typed(a, consts, byte_consts)? {
                        ClvmExpr::Atom(b) => hasher.update(&b),
                        _ => return None,
                    }
                }
                Some(ClvmExpr::Atom(hasher.finalize().to_vec()))
            }
            "tree_hash_atom" if args.len() == 1 => {
                match eval_const_expr_typed(&args[0], consts, byte_consts)? {
                    ClvmExpr::Atom(b) => Some(ClvmExpr::Atom(sha256_atom(&b).to_vec())),
                    _ => None,
                }
            }
            "tree_hash_pair" if args.len() == 2 => {
                match (
                    eval_const_expr_typed(&args[0], consts, byte_consts)?,
                    eval_const_expr_typed(&args[1], consts, byte_consts)?,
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
                let v = eval_const_expr_typed(&args[0], consts, byte_consts)?;
                Some(ClvmExpr::Atom(v.sha256tree().to_vec()))
            }
            "deep_equal" if args.len() == 2 => {
                let a = eval_const_expr_typed(&args[0], consts, byte_consts)?;
                let b = eval_const_expr_typed(&args[1], consts, byte_consts)?;
                Some(bool_clvm(a.sha256tree() == b.sha256tree()))
            }
            "curry_tree_hash" if args.len() == 2 => {
                let mod_h = match eval_const_expr_typed(&args[0], consts, byte_consts)? {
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
                            ListItem::Elem(e) => {
                                match eval_const_expr_typed(e, consts, byte_consts)? {
                                    ClvmExpr::Atom(b) if b.len() == 32 => {
                                        hashes.push(b.try_into().ok()?);
                                    }
                                    _ => return None,
                                }
                            }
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
// HIR -> CLVM Lowerer (Destination-Passing `needs` + Identity Trampolines + Huffman Frames)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum VarBinding {
    /// Variable bound at runtime CLVM tree path `p` with known type.
    Path { path: u128, ty: Option<TypeExpr> },
    /// Inlined expression (for single-use pure `let` bindings — 0 frame overhead!).
    InlineExpr {
        expr: ClvmExpr,
        ty: Option<TypeExpr>,
    },
}

const MAX_INLINE_EXPANSION_NODES: usize = 262_144;

fn type_contains_callable_program(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Fn { .. } => true,
        TypeExpr::Named(n) => n == "Program",
        TypeExpr::List(inner) => type_contains_callable_program(inner),
        TypeExpr::Tuple(elems) | TypeExpr::Union(elems) => {
            elems.iter().any(type_contains_callable_program)
        }
        TypeExpr::Nil | TypeExpr::Unit => false,
    }
}

fn type_contains_ecc_key(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(n) => matches!(
            n.as_str(),
            "PublicKey" | "R1PublicKey" | "K1PublicKey" | "Signature" | "R1Signature" | "K1Signature"
        ),
        TypeExpr::List(inner) => type_contains_ecc_key(inner),
        TypeExpr::Tuple(items) | TypeExpr::Union(items) => items.iter().any(type_contains_ecc_key),
        TypeExpr::Fn { params, ret } => {
            params.iter().any(|p| type_contains_ecc_key(&p.ty)) || type_contains_ecc_key(ret)
        }
        TypeExpr::Nil | TypeExpr::Unit => false,
    }
}

fn type_contains_ecc_pubkey(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(n) => matches!(n.as_str(), "PublicKey" | "R1PublicKey" | "K1PublicKey"),
        TypeExpr::List(inner) => type_contains_ecc_pubkey(inner),
        TypeExpr::Tuple(items) | TypeExpr::Union(items) => {
            items.iter().any(type_contains_ecc_pubkey)
        }
        TypeExpr::Fn { params, ret } => {
            params.iter().any(|p| type_contains_ecc_pubkey(&p.ty)) || type_contains_ecc_pubkey(ret)
        }
        TypeExpr::Nil | TypeExpr::Unit => false,
    }
}

fn classify_module_quantum_posture(
    module: &Module,
    puzzle_fn: &FnDecl,
    curried_params: &[Param],
    solution_params: &[Param],
) -> (String, bool) {
    let mut fn_map: BTreeMap<&str, &FnDecl> = BTreeMap::new();
    for it in &module.items {
        if let Item::Fn(f) = it {
            fn_map.insert(f.name.as_str(), f);
        }
    }

    let mut visited = BTreeSet::new();
    let mut queue = vec![puzzle_fn.name.clone()];
    let mut uses_shrincs = false;
    let mut uses_ecc_calls = puzzle_fn
        .needs
        .iter()
        .any(|n| n == "Sig.AggSigMe" || n == "Sig.AggSigUnsafe");
    let mut uses_time_assert = puzzle_fn.needs.iter().any(|n| n == "Time.Assert");
    let mut emits_create_coin = puzzle_fn.needs.iter().any(|n| n == "Ledger.CreateCoin");

    while let Some(fname) = queue.pop() {
        if !visited.insert(fname.clone()) {
            continue;
        }
        let Some(fdecl) = fn_map.get(fname.as_str()) else {
            continue;
        };
        if fdecl
            .needs
            .iter()
            .any(|n| n == "Sig.AggSigMe" || n == "Sig.AggSigUnsafe")
        {
            uses_ecc_calls = true;
        }
        if fdecl.needs.iter().any(|n| n == "Time.Assert") {
            uses_time_assert = true;
        }
        if fdecl.needs.iter().any(|n| n == "Ledger.CreateCoin") {
            emits_create_coin = true;
        }
        blue_syntax::walk::visit_stmts(&fdecl.body, &mut |e| match e {
            Expr::Call { callee, args } => {
                if callee == "shrincs_verify"
                    || callee.ends_with("__shrincs_verify")
                    || (callee == "clvm_verify"
                        && matches!(
                            args.get(1),
                            Some(Expr::Str(s)) if s == "shrincs"
                        ))
                    || (callee == "clvm_verify"
                        && matches!(
                            args.get(1),
                            Some(Expr::Bytes(b)) if b.as_slice() == b"shrincs"
                        ))
                {
                    uses_shrincs = true;
                }
                if matches!(
                    callee.as_str(),
                    "bls_verify"
                        | "bls_pairing_identity"
                        | "secp256k1_verify"
                        | "secp256r1_verify"
                        | "point_add"
                        | "g1_add"
                        | "pubkey_for_exp"
                        | "g1_subtract"
                        | "g1_multiply"
                        | "g1_negate"
                        | "g1_map"
                        | "g2_add"
                        | "g2_subtract"
                        | "g2_multiply"
                        | "g2_negate"
                        | "g2_map"
                ) {
                    uses_ecc_calls = true;
                }
                if fn_map.contains_key(callee.as_str()) && !visited.contains(callee) {
                    queue.push(callee.clone());
                }
            }
            Expr::StructInit { name, .. } => {
                if name.starts_with("AggSig") {
                    uses_ecc_calls = true;
                }
                if matches!(name.as_str(), "AssertHeightRelative" | "AssertSecondsRelative") {
                    uses_time_assert = true;
                }
                if matches!(name.as_str(), "CreateCoin" | "ReserveCreateCoin") {
                    emits_create_coin = true;
                }
            }
            _ => {}
        });
    }

    let curries_ecc_pk = curried_params
        .iter()
        .any(|p| type_contains_ecc_pubkey(&p.ty));
    let sol_ecc = solution_params.iter().any(|p| type_contains_ecc_key(&p.ty));
    let uses_ecc = uses_ecc_calls || curries_ecc_pk || sol_ecc;

    let posture = if !uses_ecc {
        "pqc_hash_only"
    } else if uses_shrincs {
        "pqc_hybrid"
    } else if uses_time_assert {
        "ecc_precommit_shielded"
    } else if curries_ecc_pk && emits_create_coin {
        "ecc_reused_pubkey_exposed"
    } else {
        "ecc_ephemeral_utxo"
    };

    (posture.to_string(), uses_shrincs)
}

fn puzzle_has_dynamic_delegation(puzzle_fn: &FnDecl) -> bool {
    if puzzle_fn
        .params
        .iter()
        .any(|p| type_contains_callable_program(&p.ty))
    {
        return true;
    }
    let mut has_dyn_invoke = false;
    blue_syntax::walk::visit_stmts(&puzzle_fn.body, &mut |e| {
        if let Expr::Invoke { callee, .. } = e {
            let is_emitted_obs = matches!(
                callee.as_ref(),
                Expr::Field { base, .. } if matches!(base.as_ref(), Expr::Ident(id) if id == "emitted")
            );
            if !is_emitted_obs {
                has_dyn_invoke = true;
            }
        }
    });
    has_dyn_invoke
}

struct ClvmLowerer<'a> {
    consts: &'a BTreeMap<String, ClvmExpr>,
    const_types: &'a BTreeMap<String, TypeExpr>,
    byte_consts: &'a BTreeSet<String>,
    structs: &'a BTreeMap<String, StructDecl>,
    fns: &'a BTreeMap<String, FnDecl>,
    use_q_curry_combinator: bool,
    unroll_structural_tree_hash: bool,
    solver: &'a Z3Solver,
    crash_subsumed_guards: Vec<String>,
    z3_outcomes: &'a mut Vec<VerifyOutcome>,
    target: ClvmTarget,
    lambda_counter: usize,
    untrusted_solution_vars: BTreeSet<String>,
    canonical_int_vars: BTreeMap<String, BTreeSet<String>>,
    active_fn_stack: Vec<String>,
    lowered_node_count: usize,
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
                    let p_path = if p.is_rest_spread {
                        spine
                    } else {
                        path_first(spine)
                    };
                    env.insert(
                        p.name.clone(),
                        VarBinding::Path {
                            path: p_path,
                            ty: Some(p.ty.clone()),
                        },
                    );
                    if !p.is_rest_spread {
                        spine = path_rest(spine);
                    }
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
    ///
    /// Saving 19 serialized bytes (`228,000` mempool cost!) vs Rue's 26-byte spine reconstruction!
    fn lower_recursive_entrypoint(&mut self, rec_fn: &FnDecl) -> Result<ClvmExpr, String> {
        let mut env = BTreeMap::new();
        let mut spine = 3u128; // `3` = `path_rest(1)` inside `(FUNC . ARGS)`
        let mut param_spine_rests = Vec::new();
        for p in &rec_fn.params {
            let p_path = if p.is_rest_spread {
                spine
            } else {
                path_first(spine)
            };
            env.insert(
                p.name.clone(),
                VarBinding::Path {
                    path: p_path,
                    ty: Some(p.ty.clone()),
                },
            );
            param_spine_rests.push(spine);
            if !p.is_rest_spread {
                spine = path_rest(spine);
            }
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
        let same_inner_block = self.active_fn_stack.last().map(String::as_str) == Some(fn_name);
        if !same_inner_block {
            if self.active_fn_stack.iter().any(|s| s == fn_name) {
                return Err(format!(
                    "mutual recursion cycle detected during lowering: {} -> {fn_name}",
                    self.active_fn_stack.join(" -> ")
                ));
            }
            self.active_fn_stack.push(fn_name.to_string());
        }
        let res = self.lower_stmts(fn_name, stmts, env, rec_self, &mut BTreeSet::new());
        if !same_inner_block {
            self.active_fn_stack.pop();
        }
        let out = res?;
        if !same_inner_block {
            let (a, p) = out.count_nodes();
            self.lowered_node_count = self.lowered_node_count.saturating_add(a + p);
            if self.lowered_node_count > MAX_INLINE_EXPANSION_NODES {
                return Err(format!(
                    "inline expansion exceeded maximum CLVM AST node budget ({MAX_INLINE_EXPANSION_NODES}) in '{fn_name}'"
                ));
            }
        }
        Ok(out)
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
            Stmt::Prove { .. } => {
                // Zero-byte compile-time Z3 proof cut: discharged in VCGen, emits 0 CLVM bytes.
                self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent)
            }

            Stmt::LetStructDestructure {
                struct_name,
                bindings,
                value,
                span,
                ..
            } => {
                let tmp_name = format!("__destruct_{}_{}", span.line, span.col);
                let mut desugared = Vec::with_capacity(1 + bindings.len() + rest.len());
                desugared.push(Stmt::Let {
                    name: tmp_name.clone(),
                    ty: Some(TypeExpr::Named(struct_name.clone())),
                    value: value.clone(),
                    span: *span,
                });
                for (field_name, alias) in bindings {
                    desugared.push(Stmt::Let {
                        name: alias.clone(),
                        ty: None,
                        value: Expr::Field {
                            base: Box::new(Expr::Ident(tmp_name.clone())),
                            field: field_name.clone(),
                        },
                        span: *span,
                    });
                }
                desugared.extend_from_slice(rest);
                self.lower_stmts(fn_name, &desugared, env, rec_self, emitted_idempotent)
            }

            Stmt::Let {
                name, ty, value, ..
            } => {
                // Constant fold if possible!
                if let Some(c_val) = eval_const_expr_typed(value, self.consts, self.byte_consts) {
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
                let (effective_val_expr, inferred_ty) = if let Expr::Cast {
                    expr: inner,
                    ty: target_ty,
                } = value
                {
                    self.try_record_z3_crash_subsumption(fn_name, name, target_ty, rest);
                    (inner.as_ref(), Some(target_ty.clone()))
                } else {
                    (
                        value,
                        ty.clone().or_else(|| self.infer_expr_type(value, env)),
                    )
                };

                // Count dynamic references to `name` in `rest`:
                let uses = count_var_uses_in_stmts(name, rest, 1);
                let val_clvm = self.lower_expr(fn_name, effective_val_expr, env, rec_self)?;

                if uses == 0 {
                    let rest_clvm =
                        self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent)?;
                    if matches!(val_clvm, ClvmExpr::Atom(_)) {
                        return Ok(rest_clvm);
                    }
                    return Ok(ClvmExpr::call_op(
                        op::IF,
                        [ClvmExpr::nil(), val_clvm, rest_clvm],
                    ));
                }
                let is_cheap_atom = matches!(
                    &val_clvm,
                    ClvmExpr::Atom(_) if val_clvm.serialized_len() == 1
                        || (val_clvm.serialized_len() == 2 && uses <= 3)
                        || uses <= 2
                );
                let is_tiny_pure_cons = uses <= 4
                    && val_clvm.serialized_len() <= 16
                    && !matches!(val_clvm, ClvmExpr::Atom(_))
                    && is_pure_cheap_inline_clvm(&val_clvm);
                if uses == 1 || is_cheap_atom || is_tiny_pure_cons {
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

                // Multi-use non-trivial expression: pack maximal independent `let` batch into ONE Huffman frame `(a (q . REST) (c FRAME 1))`
                // so outer paths shift by ONLY 1 bit (`1 -> 3`) instead of `k` bits across `k` independent `let` bindings!
                let mut inline_env = env.clone();
                let mut batch: Vec<(String, Option<TypeExpr>, ClvmExpr, u64)> =
                    vec![(name.clone(), inferred_ty, val_clvm, uses)];
                let mut batch_names: BTreeSet<String> = BTreeSet::new();
                batch_names.insert(name.clone());

                let mut scan_idx = 0usize;
                while scan_idx < rest.len() {
                    let Stmt::Let {
                        name: next_name,
                        ty: next_ty,
                        value: next_val,
                        ..
                    } = &rest[scan_idx]
                    else {
                        break;
                    };
                    if batch_names.contains(next_name)
                        || inline_env.contains_key(next_name)
                        || batch_names
                            .iter()
                            .any(|bn| count_var_uses_in_expr(bn, next_val, 1) > 0)
                    {
                        break;
                    }
                    let next_rem = &rest[scan_idx + 1..];
                    let (eff_next_expr, next_inferred_ty) = if let Expr::Cast {
                        expr: inner,
                        ty: target_ty,
                    } = next_val
                    {
                        self.try_record_z3_crash_subsumption(
                            fn_name, next_name, target_ty, next_rem,
                        );
                        (inner.as_ref(), Some(target_ty.clone()))
                    } else {
                        (
                            next_val,
                            next_ty
                                .clone()
                                .or_else(|| self.infer_expr_type(next_val, &inline_env)),
                        )
                    };
                    let next_uses = count_var_uses_in_stmts(next_name, next_rem, 1);
                    let next_clvm =
                        self.lower_expr(fn_name, eff_next_expr, &inline_env, rec_self)?;
                    if next_uses == 0 {
                        if matches!(next_clvm, ClvmExpr::Atom(_)) {
                            scan_idx += 1;
                            continue;
                        }
                        break;
                    }
                    let next_cheap_atom = matches!(
                        &next_clvm,
                        ClvmExpr::Atom(_) if next_clvm.serialized_len() == 1
                            || (next_clvm.serialized_len() == 2 && next_uses <= 3)
                            || next_uses <= 2
                    );
                    let next_tiny = next_uses <= 4
                        && next_clvm.serialized_len() <= 16
                        && !matches!(next_clvm, ClvmExpr::Atom(_))
                        && is_pure_cheap_inline_clvm(&next_clvm);
                    if next_uses == 1 || next_cheap_atom || next_tiny {
                        inline_env.insert(
                            next_name.clone(),
                            VarBinding::InlineExpr {
                                expr: next_clvm,
                                ty: next_inferred_ty,
                            },
                        );
                        scan_idx += 1;
                        continue;
                    }
                    batch_names.insert(next_name.clone());
                    batch.push((next_name.clone(), next_inferred_ty, next_clvm, next_uses));
                    scan_idx += 1;
                }

                let mut shifted_env = shift_env_into_rest(&inline_env);
                let frame_at_2 = if batch.len() == 1 {
                    let (b_name, b_ty, b_val, _) = batch.pop().unwrap();
                    shifted_env.insert(b_name, VarBinding::Path { path: 2, ty: b_ty });
                    b_val
                } else {
                    let mut weights = BTreeMap::new();
                    let mut frame_bindings = BTreeMap::new();
                    for (b_name, _, b_val, b_uses) in &batch {
                        weights.insert(b_name.clone(), (*b_uses).max(1));
                        frame_bindings.insert(b_name.clone(), b_val.clone());
                    }
                    let layout = EnvTreeLayout::build_huffman(&weights);
                    let mut b_paths = BTreeMap::new();
                    layout.assign_paths(2, &mut b_paths);
                    for (b_name, b_ty, _, _) in batch {
                        if let Some(&p) = b_paths.get(&b_name) {
                            shifted_env.insert(b_name, VarBinding::Path { path: p, ty: b_ty });
                        }
                    }
                    layout.build_frame_expr(&frame_bindings)
                };

                let shifted_rec = rec_self.map(RecursiveSelfInfo::shift_into_rest);
                let mut shifted_idem = BTreeSet::new();
                let rest_clvm = self.lower_stmts(
                    fn_name,
                    &rest[scan_idx..],
                    &shifted_env,
                    shifted_rec.as_ref(),
                    &mut shifted_idem,
                )?;
                Ok(ClvmExpr::call_op(
                    op::APPLY,
                    [
                        ClvmExpr::quote(rest_clvm),
                        ClvmExpr::call_op(op::CONS, [frame_at_2, ClvmExpr::path(1)]),
                    ],
                ))
            }

            Stmt::Assert { cond, .. } => {
                // Check if `assert x is StructName` (or `assert expr is Ty; let alias: Ty = expr;`)
                // can be erased via Z3 Adversarial L1 Crash-Subsumption (`D4`)!
                if let Expr::IsType {
                    expr: target_expr,
                    ty: target_ty,
                } = cond
                {
                    if !matches!(target_ty, TypeExpr::Nil) {
                        if let Expr::Ident(vname) = target_expr.as_ref() {
                            let known_var_ty = env.get(vname).and_then(|b| match b {
                                VarBinding::Path { ty, .. }
                                | VarBinding::InlineExpr { ty, .. } => ty.as_ref(),
                            });
                            if self.try_prove_z3_guard_erasure(
                                fn_name,
                                vname,
                                target_ty,
                                known_var_ty,
                                rest,
                            ) {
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
                        } else if let Some(Stmt::Let {
                            name: alias_name,
                            value: let_val,
                            ..
                        }) = rest.first()
                        {
                            let known_expr_ty = self.infer_expr_type(target_expr, env);
                            if let_val == target_expr.as_ref()
                                && self.try_prove_z3_guard_erasure(
                                    fn_name,
                                    alias_name,
                                    target_ty,
                                    known_expr_ty.as_ref(),
                                    &rest[1..],
                                )
                            {
                                return self.lower_stmts(
                                    fn_name,
                                    rest,
                                    env,
                                    rec_self,
                                    emitted_idempotent,
                                );
                            }
                        }
                    }
                }

                // Check if `assert d != 0` can be erased via Z3 Adversarial L1 Crash-Subsumption (`D4`)
                // when downstream unconditionally evaluates `... / d`, `... % d`, or `divmod(..., d)`.
                if let Some(div_var) = extract_nonzero_var_guard(cond) {
                    if self.try_prove_z3_nonzero_div_erasure(fn_name, &div_var, rest) {
                        return self.lower_stmts(
                            fn_name,
                            rest,
                            env,
                            rec_self,
                            emitted_idempotent,
                        );
                    }
                }

                // Check if `assert idx >= 0 && idx + k <= buf.length` can be erased via Z3 Crash-Subsumption (`D4`)
                // when downstream unconditionally evaluates `buf[idx..idx + k]`.
                if let Some((buf_var, idx_var, span_len)) = extract_slice_bounds_guard(cond) {
                    if self.try_prove_z3_slice_bounds_erasure(fn_name, &buf_var, &idx_var, span_len, rest) {
                        return self.lower_stmts(
                            fn_name,
                            rest,
                            env,
                            rec_self,
                            emitted_idempotent,
                        );
                    }
                }

                let mut cur_env = env.clone();
                let mut raw_conjuncts = Vec::new();
                flatten_log_and_conjuncts(cond, &mut raw_conjuncts);
                let mut fused_conds = Vec::with_capacity(raw_conjuncts.len());
                for sub_c in raw_conjuncts {
                    fused_conds.push(self.lower_expr(fn_name, sub_c, &cur_env, rec_self)?);
                    let (nt, _) = self.narrow_envs_for_cond(sub_c, &cur_env);
                    cur_env = nt;
                }

                let mut idx = 0usize;
                while idx < rest.len() {
                    if let Stmt::Assert { cond: next_c, .. } = &rest[idx] {
                        // Stop fusing if `next_c` is a Z3-erasable struct guard `x is StructName` or nonzero-divisor guard
                        if matches!(
                            next_c,
                            Expr::IsType {
                                expr: te,
                                ty: tt,
                            } if matches!(te.as_ref(), Expr::Ident(_)) && !matches!(tt, TypeExpr::Nil)
                        ) || extract_nonzero_var_guard(next_c)
                            .is_some_and(|dv| stmts_unconditionally_div_by(&dv, &rest[idx + 1..]))
                        || extract_slice_bounds_guard(next_c).is_some_and(|(bv, iv, sl)| {
                            stmts_unconditionally_slice(&bv, &iv, sl, &rest[idx + 1..])
                        })
                        {
                            break;
                        }
                        let mut next_conjuncts = Vec::new();
                        flatten_log_and_conjuncts(next_c, &mut next_conjuncts);
                        for sub_nc in next_conjuncts {
                            fused_conds.push(self.lower_expr(fn_name, sub_nc, &cur_env, rec_self)?);
                            let (nt_next, _) = self.narrow_envs_for_cond(sub_nc, &cur_env);
                            cur_env = nt_next;
                        }
                        idx += 1;
                    } else {
                        break;
                    }
                }

                let combined_cond = if fused_conds.len() == 1 {
                    fused_conds.pop().unwrap()
                } else {
                    ClvmExpr::call_op(op::ALL, fused_conds)
                };
                let rest_clvm = self.lower_stmts(
                    fn_name,
                    &rest[idx..],
                    &cur_env,
                    rec_self,
                    emitted_idempotent,
                )?;
                Ok(make_lazy_if(
                    combined_cond,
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

                // If `if C { assert A... } [else { assert B... }]` consists strictly of non-narrowing assertions
                // followed by non-empty `rest`, join the guard condition once instead of duplicating `rest` in both arms!
                if !then_terminates
                    && stmts_are_pure_non_narrowing_asserts(then_branch)
                    && else_branch
                        .as_ref()
                        .map(|eb| stmts_are_pure_non_narrowing_asserts(eb))
                        .unwrap_or(true)
                {
                    let then_guard =
                        self.lower_assert_conjunction(fn_name, then_branch, &then_env, rec_self)?;
                    let else_guard = match else_branch {
                        Some(eb) if !eb.is_empty() => {
                            self.lower_assert_conjunction(fn_name, eb, &else_env, rec_self)?
                        }
                        _ => ClvmExpr::quote(ClvmExpr::int(1)),
                    };
                    let branch_guard = make_lazy_if(cond_clvm, then_guard, else_guard);
                    let rest_clvm =
                        self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent)?;
                    return Ok(make_lazy_if(
                        branch_guard,
                        rest_clvm,
                        ClvmExpr::call_op(op::RAISE, []),
                    ));
                }

                // If `if C { [let/assert...;] emit A; } else { [let/assert...;] emit B; }` emits
                // exactly one condition in each arm followed by non-empty `rest`, join at the `CONS`
                // spine `(c (i C A B) rest)` (`O(k)` linear bytecode instead of `O(2^k)` tail duplication)!
                if let Some(eb) = else_branch {
                    if is_single_emit_arm(then_branch) && is_single_emit_arm(eb) {
                        let then_one =
                            self.lower_single_emit_arm(fn_name, then_branch, &then_env, rec_self)?;
                        let else_one =
                            self.lower_single_emit_arm(fn_name, eb, &else_env, rec_self)?;
                        let rest_clvm =
                            self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent)?;
                        return Ok(ClvmExpr::call_op(
                            op::CONS,
                            [make_lazy_if(cond_clvm, then_one, else_one), rest_clvm],
                        ));
                    }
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
                    let val_clvm = self.lower_expr(fn_name, expr, env, rec_self)?;
                    let rest_clvm =
                        self.lower_stmts(fn_name, rest, env, rec_self, emitted_idempotent)?;
                    Ok(ClvmExpr::call_op(
                        op::IF,
                        [ClvmExpr::nil(), val_clvm, rest_clvm],
                    ))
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
        if callee.name == caller_name || self.active_fn_stack.iter().any(|s| s == &callee.name) {
            return Err(format!(
                "recursive effectful inline call cycle detected: {} -> {}",
                self.active_fn_stack.join(" -> "),
                callee.name
            ));
        }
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
                "CreateCoin" | "ReserveCreateCoin" => {
                    let is_reserve = name == "ReserveCreateCoin";
                    if let Some(base_e) = fmap.get("__spread_base") {
                        let base_clvm = self.lower_expr(fn_name, base_e, env, rec_self)?;
                        if fmap.contains_key("puzzle_hash")
                            && !fmap.contains_key("amount")
                            && !fmap.contains_key("memos")
                        {
                            let ph = self.lower_expr(
                                fn_name,
                                fmap.get("puzzle_hash").unwrap(),
                                env,
                                rec_self,
                            )?;
                            let rest_amt_memos = self.project_rest(&self.project_rest(&base_clvm));
                            let create_cond = ClvmExpr::call_op(
                                op::CONS,
                                [
                                    ClvmExpr::quote(ClvmExpr::int(51)),
                                    ClvmExpr::call_op(op::CONS, [ph, rest_amt_memos]),
                                ],
                            );
                            if is_reserve {
                                return Ok(ClvmExpr::call_op(
                                    op::CONS,
                                    [ClvmExpr::quote(ClvmExpr::int(-42)), create_cond],
                                ));
                            }
                            return Ok(create_cond);
                        }
                    }
                    let spread_base = fmap.get("__spread_base").copied();
                    let ph = if let Some(pe) = fmap.get("puzzle_hash") {
                        self.lower_expr(fn_name, pe, env, rec_self)?
                    } else if let Some(be) = spread_base {
                        let b = self.lower_expr(fn_name, be, env, rec_self)?;
                        self.project_first(&self.project_rest(&b))
                    } else {
                        return Err("CreateCoin missing puzzle_hash".into());
                    };
                    let amt = if let Some(ae) = fmap.get("amount") {
                        self.lower_expr(fn_name, ae, env, rec_self)?
                    } else if let Some(be) = spread_base {
                        let b = self.lower_expr(fn_name, be, env, rec_self)?;
                        self.project_first(&self.project_rest(&self.project_rest(&b)))
                    } else {
                        return Err("CreateCoin missing amount".into());
                    };
                    let memos_tail = match fmap.get("memos") {
                        None if spread_base.is_some() => {
                            let b =
                                self.lower_expr(fn_name, spread_base.unwrap(), env, rec_self)?;
                            self.project_rest(&self.project_rest(&self.project_rest(&b)))
                        }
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
                            let is_already_memos_tail = matches!(
                                other,
                                Expr::Field { field, .. } if field == "memos"
                            ) || matches!(
                                self.infer_expr_type(other, env),
                                Some(TypeExpr::Named(ref n)) if n == "Memos"
                            ) || matches!(
                                self.infer_expr_type(other, env),
                                Some(TypeExpr::Union(ref parts))
                                    if parts.iter().any(|p| matches!(p, TypeExpr::Named(n) if n == "Memos"))
                            );
                            let mv = self.lower_expr(fn_name, other, env, rec_self)?;
                            if is_already_memos_tail {
                                mv
                            } else {
                                ClvmExpr::call_op(op::CONS, [mv, ClvmExpr::nil()])
                            }
                        }
                    };

                    let create_cond = ClvmExpr::call_op(
                        op::CONS,
                        [
                            ClvmExpr::quote(ClvmExpr::int(51)),
                            ClvmExpr::call_op(
                                op::CONS,
                                [ph, ClvmExpr::call_op(op::CONS, [amt, memos_tail])],
                            ),
                        ],
                    );
                    if is_reserve {
                        return Ok(ClvmExpr::call_op(
                            op::CONS,
                            [ClvmExpr::quote(ClvmExpr::int(-42)), create_cond],
                        ));
                    }
                    return Ok(create_cond);
                }
                "CreateCoinAnnouncement"
                | "AssertCoinAnnouncement"
                | "CreatePuzzleAnnouncement"
                | "AssertPuzzleAnnouncement" => {
                    let code = match name.as_str() {
                        "CreateCoinAnnouncement" => 60,
                        "AssertCoinAnnouncement" => 61,
                        "CreatePuzzleAnnouncement" => 62,
                        _ => 63,
                    };
                    let val_expr = fmap
                        .get("message")
                        .or_else(|| fmap.get("id"))
                        .ok_or("Announcement condition missing message/id")?;
                    let v = self.lower_expr(fn_name, val_expr, env, rec_self)?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(code)),
                        v,
                    ]));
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
                "AssertConcurrentSpend" => {
                    let cid = self.lower_expr(
                        fn_name,
                        fmap.get("coin_id")
                            .ok_or("AssertConcurrentSpend missing coin_id")?,
                        env,
                        rec_self,
                    )?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(64)),
                        cid,
                    ]));
                }
                "AssertConcurrentPuzzle" => {
                    let ph = self.lower_expr(
                        fn_name,
                        fmap.get("puzzle_hash")
                            .ok_or("AssertConcurrentPuzzle missing puzzle_hash")?,
                        env,
                        rec_self,
                    )?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(65)),
                        ph,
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
                "AssertEphemeral" => {
                    return Ok(build_clvm_runtime_list(vec![ClvmExpr::quote(
                        ClvmExpr::int(76),
                    )]));
                }
                "ReserveFee" => {
                    let amt = self.lower_expr(
                        fn_name,
                        fmap.get("amount").ok_or("ReserveFee missing amount")?,
                        env,
                        rec_self,
                    )?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(52)),
                        amt,
                    ]));
                }
                "Remark" => {
                    let rest_v = if let Some(re) = fmap.get("rest") {
                        self.lower_expr(fn_name, re, env, rec_self)?
                    } else {
                        ClvmExpr::nil()
                    };
                    return Ok(ClvmExpr::call_op(
                        op::CONS,
                        [ClvmExpr::quote(ClvmExpr::int(1)), rest_v],
                    ));
                }
                "RunTailCondition" => {
                    let rev = self.lower_expr(
                        fn_name,
                        fmap.get("tail_reveal")
                            .ok_or("RunTailCondition missing tail_reveal")?,
                        env,
                        rec_self,
                    )?;
                    let sol = self.lower_expr(
                        fn_name,
                        fmap.get("tail_solution")
                            .ok_or("RunTailCondition missing tail_solution")?,
                        env,
                        rec_self,
                    )?;
                    return Ok(build_clvm_runtime_list(vec![
                        ClvmExpr::quote(ClvmExpr::int(51)),
                        ClvmExpr::nil(),
                        ClvmExpr::quote(ClvmExpr::int(-113)),
                        rev,
                        sol,
                    ]));
                }
                "AssertMyBirthSeconds"
                | "AssertMyBirthHeight"
                | "AssertSecondsAbsolute"
                | "AssertSecondsRelative"
                | "AssertHeightAbsolute"
                | "AssertHeightRelative"
                | "AssertBeforeSecondsRelative"
                | "AssertBeforeSecondsAbsolute"
                | "AssertBeforeHeightRelative"
                | "AssertBeforeHeightAbsolute" => {
                    let code = match name.as_str() {
                        "AssertMyBirthSeconds" => 74,
                        "AssertMyBirthHeight" => 75,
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
                "Softfork" => {
                    let cost = self.lower_expr(
                        fn_name,
                        fmap.get("cost").ok_or("Softfork missing cost")?,
                        env,
                        rec_self,
                    )?;
                    let rest_v = if let Some(re) = fmap.get("rest") {
                        self.lower_expr(fn_name, re, env, rec_self)?
                    } else {
                        ClvmExpr::nil()
                    };
                    return Ok(ClvmExpr::call_op(
                        op::CONS,
                        [
                            ClvmExpr::quote(ClvmExpr::int(90)),
                            ClvmExpr::call_op(op::CONS, [cost, rest_v]),
                        ],
                    ));
                }
                "AggSigParent"
                | "AggSigPuzzle"
                | "AggSigAmount"
                | "AggSigPuzzleAmount"
                | "AggSigParentAmount"
                | "AggSigParentPuzzle"
                | "AggSigUnsafe"
                | "AggSigMe" => {
                    let code = match name.as_str() {
                        "AggSigParent" => 43,
                        "AggSigPuzzle" => 44,
                        "AggSigAmount" => 45,
                        "AggSigPuzzleAmount" => 46,
                        "AggSigParentAmount" => 47,
                        "AggSigParentPuzzle" => 48,
                        "AggSigUnsafe" => 49,
                        _ => 50,
                    };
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
                let is_already_memos_tail = matches!(
                    other,
                    Expr::Field { field, .. } if field == "memos"
                ) || matches!(
                    self.infer_expr_type(other, env),
                    Some(TypeExpr::Named(ref n)) if n == "Memos"
                ) || matches!(
                    self.infer_expr_type(other, env),
                    Some(TypeExpr::Union(ref parts))
                        if parts.iter().any(|p| matches!(p, TypeExpr::Named(n) if n == "Memos"))
                );
                let mv = self.lower_expr(fn_name, other, env, rec_self)?;
                if is_already_memos_tail {
                    Ok(mv)
                } else {
                    Ok(ClvmExpr::call_op(op::CONS, [mv, ClvmExpr::nil()]))
                }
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
            Expr::BigInt { bytes, .. } => Ok(ClvmExpr::quote(ClvmExpr::Atom(bytes.clone()))),
            Expr::Lambda {
                params,
                ret_ty,
                body,
            } => self.lower_lambda(fn_name, params, ret_ty.as_ref(), body, env),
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
                    let base_ty = self.infer_expr_type(base, env);
                    let b = self.lower_expr(fn_name, base, env, rec_self)?;
                    if matches!(base_ty, Some(TypeExpr::List(_))) {
                        // Proper-list element counter `(LEN_STEP . xs)` (`2 = LEN_STEP`, `3 = xs`, `7 = xs.rest`)
                        // used when a `#[puzzle]` solution `requires { xs.length <= K }` lowers to an L1 guard!
                        let step_call = ClvmExpr::call_op(
                            op::ADD,
                            [
                                ClvmExpr::quote(ClvmExpr::int(1)),
                                ClvmExpr::call_op(
                                    op::APPLY,
                                    [
                                        ClvmExpr::path(2),
                                        ClvmExpr::call_op(
                                            op::CONS,
                                            [ClvmExpr::path(2), ClvmExpr::path(7)],
                                        ),
                                    ],
                                ),
                            ],
                        );
                        let len_body = make_lazy_if(ClvmExpr::path(3), step_call, ClvmExpr::nil());
                        let tramp =
                            ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
                        return Ok(ClvmExpr::call_op(
                            op::APPLY,
                            [
                                ClvmExpr::quote(tramp),
                                ClvmExpr::call_op(op::CONS, [ClvmExpr::quote(len_body), b]),
                            ],
                        ));
                    }
                    return Ok(ClvmExpr::call_op(op::STRLEN, [b]));
                }

                // Resolve struct type of `base`
                let base_ty = self.infer_expr_type(base, env);
                let struct_name = extract_struct_name(base_ty.as_ref()).ok_or_else(|| {
                    format!("cannot resolve struct type for field '.{field}' in fn '{fn_name}'")
                })?;
                let builtin_sdecl;
                let sdecl = if let Some(sd) = self.structs.get(&struct_name) {
                    sd
                } else if let Some(bsd) = builtin_condition_struct(&struct_name) {
                    builtin_sdecl = bsd;
                    &builtin_sdecl
                } else {
                    return Err(format!(
                        "unknown struct '{struct_name}' when accessing '.{field}'"
                    ));
                };

                let mut cur = self.lower_expr(fn_name, base, env, rec_self)?;
                for sf in &sdecl.fields {
                    if sf.is_ghost {
                        if sf.name == *field {
                            return Err(format!(
                                "cannot read ghost invariant field '.{field}' on struct '{struct_name}' at runtime"
                            ));
                        }
                        continue;
                    }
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

            Expr::Index { base, index } => {
                let b = self.lower_expr(fn_name, base, env, rec_self)?;
                if let Some(ClvmExpr::Atom(ib)) = eval_const_expr(index, self.consts) {
                    let k = decode_clvm_int(&ib);
                    return Ok(ClvmExpr::call_op(
                        op::SUBSTR,
                        [
                            b,
                            ClvmExpr::quote(ClvmExpr::int(k)),
                            ClvmExpr::quote(ClvmExpr::int(k + 1)),
                        ],
                    ));
                }
                let idx_c = self.lower_expr(fn_name, index, env, rec_self)?;
                let end_c =
                    ClvmExpr::call_op(op::ADD, [idx_c.clone(), ClvmExpr::quote(ClvmExpr::int(1))]);
                Ok(ClvmExpr::call_op(op::SUBSTR, [b, idx_c, end_c]))
            }

            Expr::Slice { base, start, end } => {
                let b = self.lower_expr(fn_name, base, env, rec_self)?;
                let s = match start {
                    Some(st) => self.lower_expr(fn_name, st, env, rec_self)?,
                    None => ClvmExpr::nil(),
                };
                match end {
                    Some(en) => {
                        let e = self.lower_expr(fn_name, en, env, rec_self)?;
                        Ok(ClvmExpr::call_op(op::SUBSTR, [b, s, e]))
                    }
                    None => Ok(ClvmExpr::call_op(op::SUBSTR, [b, s])),
                }
            }

            Expr::IsType { expr: inner, ty } => {
                let inner_ty = self.infer_expr_type(inner, env);
                let v = self.lower_expr(fn_name, inner, env, rec_self)?;
                Ok(self.lower_is_type_check(&v, ty, inner_ty.as_ref()))
            }

            Expr::Unary { op, expr: inner } => {
                // Peepholes on negated type tests:
                // `!(x is nil)` ==> `x` (truthy check)
                // `!(x is Bytes)` ==> `(l x)` (pair check)
                // `!(x is (Any, Any))` ==> `(not (l x))` (atom check)
                if matches!(op, UnaryOp::Not) {
                    if let Expr::IsType {
                        expr: x,
                        ty: tested_ty,
                    } = inner.as_ref()
                    {
                        match tested_ty {
                            TypeExpr::Nil | TypeExpr::Unit => {
                                return self.lower_expr(fn_name, x, env, rec_self);
                            }
                            TypeExpr::Named(n) if n == "Bytes" || n == "String" || n == "Int" => {
                                let v = self.lower_expr(fn_name, x, env, rec_self)?;
                                return Ok(ClvmExpr::call_op(op::LISTP, [v]));
                            }
                            _ => {}
                        }
                    }
                }
                let inner_curve = curve_kind(self.infer_expr_type(inner, env).as_ref());
                let v = self.lower_expr(fn_name, inner, env, rec_self)?;
                match op {
                    UnaryOp::Neg if inner_curve == Some(CurveKind::G1) => {
                        Ok(ClvmExpr::call_op(op::G1_NEGATE, [v]))
                    }
                    UnaryOp::Neg if inner_curve == Some(CurveKind::G2) => {
                        Ok(ClvmExpr::call_op(op::G2_NEGATE, [v]))
                    }
                    UnaryOp::Neg => Ok(ClvmExpr::call_op(op::SUB, [ClvmExpr::nil(), v])),
                    UnaryOp::Not => Ok(ClvmExpr::call_op(op::NOT, [v])),
                }
            }

            Expr::Binary { op, left, right } => {
                // Lazy short-circuit boolean operators (`&&` and `||`) MUST NOT eagerly evaluate `right`!
                if matches!(op, BinOp::LogAnd) {
                    let l = self.lower_expr(fn_name, left, env, rec_self)?;
                    let (t_env, _) = self.narrow_envs_for_cond(left, env);
                    let r = self.lower_expr(fn_name, right, &t_env, rec_self)?;
                    return Ok(make_lazy_if(l, r, ClvmExpr::nil()));
                }
                if matches!(op, BinOp::LogOr) {
                    let l = self.lower_expr(fn_name, left, env, rec_self)?;
                    let (_, e_env) = self.narrow_envs_for_cond(left, env);
                    let r = self.lower_expr(fn_name, right, &e_env, rec_self)?;
                    return Ok(make_lazy_if(l, ClvmExpr::quote(ClvmExpr::int(1)), r));
                }

                let lhs_ty = self.infer_expr_type(left, env);
                let rhs_ty = self.infer_expr_type(right, env);
                if let Some(curve_op) =
                    curve_binary_opcode(*op, lhs_ty.as_ref(), rhs_ty.as_ref())
                {
                    let l = self.lower_expr(fn_name, left, env, rec_self)?;
                    let r = self.lower_expr(fn_name, right, env, rec_self)?;
                    return Ok(ClvmExpr::call_op(curve_op, [l, r]));
                }
                if *op == BinOp::Mul && matches!(&lhs_ty, Some(TypeExpr::Named(n)) if n == "Int") {
                    if let Some(ck) = curve_kind(rhs_ty.as_ref()) {
                        let l = self.lower_expr(fn_name, left, env, rec_self)?;
                        let r = self.lower_expr(fn_name, right, env, rec_self)?;
                        let mul_op = match ck {
                            CurveKind::G1 => op::G1_MULTIPLY,
                            CurveKind::G2 => op::G2_MULTIPLY,
                        };
                        return Ok(ClvmExpr::call_op(mul_op, [r, l]));
                    }
                }
                let is_bytes_ty = |t: &Option<TypeExpr>| {
                    matches!(
                        t,
                        Some(TypeExpr::Named(ref n))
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
                            )
                    )
                };
                let is_int_ty =
                    |t: &Option<TypeExpr>| matches!(t, Some(TypeExpr::Named(ref n)) if n == "Int");

                // Constant-offset reassociation on integer `(X ± C1) ± C2` (e.g. `x + 10000 - 1 ==> x + 9999`)!
                if matches!(op, BinOp::Add | BinOp::Sub)
                    && !is_bytes_ty(&lhs_ty)
                    && !is_bytes_ty(&rhs_ty)
                {
                    if let Some(ClvmExpr::Atom(c2_b)) = eval_const_expr(right, self.consts) {
                        if let Expr::Binary {
                            op: inner_op @ (BinOp::Add | BinOp::Sub),
                            left: inner_x,
                            right: inner_c1,
                        } = left.as_ref()
                        {
                            let inner_x_ty = self.infer_expr_type(inner_x, env);
                            if !is_bytes_ty(&inner_x_ty) {
                                if let Some(ClvmExpr::Atom(c1_b)) = eval_const_expr(inner_c1, self.consts)
                                    .filter(|c| matches!(c, ClvmExpr::Atom(b) if b.len() <= 15 && c2_b.len() <= 15))
                                {
                                    let d1 = if *inner_op == BinOp::Add {
                                        decode_clvm_int(&c1_b)
                                    } else {
                                        -decode_clvm_int(&c1_b)
                                    };
                                    let d2 = if *op == BinOp::Add {
                                        decode_clvm_int(&c2_b)
                                    } else {
                                        -decode_clvm_int(&c2_b)
                                    };
                                    let net = d1 + d2;
                                    let x_clvm =
                                        self.lower_expr(fn_name, inner_x, env, rec_self)?;
                                    return if net == 0 {
                                        Ok(ClvmExpr::call_op(op::ADD, [x_clvm]))
                                    } else if net > 0 {
                                        Ok(ClvmExpr::call_op(
                                            op::ADD,
                                            [x_clvm, ClvmExpr::quote(ClvmExpr::int(net))],
                                        ))
                                    } else {
                                        Ok(ClvmExpr::call_op(
                                            op::SUB,
                                            [x_clvm, ClvmExpr::quote(ClvmExpr::int(-net))],
                                        ))
                                    };
                                }
                            }
                        }
                    }
                }

                let l = self.lower_expr(fn_name, left, env, rec_self)?;
                let r = self.lower_expr(fn_name, right, env, rec_self)?;

                match op {
                    BinOp::Add => {
                        let is_bytes = is_bytes_ty(&lhs_ty) || is_bytes_ty(&rhs_ty);
                        if is_bytes {
                            Ok(ClvmExpr::call_op(op::CONCAT, [l, r]))
                        } else if l.is_nil() {
                            Ok(ClvmExpr::call_op(op::ADD, [r]))
                        } else if r.is_nil() {
                            Ok(ClvmExpr::call_op(op::ADD, [l]))
                        } else {
                            Ok(ClvmExpr::call_op(op::ADD, [l, r]))
                        }
                    }
                    BinOp::Sub => Ok(ClvmExpr::call_op(op::SUB, [l, r])),
                    BinOp::Mul => Ok(ClvmExpr::call_op(op::MUL, [l, r])),
                    BinOp::Div => Ok(ClvmExpr::call_op(op::DIV, [l, r])),
                    // Native `%` (opcode 61, live since the 2024 hard fork): 4 B smaller than
                    // `(r (divmod l r))` with identical floor-modulus semantics.
                    BinOp::Mod => Ok(ClvmExpr::call_op(op::MOD, [l, r])),
                    BinOp::Shl => Ok(ClvmExpr::call_op(op::ASH, [l, r])),
                    BinOp::Shr => {
                        if let Some(ClvmExpr::Atom(rb)) =
                            eval_const_expr_typed(right, self.consts, self.byte_consts)
                        {
                            if let Some(rv) = blue_clvm::try_decode_clvm_int(&rb) {
                                if (-65_535..=65_535).contains(&rv) {
                                    return Ok(ClvmExpr::call_op(
                                        op::ASH,
                                        [l, ClvmExpr::quote(ClvmExpr::int(-rv))],
                                    ));
                                }
                            }
                        }
                        Ok(ClvmExpr::call_op(
                            op::ASH,
                            [l, ClvmExpr::call_op(op::SUB, [ClvmExpr::nil(), r])],
                        ))
                    }
                    BinOp::UShr => {
                        if let Some(ClvmExpr::Atom(rb)) =
                            eval_const_expr_typed(right, self.consts, self.byte_consts)
                        {
                            if let Some(rv) = blue_clvm::try_decode_clvm_int(&rb) {
                                if (-65_535..=65_535).contains(&rv) {
                                    return Ok(ClvmExpr::call_op(
                                        op::LSH,
                                        [l, ClvmExpr::quote(ClvmExpr::int(-rv))],
                                    ));
                                }
                            }
                        }
                        Ok(ClvmExpr::call_op(
                            op::LSH,
                            [l, ClvmExpr::call_op(op::SUB, [ClvmExpr::nil(), r])],
                        ))
                    }
                    BinOp::Eq => {
                        let lhs_int = is_int_ty(&lhs_ty);
                        let rhs_int = is_int_ty(&rhs_ty);
                        let fn_canon = self.canonical_int_vars.get(fn_name);
                        if lhs_int && rhs_int {
                            let lc = canonicalize_int_operand_for_eq(l, left, env, fn_canon);
                            let rc = canonicalize_int_operand_for_eq(r, right, env, fn_canon);
                            if rc.is_nil() {
                                Ok(ClvmExpr::call_op(op::NOT, [lc]))
                            } else if lc.is_nil() {
                                Ok(ClvmExpr::call_op(op::NOT, [rc]))
                            } else {
                                Ok(ClvmExpr::call_op(op::EQ, [lc, rc]))
                            }
                        } else if lhs_int && r.is_nil() {
                            let lc = canonicalize_int_operand_for_eq(l, left, env, fn_canon);
                            Ok(ClvmExpr::call_op(op::NOT, [lc]))
                        } else {
                            Ok(ClvmExpr::call_op(op::EQ, [l, r]))
                        }
                    }
                    BinOp::Ne => {
                        let lhs_int = is_int_ty(&lhs_ty);
                        let rhs_int = is_int_ty(&rhs_ty);
                        let fn_canon = self.canonical_int_vars.get(fn_name);
                        if lhs_int && rhs_int {
                            let lc = canonicalize_int_operand_for_eq(l, left, env, fn_canon);
                            let rc = canonicalize_int_operand_for_eq(r, right, env, fn_canon);
                            if rc.is_nil() {
                                Ok(ClvmExpr::call_op(
                                    op::NOT,
                                    [ClvmExpr::call_op(op::NOT, [lc])],
                                ))
                            } else if lc.is_nil() {
                                Ok(ClvmExpr::call_op(
                                    op::NOT,
                                    [ClvmExpr::call_op(op::NOT, [rc])],
                                ))
                            } else {
                                Ok(ClvmExpr::call_op(
                                    op::NOT,
                                    [ClvmExpr::call_op(op::EQ, [lc, rc])],
                                ))
                            }
                        } else if lhs_int && r.is_nil() {
                            let lc = canonicalize_int_operand_for_eq(l, left, env, fn_canon);
                            Ok(ClvmExpr::call_op(
                                op::NOT,
                                [ClvmExpr::call_op(op::NOT, [lc])],
                            ))
                        } else {
                            Ok(ClvmExpr::call_op(
                                op::NOT,
                                [ClvmExpr::call_op(op::EQ, [l, r])],
                            ))
                        }
                    }
                    BinOp::Gt | BinOp::Lt | BinOp::Ge | BinOp::Le => {
                        let gt_op = if is_bytes_ty(&lhs_ty) || is_bytes_ty(&rhs_ty) {
                            op::GT_BYTES
                        } else {
                            op::GT
                        };
                        match op {
                            BinOp::Gt => Ok(ClvmExpr::call_op(gt_op, [l, r])),
                            BinOp::Lt => Ok(ClvmExpr::call_op(gt_op, [r, l])),
                            BinOp::Ge => Ok(ClvmExpr::call_op(
                                op::NOT,
                                [ClvmExpr::call_op(gt_op, [r, l])],
                            )),
                            _ => Ok(ClvmExpr::call_op(
                                op::NOT,
                                [ClvmExpr::call_op(gt_op, [l, r])],
                            )),
                        }
                    }
                    BinOp::BitAnd => {
                        let bit_op = if is_int_ty(&lhs_ty) || is_int_ty(&rhs_ty) {
                            op::LOGAND
                        } else {
                            op::ALL
                        };
                        Ok(ClvmExpr::call_op(bit_op, [l, r]))
                    }
                    BinOp::BitOr => {
                        let bit_op = if is_int_ty(&lhs_ty) || is_int_ty(&rhs_ty) {
                            op::LOGIOR
                        } else {
                            op::ANY
                        };
                        Ok(ClvmExpr::call_op(bit_op, [l, r]))
                    }
                    BinOp::BitXor => Ok(ClvmExpr::call_op(op::LOGXOR, [l, r])),
                    BinOp::LogAnd | BinOp::LogOr => unreachable!(),
                }
            }

            Expr::StructInit { name, fields } => {
                if name == "Memos" && !self.structs.contains_key("Memos") {
                    let mv = if let Some((_, v)) = fields.first() {
                        self.lower_expr(fn_name, v, env, rec_self)?
                    } else {
                        ClvmExpr::nil()
                    };
                    return Ok(ClvmExpr::call_op(op::CONS, [mv, ClvmExpr::nil()]));
                }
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
                                acc = emit_clvm_list_append(spread_v, acc);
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

            Expr::ForMap {
                item_var,
                list_expr,
                filter_cond,
                body_stmts,
                result_expr,
            } => self.lower_for_map(
                fn_name,
                item_var,
                list_expr,
                filter_cond.as_deref(),
                body_stmts,
                result_expr,
                env,
                rec_self,
            ),

            Expr::Invoke { callee, args } => {
                // If `callee` is a known module function called with trailing `...spread`, e.g. `main(a, b, ...sol)`:
                if let Expr::Ident(cname) = callee.as_ref() {
                    if self.fns.contains_key(cname) && !env.contains_key(cname) {
                        let plain_args: Vec<Expr> = args
                            .iter()
                            .map(|item| match item {
                                ListItem::Elem(e) | ListItem::Spread(e) => e.clone(),
                            })
                            .collect();
                        return self.lower_call(fn_name, cname, &plain_args, env, rec_self);
                    }
                }
                let has_trailing_spread = matches!(args.last(), Some(ListItem::Spread(_)));
                let prog = self.lower_expr(fn_name, callee, env, rec_self)?;
                let mut arg_env = ClvmExpr::nil();
                for item in args.iter().rev() {
                    match item {
                        ListItem::Elem(e) => {
                            let v = self.lower_expr(fn_name, e, env, rec_self)?;
                            if has_trailing_spread {
                                if let (ClvmExpr::Atom(lb), ClvmExpr::Atom(rb)) = (&v, &arg_env) {
                                    if !lb.is_empty() && !rb.is_empty() {
                                        let lp = decode_clvm_int(lb);
                                        let rp = decode_clvm_int(rb);
                                        if lp >= 2 && rp >= 3 {
                                            let l_msb = 1u128 << (127 - (lp as u128).leading_zeros());
                                            let p = (lp as u128) - (l_msb >> 1);
                                            if p >= 1
                                                && path_first(p) == (lp as u128)
                                                && path_rest(p) == (rp as u128)
                                            {
                                                arg_env = ClvmExpr::path(p);
                                                continue;
                                            }
                                        }
                                    }
                                }
                            }
                            arg_env = ClvmExpr::call_op(op::CONS, [v, arg_env]);
                        }
                        ListItem::Spread(e) => {
                            let sv = self.lower_expr(fn_name, e, env, rec_self)?;
                            if arg_env.is_nil() {
                                arg_env = sv;
                            } else {
                                arg_env = emit_clvm_list_append(sv, arg_env);
                            }
                        }
                    }
                }
                Ok(ClvmExpr::call_op(op::APPLY, [prog, arg_env]))
            }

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
        let spread_base = provided.get("__spread_base").copied();
        let mut elems = Vec::new();
        let mut tail = ClvmExpr::nil();
        for sf in &sdecl.fields {
            if sf.is_ghost {
                continue;
            }
            let val_expr = if let Some(fixed) = &sf.fixed_value {
                self.lower_expr(fn_name, fixed, env, rec_self)?
            } else if let Some(p) = provided.get(sf.name.as_str()) {
                self.lower_expr(fn_name, p, env, rec_self)?
            } else if let Some(base_e) = spread_base {
                let proj = Expr::Field {
                    base: Box::new(base_e.clone()),
                    field: sf.name.clone(),
                };
                self.lower_expr(fn_name, &proj, env, rec_self)?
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

    /// Lower a closure literal to a CLVM program value. Captured outer variables are curried
    /// into the program at runtime (standard Chia curry layout), so the closure is called
    /// like any delegated puzzle: `(a closure (c arg0 (c arg1 ())))`.
    fn lower_lambda(
        &mut self,
        fn_name: &str,
        params: &[Param],
        ret_ty: Option<&TypeExpr>,
        body: &Expr,
        env: &BTreeMap<String, VarBinding>,
    ) -> Result<ClvmExpr, String> {
        if params.iter().any(|p| p.is_rest_spread) {
            return Err(format!(
                "closure in fn '{fn_name}': rest-spread (`...`) closure parameters are not supported"
            ));
        }
        let locals: BTreeSet<String> = env.keys().cloned().collect();
        let captures = closures::lambda_captures(params, body, &locals);
        let mut lifted_params = Vec::with_capacity(captures.len() + params.len());
        let mut capture_vals = Vec::with_capacity(captures.len());
        for name in &captures {
            let ty = self
                .infer_expr_type(&Expr::Ident(name.clone()), env)
                .unwrap_or_else(|| TypeExpr::Named("Any".into()));
            if let Some(sn) = extract_struct_name(Some(&ty)) {
                let is_linear = self.structs.get(&sn).is_some_and(|sd| sd.is_linear)
                    || matches!(sn.as_str(), "SingletonLineage" | "MojoBalance" | "TailMeltAuth");
                if is_linear {
                    return Err(format!(
                        "closure in fn '{fn_name}' cannot capture linear capability '{name}' ({sn}); pass it as a parameter and consume it exactly once instead"
                    ));
                }
            }
            capture_vals.push(self.lower_expr(fn_name, &Expr::Ident(name.clone()), env, None)?);
            lifted_params.push(Param {
                is_curried: true,
                is_rest_spread: false,
                name: name.clone(),
                ty,
            });
        }
        for p in params {
            let mut q = p.clone();
            q.is_curried = false;
            lifted_params.push(q);
        }
        self.lambda_counter += 1;
        let lifted = FnDecl {
            exported: false,
            is_inline: false,
            is_puzzle: true,
            is_spec: false,
            is_total: false,
            is_partial: false,
            abi: PuzzleAbi::ChiaStandard,
            name: format!("__closure_{fn_name}_{}", self.lambda_counter),
            params: lifted_params,
            ret_ty: ret_ty.cloned(),
            needs: Vec::new(),
            fails: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: None,
            max_cost: None,
            body: vec![Stmt::Return {
                value: Some(body.clone()),
                span: Span::default(),
            }],
            span: Span::default(),
        };
        let raw_body = {
            let mut sub = ClvmLowerer {
                consts: self.consts,
                const_types: self.const_types,
                byte_consts: self.byte_consts,
                structs: self.structs,
                fns: self.fns,
                use_q_curry_combinator: self.use_q_curry_combinator,
                unroll_structural_tree_hash: self.unroll_structural_tree_hash,
                solver: self.solver,
                crash_subsumed_guards: Vec::new(),
                z3_outcomes: &mut *self.z3_outcomes,
                target: self.target,
                lambda_counter: self.lambda_counter * 1000,
                untrusted_solution_vars: lifted.params.iter().map(|p| p.name.clone()).collect(),
                canonical_int_vars: BTreeMap::new(),
                active_fn_stack: self.active_fn_stack.clone(),
                lowered_node_count: self.lowered_node_count,
            };
            let lowered = sub.lower_puzzle_entrypoint(&lifted)?;
            let guards = std::mem::take(&mut sub.crash_subsumed_guards);
            drop(sub);
            self.crash_subsumed_guards.extend(guards);
            lowered
        };
        let (body_clvm, _) = superoptimize_clvm(
            &raw_body,
            OptConfig {
                target: self.target,
                ..OptConfig::default()
            },
        );
        if capture_vals.is_empty() {
            Ok(ClvmExpr::quote(body_clvm))
        } else {
            Ok(runtime_curry_expr(ClvmExpr::quote(body_clvm), capture_vals))
        }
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

        // 2a. Registry-driven checks shared with the language server.
        let user_shadowed = self.fns.contains_key(callee) || env.contains_key(callee);
        if let (false, Some(spec)) = (user_shadowed, blue_syntax::lookup_builtin(callee)) {
            let n = args.len();
            if n < spec.min_args || spec.max_args.is_some_and(|m| n > m) {
                return Err(format!(
                    "builtin '{callee}' called with {n} argument(s) in fn '{fn_name}'; signature: {}",
                    spec.signature
                ));
            }
            let hf2_only = spec.availability == blue_syntax::BuiltinAvailability::Hf2Only;
            if hf2_only && self.target != ClvmTarget::Hf2 {
                return Err(format!(
                    "builtin '{callee}' in fn '{fn_name}' requires `--target hf2`: it is not available in the Chia mainnet mempool until hard fork 2"
                ));
            }
            if let Some((opcode, _)) = direct_opcode_builtin(callee) {
                let mut lowered = Vec::with_capacity(n);
                for a in args {
                    lowered.push(self.lower_expr(fn_name, a, env, rec_self)?);
                }
                return Ok(ClvmExpr::call_op(opcode, lowered));
            }
            match callee {
                "curry" => {
                    let module_c = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                    let mut arg_cs = Vec::with_capacity(n - 1);
                    for a in &args[1..] {
                        arg_cs.push(self.lower_expr(fn_name, a, env, rec_self)?);
                    }
                    return Ok(runtime_curry_expr(module_c, arg_cs));
                }
                "keccak256" => {
                    let mut lowered = Vec::with_capacity(n);
                    for a in args {
                        lowered.push(self.lower_expr(fn_name, a, env, rec_self)?);
                    }
                    return Ok(ClvmExpr::call_op(op::KECCAK256, lowered));
                }
                "sha256tree" => {
                    return self.lower_call(
                        fn_name,
                        "tree_hash",
                        args,
                        env,
                        rec_self,
                    );
                }
                "tree_hash" if self.target == ClvmTarget::Hf2 => {
                    let x = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                    return Ok(ClvmExpr::call_op(op::SHA256TREE, [x]));
                }
                "keccak256_verify" if self.target == ClvmTarget::Hf2 => {
                    let data_c = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                    let hash_c = self.lower_expr(fn_name, &args[1], env, rec_self)?;
                    let check = ClvmExpr::call_op(
                        op::EQ,
                        [ClvmExpr::call_op(op::KECCAK256, [data_c]), hash_c],
                    );
                    return Ok(ClvmExpr::call_op(
                        op::APPLY,
                        [
                            ClvmExpr::call_op(
                                op::IF,
                                [
                                    check,
                                    ClvmExpr::nil(),
                                    ClvmExpr::quote(ClvmExpr::call_op(op::RAISE, [])),
                                ],
                            ),
                            ClvmExpr::nil(),
                        ],
                    ));
                }
                "secp256k1_verify" | "secp256r1_verify" if self.target == ClvmTarget::Hf2 => {
                    let opcode = if callee == "secp256k1_verify" {
                        op::SECP256K1_VERIFY_HF2
                    } else {
                        op::SECP256R1_VERIFY_HF2
                    };
                    let mut lowered = Vec::with_capacity(3);
                    for a in args {
                        lowered.push(self.lower_expr(fn_name, a, env, rec_self)?);
                    }
                    return Ok(ClvmExpr::call_op(opcode, lowered));
                }
                _ => {}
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
                if let Some(arg_ty) = self.infer_expr_type(&args[0], env) {
                    if is_guaranteed_atom_type(&arg_ty) {
                        let a = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                        return Ok(ClvmExpr::call_op(
                            op::SHA256,
                            [ClvmExpr::quote(ClvmExpr::int(1)), a],
                        ));
                    }
                }
                if self.unroll_structural_tree_hash {
                    if let Some(unrolled) =
                        self.try_unroll_structural_tree_hash(fn_name, &args[0], env, rec_self)?
                    {
                        return Ok(unrolled);
                    }
                }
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
            "divmod" if args.len() == 2 => {
                let l = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                let r = self.lower_expr(fn_name, &args[1], env, rec_self)?;
                return Ok(ClvmExpr::call_op(op::DIVMOD, [l, r]));
            }
            "gt_bytes" if args.len() == 2 => {
                let l = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                let r = self.lower_expr(fn_name, &args[1], env, rec_self)?;
                return Ok(ClvmExpr::call_op(op::GT_BYTES, [l, r]));
            }
            "deep_equal" if args.len() == 2 => {
                let ha = self.lower_expr(
                    fn_name,
                    &Expr::Call {
                        callee: "tree_hash".into(),
                        args: vec![args[0].clone()],
                    },
                    env,
                    rec_self,
                )?;
                let hb = self.lower_expr(
                    fn_name,
                    &Expr::Call {
                        callee: "tree_hash".into(),
                        args: vec![args[1].clone()],
                    },
                    env,
                    rec_self,
                )?;
                return Ok(ClvmExpr::call_op(op::EQ, [ha, hb]));
            }
            "secp256k1_verify" if args.len() == 3 => {
                let pk = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                let msg = self.lower_expr(fn_name, &args[1], env, rec_self)?;
                let sig = self.lower_expr(fn_name, &args[2], env, rec_self)?;
                return Ok(ClvmExpr::pair(
                    ClvmExpr::Atom(op::SECP256K1_VERIFY.to_vec()),
                    ClvmExpr::list([pk, msg, sig]),
                ));
            }
            "secp256r1_verify" if args.len() == 3 => {
                let pk = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                let msg = self.lower_expr(fn_name, &args[1], env, rec_self)?;
                let sig = self.lower_expr(fn_name, &args[2], env, rec_self)?;
                return Ok(ClvmExpr::pair(
                    ClvmExpr::Atom(op::SECP256R1_VERIFY.to_vec()),
                    ClvmExpr::list([pk, msg, sig]),
                ));
            }
            "keccak256_verify" if args.len() == 2 => {
                let data_c = self.lower_expr(fn_name, &args[0], env, rec_self)?;
                let hash_c = self.lower_expr(fn_name, &args[1], env, rec_self)?;
                let inner_prog = ClvmExpr::call_op(
                    op::APPLY,
                    [
                        ClvmExpr::call_op(
                            op::IF,
                            [
                                ClvmExpr::call_op(
                                    op::EQ,
                                    [
                                        ClvmExpr::call_op(op::KECCAK256, [ClvmExpr::path(2)]),
                                        ClvmExpr::path(3),
                                    ],
                                ),
                                ClvmExpr::nil(),
                                ClvmExpr::quote(ClvmExpr::call_op(op::RAISE, [])),
                            ],
                        ),
                        ClvmExpr::nil(),
                    ],
                );
                if let Some(static_len) = self.infer_static_byte_len(&args[0], env) {
                    let exact_cost = 1226i128 + 2 * (static_len as i128);
                    return Ok(ClvmExpr::call_op(
                        op::SOFTFORK,
                        [
                            ClvmExpr::quote(ClvmExpr::int(exact_cost)),
                            ClvmExpr::quote(ClvmExpr::int(1)),
                            ClvmExpr::quote(inner_prog),
                            ClvmExpr::call_op(op::CONS, [data_c, hash_c]),
                        ],
                    ));
                }
                if is_atom_or_quoted_const(&data_c) {
                    let dyn_cost = ClvmExpr::call_op(
                        op::ADD,
                        [
                            ClvmExpr::quote(ClvmExpr::int(1226)),
                            ClvmExpr::call_op(
                                op::MUL,
                                [
                                    ClvmExpr::call_op(op::STRLEN, [data_c.clone()]),
                                    ClvmExpr::quote(ClvmExpr::int(2)),
                                ],
                            ),
                        ],
                    );
                    return Ok(ClvmExpr::call_op(
                        op::SOFTFORK,
                        [
                            dyn_cost,
                            ClvmExpr::quote(ClvmExpr::int(1)),
                            ClvmExpr::quote(inner_prog),
                            ClvmExpr::call_op(op::CONS, [data_c, hash_c]),
                        ],
                    ));
                }
                let dyn_cost = ClvmExpr::call_op(
                    op::ADD,
                    [
                        ClvmExpr::quote(ClvmExpr::int(1226)),
                        ClvmExpr::call_op(
                            op::MUL,
                            [
                                ClvmExpr::call_op(op::STRLEN, [ClvmExpr::path(2)]),
                                ClvmExpr::quote(ClvmExpr::int(2)),
                            ],
                        ),
                    ],
                );
                let sf_body = ClvmExpr::call_op(
                    op::SOFTFORK,
                    [
                        dyn_cost,
                        ClvmExpr::quote(ClvmExpr::int(1)),
                        ClvmExpr::quote(inner_prog),
                        ClvmExpr::path(1),
                    ],
                );
                return Ok(ClvmExpr::call_op(
                    op::APPLY,
                    [
                        ClvmExpr::quote(sf_body),
                        ClvmExpr::call_op(op::CONS, [data_c, hash_c]),
                    ],
                ));
            }
            _ => {}
        }

        // 2b. First-class CLVM closure variable bound in `env`!
        if !self.fns.contains_key(callee) && env.contains_key(callee) {
            let prog = self.lower_expr(fn_name, &Expr::Ident(callee.to_string()), env, rec_self)?;
            let mut arg_env = ClvmExpr::nil();
            for a in args.iter().rev() {
                let v = self.lower_expr(fn_name, a, env, rec_self)?;
                arg_env = ClvmExpr::call_op(op::CONS, [v, arg_env]);
            }
            return Ok(ClvmExpr::call_op(op::APPLY, [prog, arg_env]));
        }

        // 3. Call to another function in the module
        let target = self
            .fns
            .get(callee)
            .cloned()
            .ok_or_else(|| format!("unknown function '{callee}' called in '{fn_name}'"))?;

        if self.active_fn_stack.iter().any(|s| s == &target.name) {
            return Err(format!(
                "mutual recursion cycle detected during lowering: {} -> {}",
                self.active_fn_stack.join(" -> "),
                target.name
            ));
        }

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
        let can_direct_inline = (target.is_inline || total_calls_in_module <= 1)
            && arg_exprs.iter().all(is_atom_or_quoted_const);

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

        // Single-call or `inline fn` helper with complex arguments: bind via open `(c ARG 1)` let-frames
        // (or zero-overhead direct substitution when straight-line single-use!)
        if target.is_inline || total_calls_in_module <= 1 {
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
        let mut unused_effects: Vec<ClvmExpr> = Vec::new();
        let mut callee_bindings: Vec<(String, VarBinding)> = Vec::new();

        let body_has_branch = stmts_contain_branch(&target.body);

        for (p, a_expr) in target.params.iter().zip(args.iter()) {
            let val = self.lower_expr(caller_name, a_expr, &cur_env, cur_rec.as_ref())?;
            let uses = count_var_uses_in_stmts(&p.name, &target.body, 1);
            if is_atom_or_quoted_const(&val) || (uses == 1 && !body_has_branch) {
                callee_bindings.push((
                    p.name.clone(),
                    VarBinding::InlineExpr {
                        expr: val,
                        ty: Some(p.ty.clone()),
                    },
                ));
            } else if uses == 0 {
                // Evaluate strict call argument for any trap/assertion effect before running body
                unused_effects.push(val);
            } else {
                // Push open `(c val 1)` frame so strict call-by-value argument executes eagerly once at entry!
                cur_env = shift_env_into_rest(&cur_env);
                cur_rec = cur_rec.map(|r| r.shift_into_rest());
                for eff in &mut unused_effects {
                    *eff = rebase_expr_paths(eff, 3);
                }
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
        for eff in unused_effects.into_iter().rev() {
            inner = ClvmExpr::call_op(op::IF, [ClvmExpr::nil(), eff, inner]);
        }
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

        if !items.is_empty() && self.use_q_curry_combinator {
            // Build runtime list of hashes `(c h0 (c h1 ...))` and invoke ultra-compact `Q_CURRY` combinator
            // `(a (q . Q_CURRY) (c mod_h runtime_list))`!
            // Uses 7..9-byte preimage SHA-256 primitives `(sha256 (q . 1))`, `(sha256 (q . 0x0101))`,
            // `(sha256 (q . 0x0102))`, `(sha256 (q . 0x0104))` (-104 B vs embedding 4x 32-byte constants!),
            // and `hoist_quoted_pool` deduplicates `Q_CURRY` across all call sites into a 1-byte pointer!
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

            let s_nil = ClvmExpr::call_op(op::SHA256, [ClvmExpr::quote(ClvmExpr::int(1))]);
            let s_one = ClvmExpr::call_op(
                op::SHA256,
                [ClvmExpr::quote(ClvmExpr::Atom(vec![0x01, 0x01]))],
            );

            let sha2_call = |a: ClvmExpr, b: ClvmExpr| -> ClvmExpr {
                ClvmExpr::call_op(op::SHA256, [two_prefix.clone(), a, b])
            };
            // Unified single-loop `CURRY_STEP` (`(CURRY_STEP . (op_preimage . (head_h . tail_list)))`):
            // `2` = `CURRY_STEP`, `5` = `0x0102` (top) or `0x0104` (step), `11` = `head_h`, `15` = `tail_list`!
            let rec_tail = ClvmExpr::call_op(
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
                                    ClvmExpr::quote(ClvmExpr::Atom(vec![0x01, 0x04])),
                                    ClvmExpr::path(15),
                                ],
                            ),
                        ],
                    ),
                ],
            );
            let tail_hash = make_lazy_if(ClvmExpr::path(15), rec_tail, s_one.clone());
            let curry_step = sha2_call(
                ClvmExpr::call_op(op::SHA256, [ClvmExpr::path(5)]),
                sha2_call(
                    sha2_call(s_one, ClvmExpr::path(11)),
                    sha2_call(tail_hash, s_nil),
                ),
            );
            let tramp2 = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
            let q_curry = ClvmExpr::call_op(
                op::APPLY,
                [
                    ClvmExpr::quote(tramp2),
                    ClvmExpr::call_op(
                        op::CONS,
                        [
                            ClvmExpr::quote(curry_step),
                            ClvmExpr::call_op(
                                op::CONS,
                                [
                                    ClvmExpr::quote(ClvmExpr::Atom(vec![0x01, 0x02])),
                                    ClvmExpr::path(1),
                                ],
                            ),
                        ],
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
        let flat_clvm =
            self.lower_flat_recursive_helper(caller_name, rec_fn, args, caller_env, caller_rec)?;
        let try_huffman = rec_fn.params.len() >= 4 || rec_fn.abi == PuzzleAbi::PackedHuffman;
        if !try_huffman {
            return Ok(flat_clvm);
        }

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

        let tramp = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
        let huffman_clvm = ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(tramp),
                ClvmExpr::call_op(op::CONS, [ClvmExpr::quote(body_clvm), init_tree]),
            ],
        );

        if rec_fn.abi == PuzzleAbi::PackedHuffman
            || huffman_clvm.serialized_len() < flat_clvm.serialized_len()
        {
            Ok(huffman_clvm)
        } else {
            Ok(flat_clvm)
        }
    }

    fn lower_flat_recursive_helper(
        &mut self,
        caller_name: &str,
        rec_fn: &FnDecl,
        args: &[Expr],
        caller_env: &BTreeMap<String, VarBinding>,
        caller_rec: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        // Reorder private helper params so loop-varying params come first and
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

    #[allow(clippy::too_many_arguments)]
    fn lower_for_map(
        &mut self,
        fn_name: &str,
        item_var: &str,
        list_expr: &Expr,
        filter_cond: Option<&Expr>,
        body_stmts: &[Stmt],
        result_expr: &Expr,
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        // Environment inside map/filter loop: `(LOOP . (LIST . OUTER_ENV))`
        // - `2` = `LOOP`
        // - `3` = `(LIST . OUTER_ENV)` -> `5` = `LIST`, `7` = `OUTER_ENV`
        // - `item_var` = `(f LIST)` = `path_first(5)` = `9`, `LIST.rest` = `path_rest(5)` = `13`!
        let mut loop_env = shift_env_to_base(env, 7);
        let item_ty = match self.infer_expr_type(list_expr, env) {
            Some(TypeExpr::List(inner)) => Some(*inner),
            _ => None,
        };
        loop_env.insert(
            item_var.to_string(),
            VarBinding::Path {
                path: path_first(5),
                ty: item_ty,
            },
        );

        let mut step_stmts = body_stmts.to_vec();
        step_stmts.push(Stmt::Return {
            value: Some(result_expr.clone()),
            span: Span::default(),
        });
        let elem_clvm = self.lower_fn_body(fn_name, &step_stmts, &loop_env, None)?;

        let rec_tail = ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::path(2),
                ClvmExpr::call_op(
                    op::CONS,
                    [
                        ClvmExpr::path(2),
                        ClvmExpr::call_op(
                            op::CONS,
                            [ClvmExpr::path(path_rest(5)), ClvmExpr::path(7)],
                        ),
                    ],
                ),
            ],
        );
        let cons_step = ClvmExpr::call_op(op::CONS, [elem_clvm, rec_tail.clone()]);
        let step_body = if let Some(fc) = filter_cond {
            let fc_clvm = self.lower_expr(fn_name, fc, &loop_env, None)?;
            make_lazy_if(fc_clvm, cons_step, rec_tail)
        } else {
            cons_step
        };
        let loop_body = make_lazy_if(ClvmExpr::path(5), step_body, ClvmExpr::nil());

        let init_list = self.lower_expr(fn_name, list_expr, env, rec_self)?;
        let tramp = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
        Ok(ClvmExpr::call_op(
            op::APPLY,
            [
                ClvmExpr::quote(tramp),
                ClvmExpr::call_op(
                    op::CONS,
                    [
                        ClvmExpr::quote(loop_body),
                        ClvmExpr::call_op(op::CONS, [init_list, ClvmExpr::path(1)]),
                    ],
                ),
            ],
        ))
    }

    fn lower_is_type_check(
        &self,
        v: &ClvmExpr,
        ty: &TypeExpr,
        known_inner_ty: Option<&TypeExpr>,
    ) -> ClvmExpr {
        match ty {
            TypeExpr::Nil | TypeExpr::Unit => ClvmExpr::call_op(op::NOT, [v.clone()]),
            TypeExpr::Named(n) if n == "Any" => ClvmExpr::quote(ClvmExpr::int(1)),
            TypeExpr::Named(n) if n == "Bytes" || n == "String" => {
                ClvmExpr::call_op(op::NOT, [ClvmExpr::call_op(op::LISTP, [v.clone()])])
            }
            TypeExpr::Named(n) if n == "Bytes32" => make_lazy_if(
                ClvmExpr::call_op(op::LISTP, [v.clone()]),
                ClvmExpr::nil(),
                ClvmExpr::call_op(
                    op::EQ,
                    [
                        ClvmExpr::call_op(op::STRLEN, [v.clone()]),
                        ClvmExpr::quote(ClvmExpr::int(32)),
                    ],
                ),
            ),
            TypeExpr::Named(n) if n == "PublicKey" || n == "Bytes48" || n == "G1Element" => {
                make_lazy_if(
                    ClvmExpr::call_op(op::LISTP, [v.clone()]),
                    ClvmExpr::nil(),
                    ClvmExpr::call_op(
                        op::EQ,
                        [
                            ClvmExpr::call_op(op::STRLEN, [v.clone()]),
                            ClvmExpr::quote(ClvmExpr::int(48)),
                        ],
                    ),
                )
            }
            TypeExpr::Named(n) if n == "Signature" || n == "G2Element" => make_lazy_if(
                ClvmExpr::call_op(op::LISTP, [v.clone()]),
                ClvmExpr::nil(),
                ClvmExpr::call_op(
                    op::EQ,
                    [
                        ClvmExpr::call_op(op::STRLEN, [v.clone()]),
                        ClvmExpr::quote(ClvmExpr::int(96)),
                    ],
                ),
            ),
            TypeExpr::Named(n) if n == "Int" => {
                ClvmExpr::call_op(op::NOT, [ClvmExpr::call_op(op::LISTP, [v.clone()])])
            }
            TypeExpr::Named(n) if n == "Bool" => make_lazy_if(
                ClvmExpr::call_op(op::LISTP, [v.clone()]),
                ClvmExpr::nil(),
                ClvmExpr::call_op(
                    op::ANY,
                    [
                        ClvmExpr::call_op(op::NOT, [v.clone()]),
                        ClvmExpr::call_op(op::EQ, [v.clone(), ClvmExpr::quote(ClvmExpr::int(1))]),
                    ],
                ),
            ),
            TypeExpr::Named(n) if n == "K1PublicKey" || n == "R1PublicKey" => make_lazy_if(
                ClvmExpr::call_op(op::LISTP, [v.clone()]),
                ClvmExpr::nil(),
                ClvmExpr::call_op(
                    op::EQ,
                    [
                        ClvmExpr::call_op(op::STRLEN, [v.clone()]),
                        ClvmExpr::quote(ClvmExpr::int(33)),
                    ],
                ),
            ),
            TypeExpr::Named(n) if n == "K1Signature" || n == "R1Signature" => make_lazy_if(
                ClvmExpr::call_op(op::LISTP, [v.clone()]),
                ClvmExpr::nil(),
                ClvmExpr::call_op(
                    op::EQ,
                    [
                        ClvmExpr::call_op(op::STRLEN, [v.clone()]),
                        ClvmExpr::quote(ClvmExpr::int(64)),
                    ],
                ),
            ),
            TypeExpr::Tuple(elems) if elems.len() == 2 => {
                let both_any = matches!(&elems[0], TypeExpr::Named(n) if n == "Any")
                    && matches!(&elems[1], TypeExpr::Named(n) if n == "Any");
                if both_any {
                    return ClvmExpr::call_op(op::LISTP, [v.clone()]);
                }
                let f_v = self.project_first(v);
                let r_v = self.project_rest(v);
                let c0 = self.lower_is_type_check(&f_v, &elems[0], None);
                let c1 = self.lower_is_type_check(&r_v, &elems[1], None);
                let both_inner = if matches!(&elems[0], TypeExpr::Named(n) if n == "Any") {
                    c1
                } else if matches!(&elems[1], TypeExpr::Named(n) if n == "Any") {
                    c0
                } else {
                    make_lazy_if(c0, c1, ClvmExpr::nil())
                };
                make_lazy_if(
                    ClvmExpr::call_op(op::LISTP, [v.clone()]),
                    both_inner,
                    ClvmExpr::nil(),
                )
            }
            TypeExpr::Named(sname) => {
                let builtin_sd;
                let maybe_sd = if let Some(sd) = self.structs.get(sname) {
                    Some(sd)
                } else if let Some(bsd) = builtin_condition_struct(sname) {
                    builtin_sd = bsd;
                    Some(&builtin_sd)
                } else {
                    None
                };
                if let Some(sdecl) = maybe_sd {
                    let runtime_fields: Vec<&StructField> =
                        sdecl.fields.iter().filter(|f| !f.is_ghost).collect();
                    let has_fixed = runtime_fields.iter().any(|f| f.fixed_value.is_some());
                    if has_fixed {
                        // If `known_inner_ty` is a non-nil condition type (`Condition`, `CatCondition`, `NftCondition`, `ActionCondition`),
                        // Chia consensus & the type system guarantee `v` is a non-empty condition list `(opcode ...)`,
                        // so we can test fixed discriminants directly without redundant `(l ...)` pair guards!
                        let guaranteed_cond_list =
                            known_inner_ty.is_some_and(is_known_condition_type);
                        let last_fixed_idx = runtime_fields
                            .iter()
                            .rposition(|f| f.fixed_value.is_some())
                            .unwrap_or(0);
                        if guaranteed_cond_list && last_fixed_idx == 0 {
                            let sf = runtime_fields[0];
                            let slot = if sf.is_rest_spread {
                                v.clone()
                            } else {
                                self.project_first(v)
                            };
                            if let Some(fv) = &sf.fixed_value {
                                if let Some(c_val) = eval_const_expr(fv, self.consts) {
                                    return if c_val.is_nil() {
                                        ClvmExpr::call_op(op::NOT, [slot])
                                    } else {
                                        ClvmExpr::call_op(op::EQ, [slot, ClvmExpr::quote(c_val)])
                                    };
                                }
                            }
                        }
                        // Build structural + discriminant check for structs with fixed opcode/tag fields
                        // (e.g. `CreateCoin` `opcode = 51`, `RunTail` `opcode = 51, puzzle_hash = nil, amount = -113`)!
                        let mut cur = v.clone();
                        let mut steps: Vec<(ClvmExpr, Option<ClvmExpr>)> = Vec::new();
                        for (idx, sf) in runtime_fields.into_iter().enumerate() {
                            if idx > last_fixed_idx {
                                break;
                            }
                            if sf.is_rest_spread {
                                if let Some(fv) = &sf.fixed_value {
                                    if let Some(c_val) = eval_const_expr(fv, self.consts) {
                                        let eq_chk = if c_val.is_nil() {
                                            ClvmExpr::call_op(op::NOT, [cur.clone()])
                                        } else {
                                            ClvmExpr::call_op(
                                                op::EQ,
                                                [cur.clone(), ClvmExpr::quote(c_val)],
                                            )
                                        };
                                        steps.push((
                                            ClvmExpr::quote(ClvmExpr::int(1)),
                                            Some(eq_chk),
                                        ));
                                    }
                                }
                                break;
                            }
                            let is_pair = ClvmExpr::call_op(op::LISTP, [cur.clone()]);
                            let slot = self.project_first(&cur);
                            let eq_chk = sf.fixed_value.as_ref().and_then(|fv| {
                                eval_const_expr(fv, self.consts).map(|c_val| {
                                    if c_val.is_nil() {
                                        ClvmExpr::call_op(op::NOT, [slot])
                                    } else {
                                        ClvmExpr::call_op(op::EQ, [slot, ClvmExpr::quote(c_val)])
                                    }
                                })
                            });
                            steps.push((is_pair, eq_chk));
                            cur = self.project_rest(&cur);
                        }
                        let mut acc = ClvmExpr::quote(ClvmExpr::int(1));
                        for (is_pair, eq_chk) in steps.into_iter().rev() {
                            let inner_ok = match eq_chk {
                                Some(chk) if acc == ClvmExpr::quote(ClvmExpr::int(1)) => chk,
                                Some(chk) => make_lazy_if(chk, acc, ClvmExpr::nil()),
                                None => acc,
                            };
                            acc = if is_pair == ClvmExpr::quote(ClvmExpr::int(1)) {
                                inner_ok
                            } else {
                                make_lazy_if(is_pair, inner_ok, ClvmExpr::nil())
                            };
                        }
                        return acc;
                    }
                }
                ClvmExpr::call_op(op::LISTP, [v.clone()])
            }
            _ => ClvmExpr::call_op(op::LISTP, [v.clone()]),
        }
    }

    // ========================================================================
    // Z3 Crash-Subsumption Prover Hook (`D4` — Zero-Byte Safe Narrowing!)
    // ========================================================================

    fn try_prove_z3_guard_erasure(
        &mut self,
        fn_name: &str,
        var_name: &str,
        target_ty: &TypeExpr,
        known_var_ty: Option<&TypeExpr>,
        downstream_stmts: &[Stmt],
    ) -> bool {
        let sname = if let Some(sn) = extract_struct_name(Some(target_ty)) {
            let has_fixed_discriminant = self
                .structs
                .get(&sn)
                .map(|sd| sd.fields.iter().any(|f| f.fixed_value.is_some()))
                .unwrap_or_else(|| builtin_condition_struct(&sn).is_some());
            if has_fixed_discriminant {
                return false;
            }
            sn
        } else if let TypeExpr::Tuple(elems) = target_ty {
            if elems.len() != 2 {
                return false;
            }
            let list_elem_ty = match known_var_ty {
                Some(TypeExpr::List(et)) if !self.untrusted_solution_vars.contains(var_name) => {
                    Some(et.as_ref())
                }
                _ => None,
            };
            let first_is_pure_any = matches!(&elems[0], TypeExpr::Named(n) if n == "Any")
                || list_elem_ty.is_some_and(|et| et == &elems[0]);
            let second_is_pure_any = matches!(&elems[1], TypeExpr::Named(n) if n == "Any")
                || list_elem_ty.is_some_and(|et| {
                    matches!(&elems[1], TypeExpr::List(rt) if rt.as_ref() == et)
                });
            if !first_is_pure_any || !second_is_pure_any {
                return false;
            }
            "Pair".to_string()
        } else {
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

    fn try_prove_z3_nonzero_div_erasure(
        &mut self,
        fn_name: &str,
        var_name: &str,
        downstream_stmts: &[Stmt],
    ) -> bool {
        if !stmts_unconditionally_div_by(var_name, downstream_stmts) {
            return false;
        }
        let v = SmtExpr::Var(var_name.to_string());
        let guard_holds = SmtExpr::And(vec![
            SmtExpr::Not(Box::new(SmtExpr::IsPair(Box::new(v.clone())))),
            SmtExpr::Not(Box::new(SmtExpr::IsNil(Box::new(v.clone())))),
        ]);
        let downstream_no_trap = SmtExpr::And(vec![
            SmtExpr::Not(Box::new(SmtExpr::IsPair(Box::new(v.clone())))),
            SmtExpr::Not(Box::new(SmtExpr::IsNil(Box::new(v)))),
        ]);
        let ob_name = format!("{fn_name}::{var_name}_nonzero_div_crash_subsumption");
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

    fn try_prove_z3_slice_bounds_erasure(
        &mut self,
        fn_name: &str,
        buf_var: &str,
        idx_var: &str,
        span_len: i128,
        downstream_stmts: &[Stmt],
    ) -> bool {
        if !stmts_unconditionally_slice(buf_var, idx_var, span_len, downstream_stmts) {
            return false;
        }
        let b_len = SmtExpr::Var(format!("__len_{buf_var}"));
        let idx = SmtExpr::Var(idx_var.to_string());
        let guard_holds = SmtExpr::And(vec![
            SmtExpr::Ge(Box::new(idx.clone()), Box::new(SmtExpr::IntLit(0))),
            SmtExpr::Le(
                Box::new(SmtExpr::Add(
                    Box::new(idx.clone()),
                    Box::new(SmtExpr::IntLit(span_len)),
                )),
                Box::new(b_len.clone()),
            ),
        ]);
        let downstream_no_trap = SmtExpr::And(vec![
            SmtExpr::Ge(Box::new(idx.clone()), Box::new(SmtExpr::IntLit(0))),
            SmtExpr::Le(
                Box::new(SmtExpr::Add(
                    Box::new(idx),
                    Box::new(SmtExpr::IntLit(span_len)),
                )),
                Box::new(b_len),
            ),
        ]);
        let ob_name = format!("{fn_name}::{buf_var}_slice_bounds_crash_subsumption");
        let outcome = self.solver.prove_crash_subsumption(
            ob_name.clone(),
            vec![
                (format!("__len_{buf_var}"), SmtSort::Int),
                (idx_var.to_string(), SmtSort::Int),
            ],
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
        let _ = self.try_prove_z3_guard_erasure(
            fn_name,
            bound_name,
            target_ty,
            None,
            downstream_stmts,
        );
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
            Expr::Int(_) | Expr::BigInt { .. } => Some(TypeExpr::Named("Int".into())),
            Expr::Lambda { params, ret_ty, .. } => Some(TypeExpr::Fn {
                params: params.clone(),
                ret: Box::new(ret_ty.clone().unwrap_or_else(|| TypeExpr::Named("Any".into()))),
            }),
            Expr::Bytes(b) if b.len() == 32 => Some(TypeExpr::Named("Bytes32".into())),
            Expr::Bytes(b) if b.len() == 48 => Some(TypeExpr::Named("Bytes48".into())),
            Expr::Bytes(_) | Expr::Str(_) => Some(TypeExpr::Named("Bytes".into())),
            Expr::Bool(_) => Some(TypeExpr::Named("Bool".into())),
            Expr::Nil => Some(TypeExpr::Nil),
            Expr::Ident(name) => {
                if let Some(b) = env.get(name) {
                    return match b {
                        VarBinding::Path { ty, .. } | VarBinding::InlineExpr { ty, .. } => {
                            ty.clone()
                        }
                    };
                }
                if let Some(ct) = self.const_types.get(name) {
                    return Some(ct.clone());
                }
                if let Some(ClvmExpr::Atom(bytes)) = self.consts.get(name) {
                    if bytes.len() == 32 {
                        return Some(TypeExpr::Named("Bytes32".into()));
                    } else if bytes.len() > 8 {
                        return Some(TypeExpr::Named("Bytes".into()));
                    } else {
                        return Some(TypeExpr::Named("Int".into()));
                    }
                }
                None
            }
            Expr::Index { .. } | Expr::Slice { .. } => Some(TypeExpr::Named("Bytes".into())),
            Expr::IsType { .. } => Some(TypeExpr::Named("Bool".into())),
            Expr::Tuple(elems) => {
                let mut ts = Vec::with_capacity(elems.len());
                for e in elems {
                    ts.push(
                        self.infer_expr_type(e, env)
                            .unwrap_or_else(|| TypeExpr::Named("Any".into())),
                    );
                }
                Some(TypeExpr::Tuple(ts))
            }
            Expr::Unary { op, expr: inner } => match op {
                UnaryOp::Neg if curve_kind(self.infer_expr_type(inner, env).as_ref()).is_some() => {
                    self.infer_expr_type(inner, env)
                }
                UnaryOp::Neg => Some(TypeExpr::Named("Int".into())),
                UnaryOp::Not => Some(TypeExpr::Named("Bool".into())),
            },
            Expr::Binary { op, left, right }
                if curve_binary_opcode(
                    *op,
                    self.infer_expr_type(left, env).as_ref(),
                    self.infer_expr_type(right, env).as_ref(),
                )
                .is_some() =>
            {
                self.infer_expr_type(left, env)
            }
            Expr::Binary {
                op: BinOp::Mul,
                left,
                right,
            } if matches!(self.infer_expr_type(left, env), Some(TypeExpr::Named(ref n)) if n == "Int")
                && curve_kind(self.infer_expr_type(right, env).as_ref()).is_some() =>
            {
                self.infer_expr_type(right, env)
            }
            Expr::Binary { op, left, right } => {
                let lt = self.infer_expr_type(left, env);
                let rt = self.infer_expr_type(right, env);
                let is_b = |t: &Option<TypeExpr>| {
                    matches!(
                        t,
                        Some(TypeExpr::Named(ref n))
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
                            )
                    )
                };
                let is_i =
                    |t: &Option<TypeExpr>| matches!(t, Some(TypeExpr::Named(ref n)) if n == "Int");
                match op {
                    BinOp::Add => {
                        if is_b(&lt) || is_b(&rt) {
                            Some(TypeExpr::Named("Bytes".into()))
                        } else {
                            Some(TypeExpr::Named("Int".into()))
                        }
                    }
                    BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::Shl
                    | BinOp::Shr
                    | BinOp::UShr
                    | BinOp::BitXor => Some(TypeExpr::Named("Int".into())),
                    BinOp::BitAnd | BinOp::BitOr => {
                        if is_i(&lt) || is_i(&rt) {
                            Some(TypeExpr::Named("Int".into()))
                        } else {
                            Some(TypeExpr::Named("Bool".into()))
                        }
                    }
                    BinOp::LogAnd
                    | BinOp::LogOr
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::Lt
                    | BinOp::Le => Some(TypeExpr::Named("Bool".into())),
                }
            }
            Expr::Cast { ty, .. } => Some(ty.clone()),
            Expr::StructInit { name, .. } => Some(TypeExpr::Named(name.clone())),
            Expr::Invoke { callee, .. } => match self.infer_expr_type(callee, env) {
                Some(TypeExpr::Fn { ret, .. }) => Some(*ret),
                _ => None,
            },
            Expr::Call { callee, .. } if !self.fns.contains_key(callee) && direct_opcode_builtin(callee).is_some() => {
                direct_opcode_builtin(callee).map(|(_, t)| t)
            }
            Expr::Call { callee, .. } => match callee.as_str() {
                "sha256" | "tree_hash" | "sha256tree" | "tree_hash_atom" | "tree_hash_pair"
                | "curry_tree_hash" | "coinid" | "keccak256" => Some(TypeExpr::Named("Bytes32".into())),
                "curry" if !self.fns.contains_key(callee) => Some(TypeExpr::Named("Any".into())),
                "gt_bytes" | "deep_equal" => Some(TypeExpr::Named("Bool".into())),
                "divmod" => Some(TypeExpr::Tuple(vec![
                    TypeExpr::Named("Int".into()),
                    TypeExpr::Named("Int".into()),
                ])),
                _ => self.fns.get(callee).and_then(|f| f.ret_ty.clone()),
            },
            Expr::IfExpr {
                then_expr,
                else_expr,
                ..
            } => self
                .infer_expr_type(then_expr, env)
                .or_else(|| self.infer_expr_type(else_expr, env)),
            Expr::ForFold { init_expr, .. } => self.infer_expr_type(init_expr, env),
            Expr::ForMap { result_expr, .. } => {
                let elem_t = self
                    .infer_expr_type(result_expr, env)
                    .unwrap_or_else(|| TypeExpr::Named("Any".into()));
                Some(TypeExpr::List(Box::new(elem_t)))
            }
            Expr::Field { base, field } => {
                if field == "length" {
                    return Some(TypeExpr::Named("Int".into()));
                }
                let bty = self.infer_expr_type(base, env)?;
                if field == "first" {
                    match bty {
                        TypeExpr::List(inner) => return Some(*inner),
                        TypeExpr::Tuple(ts) if !ts.is_empty() => return Some(ts[0].clone()),
                        _ => {}
                    }
                }
                if field == "rest" {
                    match bty {
                        TypeExpr::List(_) => return Some(bty),
                        TypeExpr::Tuple(ts) if ts.len() == 2 => return Some(ts[1].clone()),
                        _ => {}
                    }
                }
                let sname = extract_struct_name(Some(&bty))?;
                let builtin_sd;
                let sdecl = if let Some(sd) = self.structs.get(&sname) {
                    sd
                } else {
                    let bsd = builtin_condition_struct(&sname)?;
                    builtin_sd = bsd;
                    &builtin_sd
                };
                sdecl
                    .fields
                    .iter()
                    .find(|f| f.name == *field)
                    .and_then(|f| f.ty.clone())
            }
            _ => None,
        }
    }

    fn try_unroll_structural_tree_hash(
        &mut self,
        fn_name: &str,
        expr: &Expr,
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<Option<ClvmExpr>, String> {
        if let Some(c_val) = eval_const_expr(expr, self.consts) {
            return Ok(Some(ClvmExpr::quote(ClvmExpr::Atom(
                c_val.sha256tree().to_vec(),
            ))));
        }

        let h_nil = ClvmExpr::call_op(op::SHA256, [ClvmExpr::quote(ClvmExpr::int(1))]);
        let sha_pair = |l: ClvmExpr, r: ClvmExpr| -> ClvmExpr {
            ClvmExpr::call_op(op::SHA256, [ClvmExpr::quote(ClvmExpr::int(2)), l, r])
        };

        match expr {
            Expr::Nil => Ok(Some(h_nil)),
            Expr::Tuple(elems) => {
                if elems.is_empty() {
                    return Ok(Some(h_nil));
                }
                let mut hashes = Vec::with_capacity(elems.len());
                for e in elems {
                    let Some(h) =
                        self.try_unroll_structural_tree_hash(fn_name, e, env, rec_self)?
                    else {
                        return Ok(None);
                    };
                    hashes.push(h);
                }
                let last = hashes.pop().unwrap();
                Ok(Some(
                    hashes
                        .into_iter()
                        .rev()
                        .fold(last, |acc, h| sha_pair(h, acc)),
                ))
            }
            Expr::ListLit(items) => {
                let mut acc = h_nil;
                for item in items.iter().rev() {
                    match item {
                        ListItem::Elem(e) => {
                            let Some(h) =
                                self.try_unroll_structural_tree_hash(fn_name, e, env, rec_self)?
                            else {
                                return Ok(None);
                            };
                            acc = sha_pair(h, acc);
                        }
                        ListItem::Spread(e) => {
                            if acc
                                == ClvmExpr::call_op(
                                    op::SHA256,
                                    [ClvmExpr::quote(ClvmExpr::int(1))],
                                )
                            {
                                let Some(sh) = self
                                    .try_unroll_structural_tree_hash(fn_name, e, env, rec_self)?
                                else {
                                    return Ok(None);
                                };
                                acc = sh;
                            } else {
                                return Ok(None);
                            }
                        }
                    }
                }
                Ok(Some(acc))
            }
            Expr::StructInit { name, fields } => {
                let Some(sdecl) = self.structs.get(name).cloned() else {
                    return Ok(None);
                };
                let provided: BTreeMap<&str, &Expr> =
                    fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
                let spread_base = provided.get("__spread_base").copied();
                let mut elem_hashes = Vec::new();
                let mut tail_hash = h_nil;
                for sf in &sdecl.fields {
                    if sf.is_ghost {
                        continue;
                    }
                    let fh = if let Some(fixed) = &sf.fixed_value {
                        let Some(h) =
                            self.try_unroll_structural_tree_hash(fn_name, fixed, env, rec_self)?
                        else {
                            return Ok(None);
                        };
                        h
                    } else if let Some(p) = provided.get(sf.name.as_str()) {
                        let Some(h) =
                            self.try_unroll_structural_tree_hash(fn_name, p, env, rec_self)?
                        else {
                            return Ok(None);
                        };
                        h
                    } else if let Some(base_e) = spread_base {
                        let proj = Expr::Field {
                            base: Box::new(base_e.clone()),
                            field: sf.name.clone(),
                        };
                        let Some(h) =
                            self.try_unroll_structural_tree_hash(fn_name, &proj, env, rec_self)?
                        else {
                            return Ok(None);
                        };
                        h
                    } else {
                        return Ok(None);
                    };
                    if sf.is_rest_spread {
                        tail_hash = fh;
                    } else {
                        elem_hashes.push(fh);
                    }
                }
                Ok(Some(
                    elem_hashes
                        .into_iter()
                        .rev()
                        .fold(tail_hash, |acc, h| sha_pair(h, acc)),
                ))
            }
            _ => {
                let Some(ty) = self.infer_expr_type(expr, env) else {
                    return Ok(None);
                };
                if is_guaranteed_atom_type(&ty) {
                    let v = self.lower_expr(fn_name, expr, env, rec_self)?;
                    return Ok(Some(ClvmExpr::call_op(
                        op::SHA256,
                        [ClvmExpr::quote(ClvmExpr::int(1)), v],
                    )));
                }
                let v = self.lower_expr(fn_name, expr, env, rec_self)?;
                Ok(self.try_unroll_known_type_clvm_hash(&v, &ty, 0))
            }
        }
    }

    fn try_unroll_known_type_clvm_hash(
        &self,
        clvm_val: &ClvmExpr,
        ty: &TypeExpr,
        depth: usize,
    ) -> Option<ClvmExpr> {
        if depth > 6 {
            return None;
        }
        if is_guaranteed_atom_type(ty) {
            return Some(ClvmExpr::call_op(
                op::SHA256,
                [ClvmExpr::quote(ClvmExpr::int(1)), clvm_val.clone()],
            ));
        }
        if !is_pure_cheap_inline_clvm(clvm_val) {
            return None;
        }
        let sha_pair = |l: ClvmExpr, r: ClvmExpr| -> ClvmExpr {
            ClvmExpr::call_op(op::SHA256, [ClvmExpr::quote(ClvmExpr::int(2)), l, r])
        };
        match ty {
            TypeExpr::Nil => Some(ClvmExpr::call_op(
                op::SHA256,
                [ClvmExpr::quote(ClvmExpr::int(1))],
            )),
            TypeExpr::Tuple(elems) if !elems.is_empty() => {
                let mut cur = clvm_val.clone();
                let mut hashes = Vec::with_capacity(elems.len());
                for (i, ety) in elems.iter().enumerate() {
                    let proj = if i + 1 == elems.len() {
                        cur.clone()
                    } else if let Some((head, tail)) = as_cons_pair(&cur) {
                        let f = head.clone();
                        cur = tail.clone();
                        f
                    } else {
                        let f = self.project_first(&cur);
                        cur = self.project_rest(&cur);
                        f
                    };
                    hashes.push(self.try_unroll_known_type_clvm_hash(&proj, ety, depth + 1)?);
                }
                let last = hashes.pop().unwrap();
                Some(
                    hashes
                        .into_iter()
                        .rev()
                        .fold(last, |acc, h| sha_pair(h, acc)),
                )
            }
            TypeExpr::Named(sname) => {
                let sdecl = self.structs.get(sname)?;
                let mut cur = clvm_val.clone();
                let mut elem_hashes = Vec::new();
                let mut has_spread = false;
                let mut tail_hash =
                    ClvmExpr::call_op(op::SHA256, [ClvmExpr::quote(ClvmExpr::int(1))]);
                for sf in &sdecl.fields {
                    if sf.is_ghost {
                        continue;
                    }
                    let Some(fty) = &sf.ty else {
                        return None;
                    };
                    if sf.is_rest_spread {
                        has_spread = true;
                        tail_hash = self.try_unroll_known_type_clvm_hash(&cur, fty, depth + 1)?;
                    } else if let Some((head, tail)) = as_cons_pair(&cur) {
                        let f = head.clone();
                        cur = tail.clone();
                        elem_hashes.push(self.try_unroll_known_type_clvm_hash(
                            &f,
                            fty,
                            depth + 1,
                        )?);
                    } else {
                        let f = self.project_first(&cur);
                        cur = self.project_rest(&cur);
                        elem_hashes.push(self.try_unroll_known_type_clvm_hash(
                            &f,
                            fty,
                            depth + 1,
                        )?);
                    }
                }
                // TH-01 Consensus Soundness: for runtime struct variables without a `...rest` spread
                // where `cur` is not statically known `()`, hash the actual residual tail via
                // `(sha256 (q . 1) cur)`!
                // - When `cur == ()` (valid proper struct list): `sha256(0x01 || "") == sha256(0x01)`.
                // - When `cur == Pair(x, y)` (extended list with smuggled trailing elements!):
                //   `op_sha256` TRAPS fail-closed (`"sha256 used on list"`), blocking trailing-element forgery!
                // - When `cur == Atom(b)` (improper dotted atom tail): `sha256(0x01 || b) == sha256tree(Atom(b))`,
                //   matching `--target hf2` `(sha256tree s)` 100% bit-for-bit!
                if !has_spread && !cur.is_nil() {
                    tail_hash =
                        ClvmExpr::call_op(op::SHA256, [ClvmExpr::quote(ClvmExpr::int(1)), cur]);
                }
                Some(
                    elem_hashes
                        .into_iter()
                        .rev()
                        .fold(tail_hash, |acc, h| sha_pair(h, acc)),
                )
            }
            _ => None,
        }
    }

    fn lower_assert_conjunction(
        &mut self,
        fn_name: &str,
        stmts: &[Stmt],
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        let mut cur_env = env.clone();
        let mut conds = Vec::with_capacity(stmts.len());
        for s in stmts {
            if let Stmt::Assert { cond, .. } = s {
                let mut sub = Vec::new();
                flatten_log_and_conjuncts(cond, &mut sub);
                for c in sub {
                    conds.push(self.lower_expr(fn_name, c, &cur_env, rec_self)?);
                    let (nt, _) = self.narrow_envs_for_cond(c, &cur_env);
                    cur_env = nt;
                }
            }
        }
        if conds.len() == 1 {
            Ok(conds.pop().unwrap())
        } else {
            Ok(ClvmExpr::call_op(op::ALL, conds))
        }
    }

    fn narrow_envs_for_cond(
        &self,
        cond: &Expr,
        env: &BTreeMap<String, VarBinding>,
    ) -> (BTreeMap<String, VarBinding>, BTreeMap<String, VarBinding>) {
        let mut t_env = env.clone();
        let mut e_env = env.clone();

        if let Expr::Unary {
            op: UnaryOp::Not,
            expr: neg_inner,
        } = cond
        {
            let (sub_t, sub_e) = self.narrow_envs_for_cond(neg_inner, env);
            return (sub_e, sub_t);
        }

        if let Expr::Binary {
            op: BinOp::LogAnd | BinOp::BitAnd,
            left,
            right,
        } = cond
        {
            let (t1, _) = self.narrow_envs_for_cond(left, env);
            let (t2, _) = self.narrow_envs_for_cond(right, &t1);
            return (t2, e_env);
        }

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
        Expr::Invoke { callee, args } => {
            expr_preserves_param(fn_name, param_idx, param_name, callee)
                && args.iter().all(|i| match i {
                    ListItem::Elem(e) | ListItem::Spread(e) => {
                        expr_preserves_param(fn_name, param_idx, param_name, e)
                    }
                })
        }
        Expr::Index { base, index } => {
            expr_preserves_param(fn_name, param_idx, param_name, base)
                && expr_preserves_param(fn_name, param_idx, param_name, index)
        }
        Expr::Slice { base, start, end } => {
            expr_preserves_param(fn_name, param_idx, param_name, base)
                && start
                    .as_deref()
                    .map(|s| expr_preserves_param(fn_name, param_idx, param_name, s))
                    .unwrap_or(true)
                && end
                    .as_deref()
                    .map(|e| expr_preserves_param(fn_name, param_idx, param_name, e))
                    .unwrap_or(true)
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
        Expr::Lambda { body, .. } => count_fn_calls_in_expr(fn_name, body) == 0,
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

fn is_atom_or_quoted_const(expr: &ClvmExpr) -> bool {
    match expr {
        ClvmExpr::Atom(_) => true,
        ClvmExpr::Pair(h, _) => matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]),
    }
}

fn is_guaranteed_atom_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Nil => true,
        TypeExpr::Named(n) => matches!(
            n.as_str(),
            "Int"
                | "Bytes"
                | "Bytes32"
                | "Bytes48"
                | "String"
                | "PublicKey"
                | "Signature"
                | "K1PublicKey"
                | "R1PublicKey"
                | "K1Signature"
                | "R1Signature"
                | "Bool"
        ),
        _ => false,
    }
}

fn flatten_log_and_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::LogAnd,
        left,
        right,
    } = expr
    {
        flatten_log_and_conjuncts(left, out);
        flatten_log_and_conjuncts(right, out);
    } else {
        out.push(expr);
    }
}

fn as_cons_pair(expr: &ClvmExpr) -> Option<(&ClvmExpr, &ClvmExpr)> {
    if let ClvmExpr::Pair(h, rest) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::CONS]) {
            if let ClvmExpr::Pair(first_arg, tail1) = rest.as_ref() {
                if let ClvmExpr::Pair(second_arg, end_nil) = tail1.as_ref() {
                    if end_nil.is_nil() {
                        return Some((first_arg.as_ref(), second_arg.as_ref()));
                    }
                }
            }
        }
    }
    None
}

fn stmts_are_pure_non_narrowing_asserts(stmts: &[Stmt]) -> bool {
    !stmts.is_empty()
        && stmts.iter().all(|s| match s {
            Stmt::Assert { cond, .. } => !expr_contains_is_type(cond),
            _ => false,
        })
}

fn expr_contains_is_type(expr: &Expr) -> bool {
    match expr {
        Expr::IsType { .. } => true,
        Expr::Unary { expr: i, .. } | Expr::Field { base: i, .. } | Expr::Cast { expr: i, .. } => {
            expr_contains_is_type(i)
        }
        Expr::Binary { left, right, .. } => {
            expr_contains_is_type(left) || expr_contains_is_type(right)
        }
        Expr::Call { args, .. } | Expr::Tuple(args) => args.iter().any(expr_contains_is_type),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_contains_is_type(cond)
                || expr_contains_is_type(then_expr)
                || expr_contains_is_type(else_expr)
        }
        _ => false,
    }
}

fn is_pure_cheap_inline_clvm(expr: &ClvmExpr) -> bool {
    if is_atom_or_quoted_const(expr) {
        return true;
    }
    if let ClvmExpr::Pair(h, rest) = expr {
        if let ClvmExpr::Atom(op_b) = h.as_ref() {
            if op_b.len() == 1 && matches!(op_b[0], op::CONS | op::FIRST | op::REST) {
                let mut cur = rest.as_ref();
                while let ClvmExpr::Pair(item, next) = cur {
                    if !is_pure_cheap_inline_clvm(item) {
                        return false;
                    }
                    cur = next.as_ref();
                }
                return cur.is_nil();
            }
        }
    }
    false
}

fn rebase_expr_paths(expr: &ClvmExpr, new_root: u128) -> ClvmExpr {
    // Preserve canonical lazy `if` `(a (i COND QT QE) 1)` by rebasing inside `QT` and `QE` while keeping `1`!
    if let ClvmExpr::Pair(h, args) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::APPLY]) {
            if let ClvmExpr::Pair(prog, tail1) = args.as_ref() {
                if let ClvmExpr::Pair(env_one, end_nil) = tail1.as_ref() {
                    if end_nil.is_nil()
                        && matches!(env_one.as_ref(), ClvmExpr::Atom(b) if b == &[1])
                    {
                        if let ClvmExpr::Pair(ih, iargs) = prog.as_ref() {
                            if matches!(ih.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                                if let ClvmExpr::Pair(c, r1) = iargs.as_ref() {
                                    if let ClvmExpr::Pair(qt, r2) = r1.as_ref() {
                                        if let ClvmExpr::Pair(qe, r3) = r2.as_ref() {
                                            if r3.is_nil() {
                                                let rebase_q = |q: &ClvmExpr| -> ClvmExpr {
                                                    if q.is_nil() {
                                                        ClvmExpr::nil()
                                                    } else if let ClvmExpr::Pair(qh, qr) = q {
                                                        if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE])
                                                        {
                                                            return ClvmExpr::quote(
                                                                rebase_expr_paths(qr, new_root),
                                                            );
                                                        }
                                                        rebase_expr_paths(q, new_root)
                                                    } else {
                                                        rebase_expr_paths(q, new_root)
                                                    }
                                                };
                                                return ClvmExpr::call_op(
                                                    op::APPLY,
                                                    [
                                                        ClvmExpr::call_op(
                                                            op::IF,
                                                            [
                                                                rebase_expr_paths(c, new_root),
                                                                rebase_q(qt),
                                                                rebase_q(qe),
                                                            ],
                                                        ),
                                                        ClvmExpr::path(1),
                                                    ],
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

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

fn unwrap_clvm_not(expr: &ClvmExpr) -> Option<ClvmExpr> {
    if let ClvmExpr::Pair(h, rest) = expr {
        if matches!(h.as_ref(), ClvmExpr::Atom(b) if b == &[op::NOT]) {
            if let ClvmExpr::Pair(arg, nil_tail) = rest.as_ref() {
                if nil_tail.is_nil() {
                    return Some((**arg).clone());
                }
            }
        }
    }
    None
}

fn make_lazy_if(cond: ClvmExpr, then_expr: ClvmExpr, else_expr: ClvmExpr) -> ClvmExpr {
    // `(i (not X) T E)` is universally equivalent over all `ClvmVal` to `(i X E T)`, saving 4 bytes & 325 cost!
    if let Some(inner_cond) = unwrap_clvm_not(&cond) {
        return make_lazy_if(inner_cond, else_expr, then_expr);
    }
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

/// Emit compact improper-tail recursive list append `(append left right)`:
/// Env inside `BODY` = `(LOOP . (A . B))` -> `2 = LOOP`, `5 = A` (`9 = (f A)`, `13 = (r A)`), `7 = B`.
fn emit_clvm_list_append(left: ClvmExpr, right: ClvmExpr) -> ClvmExpr {
    let rec = ClvmExpr::call_op(
        op::APPLY,
        [
            ClvmExpr::path(2),
            ClvmExpr::call_op(
                op::CONS,
                [
                    ClvmExpr::path(2),
                    ClvmExpr::call_op(op::CONS, [ClvmExpr::path(13), ClvmExpr::path(7)]),
                ],
            ),
        ],
    );
    let step = ClvmExpr::call_op(op::CONS, [ClvmExpr::path(9), rec]);
    let body = make_lazy_if(ClvmExpr::path(5), step, ClvmExpr::path(7));
    let tramp = ClvmExpr::call_op(op::APPLY, [ClvmExpr::path(2), ClvmExpr::path(1)]);
    ClvmExpr::call_op(
        op::APPLY,
        [
            ClvmExpr::quote(tramp),
            ClvmExpr::call_op(
                op::CONS,
                [
                    ClvmExpr::quote(body),
                    ClvmExpr::call_op(op::CONS, [left, right]),
                ],
            ),
        ],
    )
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

fn extract_slice_bounds_guard(expr: &Expr) -> Option<(String, String, i128)> {
    // Matches `idx >= 0 && idx + k <= buf.length`
    if let Expr::Binary {
        op: BinOp::LogAnd | BinOp::BitAnd,
        left,
        right,
    } = expr
    {
        if let (
            Expr::Binary {
                op: BinOp::Ge,
                left: l_idx,
                right: zero_e,
            },
            Expr::Binary {
                op: BinOp::Le,
                left: sum_e,
                right: len_e,
            },
        ) = (left.as_ref(), right.as_ref())
        {
            if let (
                Expr::Ident(idx_name),
                Expr::Int(0),
                Expr::Binary {
                    op: BinOp::Add,
                    left: s_idx,
                    right: s_right,
                },
                Expr::Field { base, field },
            ) = (
                l_idx.as_ref(),
                zero_e.as_ref(),
                sum_e.as_ref(),
                len_e.as_ref(),
            ) {
                if let Expr::Int(k) = s_right.as_ref() {
                    if field == "length" && *k >= 0 {
                        if let (Expr::Ident(s_idx_name), Expr::Ident(buf_name)) =
                            (s_idx.as_ref(), base.as_ref())
                        {
                            if s_idx_name == idx_name {
                                return Some((buf_name.clone(), idx_name.clone(), *k));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

fn stmts_unconditionally_slice(
    buf_var: &str,
    idx_var: &str,
    span_len: i128,
    stmts: &[Stmt],
) -> bool {
    for (idx, s) in stmts.iter().enumerate() {
        let rem = &stmts[idx + 1..];
        match s {
            Stmt::Prove { .. } => {}
            Stmt::Fail { .. } => return true,
            Stmt::Let { name, value, .. } => {
                let is_evaluated = name != "_" && count_var_uses_in_stmts(name, rem, 1) > 0;
                if is_evaluated && expr_unconditionally_slices(buf_var, idx_var, span_len, value) {
                    return true;
                }
                if name == buf_var || name == idx_var {
                    return false;
                }
            }
            Stmt::LetStructDestructure {
                bindings, value, ..
            } => {
                let any_used = bindings
                    .iter()
                    .any(|(_, al)| al != "_" && count_var_uses_in_stmts(al, rem, 1) > 0);
                if any_used && expr_unconditionally_slices(buf_var, idx_var, span_len, value) {
                    return true;
                }
                if bindings
                    .iter()
                    .any(|(_, al)| al == buf_var || al == idx_var)
                {
                    return false;
                }
            }
            Stmt::Emit { condition: e, .. } | Stmt::Assert { cond: e, .. } | Stmt::Expr(e) => {
                if expr_unconditionally_slices(buf_var, idx_var, span_len, e) {
                    return true;
                }
            }
            Stmt::Consume { args, .. } => {
                if args
                    .iter()
                    .any(|a| expr_unconditionally_slices(buf_var, idx_var, span_len, a))
                {
                    return true;
                }
            }
            Stmt::Return { value, .. } => {
                return value
                    .as_ref()
                    .is_some_and(|e| expr_unconditionally_slices(buf_var, idx_var, span_len, e));
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                if expr_unconditionally_slices(buf_var, idx_var, span_len, cond) {
                    return true;
                }
                if let Some(eb) = else_branch {
                    if stmts_unconditionally_slice(buf_var, idx_var, span_len, then_branch)
                        && stmts_unconditionally_slice(buf_var, idx_var, span_len, eb)
                    {
                        return true;
                    }
                }
                if branch_may_terminate(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| branch_may_terminate(eb))
                {
                    return false;
                }
            }
        }
    }
    false
}

fn expr_unconditionally_slices(buf_var: &str, idx_var: &str, span_len: i128, expr: &Expr) -> bool {
    match expr {
        Expr::Slice {
            base,
            start: Some(st),
            end: Some(en),
        } => {
            if matches!(base.as_ref(), Expr::Ident(b) if b == buf_var)
                && matches!(st.as_ref(), Expr::Ident(i) if i == idx_var)
                && matches!(
                    en.as_ref(),
                    Expr::Binary { op: BinOp::Add, left, right }
                        if matches!(left.as_ref(), Expr::Ident(i2) if i2 == idx_var)
                            && matches!(right.as_ref(), Expr::Int(k) if *k == span_len)
                )
            {
                return true;
            }
            expr_unconditionally_slices(buf_var, idx_var, span_len, base)
        }
        Expr::Binary {
            op: BinOp::LogAnd | BinOp::LogOr,
            left,
            ..
        } => expr_unconditionally_slices(buf_var, idx_var, span_len, left),
        Expr::Binary { left, right, .. } => {
            expr_unconditionally_slices(buf_var, idx_var, span_len, left)
                || expr_unconditionally_slices(buf_var, idx_var, span_len, right)
        }
        Expr::Unary { expr: inner, .. }
        | Expr::Field { base: inner, .. }
        | Expr::Cast { expr: inner, .. } => {
            expr_unconditionally_slices(buf_var, idx_var, span_len, inner)
        }
        Expr::Call { args, .. } => args
            .iter()
            .any(|a| expr_unconditionally_slices(buf_var, idx_var, span_len, a)),
        _ => false,
    }
}

fn extract_nonzero_var_guard(expr: &Expr) -> Option<String> {
    if let Expr::Binary {
        op: BinOp::Ne,
        left,
        right,
    } = expr
    {
        match (left.as_ref(), right.as_ref()) {
            (Expr::Ident(v), Expr::Int(0)) | (Expr::Int(0), Expr::Ident(v)) => {
                return Some(v.clone());
            }
            _ => {}
        }
    }
    None
}

fn stmts_unconditionally_div_by(var_name: &str, stmts: &[Stmt]) -> bool {
    for (idx, s) in stmts.iter().enumerate() {
        let rem = &stmts[idx + 1..];
        match s {
            Stmt::Prove { .. } => {}
            Stmt::Fail { .. } => return true,
            Stmt::Let { name, value, .. } => {
                let is_evaluated = name != "_" && count_var_uses_in_stmts(name, rem, 1) > 0;
                if is_evaluated && expr_unconditionally_divs_by(var_name, value) {
                    return true;
                }
                if name == var_name {
                    return false;
                }
            }
            Stmt::LetStructDestructure {
                bindings, value, ..
            } => {
                let any_used = bindings
                    .iter()
                    .any(|(_, al)| al != "_" && count_var_uses_in_stmts(al, rem, 1) > 0);
                if any_used && expr_unconditionally_divs_by(var_name, value) {
                    return true;
                }
                if bindings.iter().any(|(_, alias)| alias == var_name) {
                    return false;
                }
            }
            Stmt::Emit { condition: e, .. } | Stmt::Assert { cond: e, .. } | Stmt::Expr(e) => {
                if expr_unconditionally_divs_by(var_name, e) {
                    return true;
                }
            }
            Stmt::Consume { args, .. } => {
                if args
                    .iter()
                    .any(|a| expr_unconditionally_divs_by(var_name, a))
                {
                    return true;
                }
            }
            Stmt::Return { value, .. } => {
                return value
                    .as_ref()
                    .is_some_and(|e| expr_unconditionally_divs_by(var_name, e));
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                if expr_unconditionally_divs_by(var_name, cond) {
                    return true;
                }
                if let Some(eb) = else_branch {
                    if stmts_unconditionally_div_by(var_name, then_branch)
                        && stmts_unconditionally_div_by(var_name, eb)
                    {
                        return true;
                    }
                }
                if branch_may_terminate(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| branch_may_terminate(eb))
                {
                    return false;
                }
            }
        }
    }
    false
}

fn expr_unconditionally_divs_by(var_name: &str, expr: &Expr) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Div | BinOp::Mod,
            left,
            right,
        } => {
            matches!(right.as_ref(), Expr::Ident(id) if id == var_name)
                || expr_unconditionally_divs_by(var_name, left)
                || expr_unconditionally_divs_by(var_name, right)
        }
        Expr::Binary {
            op: BinOp::LogAnd | BinOp::LogOr,
            left,
            ..
        } => expr_unconditionally_divs_by(var_name, left),
        Expr::Binary { left, right, .. } => {
            expr_unconditionally_divs_by(var_name, left)
                || expr_unconditionally_divs_by(var_name, right)
        }
        Expr::Call { callee, args } => {
            (callee == "divmod"
                && args.len() == 2
                && matches!(&args[1], Expr::Ident(id) if id == var_name))
                || args
                    .iter()
                    .any(|a| expr_unconditionally_divs_by(var_name, a))
        }
        Expr::Invoke { callee, args } => {
            expr_unconditionally_divs_by(var_name, callee)
                || args.iter().any(|i| match i {
                    ListItem::Elem(e) | ListItem::Spread(e) => {
                        expr_unconditionally_divs_by(var_name, e)
                    }
                })
        }
        Expr::Unary { expr: inner, .. }
        | Expr::Field { base: inner, .. }
        | Expr::IsType { expr: inner, .. }
        | Expr::Cast { expr: inner, .. } => expr_unconditionally_divs_by(var_name, inner),
        Expr::Index { base, index } => {
            expr_unconditionally_divs_by(var_name, base)
                || expr_unconditionally_divs_by(var_name, index)
        }
        Expr::Slice { base, start, end } => {
            expr_unconditionally_divs_by(var_name, base)
                || start
                    .as_deref()
                    .is_some_and(|s| expr_unconditionally_divs_by(var_name, s))
                || end
                    .as_deref()
                    .is_some_and(|e| expr_unconditionally_divs_by(var_name, e))
        }
        Expr::StructInit { fields, .. } => fields
            .iter()
            .any(|(_, v)| expr_unconditionally_divs_by(var_name, v)),
        Expr::ListLit(items) => items.iter().any(|i| match i {
            ListItem::Elem(e) | ListItem::Spread(e) => expr_unconditionally_divs_by(var_name, e),
        }),
        Expr::Tuple(elems) => elems
            .iter()
            .any(|e| expr_unconditionally_divs_by(var_name, e)),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_unconditionally_divs_by(var_name, cond)
                || (expr_unconditionally_divs_by(var_name, then_expr)
                    && expr_unconditionally_divs_by(var_name, else_expr))
        }
        _ => false,
    }
}

fn branch_may_terminate(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Return { .. } | Stmt::Fail { .. } => true,
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            branch_may_terminate(then_branch)
                || else_branch
                    .as_ref()
                    .is_some_and(|eb| branch_may_terminate(eb))
        }
        _ => false,
    })
}

fn stmts_unconditionally_deref_field(var_name: &str, stmts: &[Stmt]) -> bool {
    let mut aliases = BTreeSet::new();
    aliases.insert(var_name.to_string());
    stmts_unconditionally_deref_with_aliases(&mut aliases, stmts)
}

fn stmts_unconditionally_deref_with_aliases(
    aliases: &mut BTreeSet<String>,
    stmts: &[Stmt],
) -> bool {
    for (idx, s) in stmts.iter().enumerate() {
        let rem = &stmts[idx + 1..];
        match s {
            Stmt::Prove { .. } => {}
            Stmt::Fail { .. } => return true,
            Stmt::Let { name, value, .. } => {
                let is_evaluated = name != "_" && count_var_uses_in_stmts(name, rem, 1) > 0;
                if is_evaluated && aliases.iter().any(|a| expr_derefs_field(a, value)) {
                    return true;
                }
                // Track alias `let m_args = args;` or `let m_args = args as T;`, and remove shadowed names!
                let stripped = match value {
                    Expr::Cast { expr: inner, .. } => inner.as_ref(),
                    other => other,
                };
                let is_alias_copy =
                    matches!(stripped, Expr::Ident(src_id) if aliases.contains(src_id));
                if is_alias_copy {
                    if name != "_" {
                        aliases.insert(name.clone());
                    }
                } else {
                    aliases.remove(name);
                    if aliases.is_empty() {
                        return false;
                    }
                }
            }
            Stmt::LetStructDestructure {
                bindings, value, ..
            } => {
                let any_used = bindings
                    .iter()
                    .any(|(_, al)| al != "_" && count_var_uses_in_stmts(al, rem, 1) > 0);
                if any_used && aliases.iter().any(|a| expr_derefs_field(a, value)) {
                    return true;
                }
                if any_used {
                    let stripped = match value {
                        Expr::Cast { expr: inner, .. } => inner.as_ref(),
                        other => other,
                    };
                    if let Expr::Ident(src_id) = stripped {
                        if aliases.contains(src_id) {
                            return true;
                        }
                    }
                }
                for (_, al) in bindings {
                    aliases.remove(al);
                }
                if aliases.is_empty() {
                    return false;
                }
            }
            Stmt::Emit {
                condition: value, ..
            }
            | Stmt::Assert { cond: value, .. }
            | Stmt::Expr(value) => {
                if aliases.iter().any(|a| expr_derefs_field(a, value)) {
                    return true;
                }
            }
            Stmt::Consume { args, .. } => {
                if args
                    .iter()
                    .any(|e| aliases.iter().any(|a| expr_derefs_field(a, e)))
                {
                    return true;
                }
            }
            Stmt::Return { value, .. } => {
                return value
                    .as_ref()
                    .is_some_and(|e| aliases.iter().any(|a| expr_derefs_field(a, e)));
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                if aliases.iter().any(|a| expr_derefs_field(a, cond)) {
                    return true;
                }
                if let Some(eb) = else_branch {
                    let mut ta = aliases.clone();
                    let mut ea = aliases.clone();
                    if stmts_unconditionally_deref_with_aliases(&mut ta, then_branch)
                        && stmts_unconditionally_deref_with_aliases(&mut ea, eb)
                    {
                        return true;
                    }
                }
                if branch_may_terminate(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| branch_may_terminate(eb))
                {
                    return false;
                }
            }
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
        Expr::Binary {
            op: BinOp::LogAnd | BinOp::LogOr,
            left,
            ..
        } => expr_derefs_field(var_name, left),
        Expr::Binary { left, right, .. } => {
            expr_derefs_field(var_name, left) || expr_derefs_field(var_name, right)
        }
        Expr::Call { args, .. } => args.iter().any(|a| expr_derefs_field(var_name, a)),
        Expr::Invoke { callee, args } => {
            expr_derefs_field(var_name, callee)
                || args.iter().any(|i| match i {
                    ListItem::Elem(e) | ListItem::Spread(e) => expr_derefs_field(var_name, e),
                })
        }
        Expr::Index { base, index } => {
            expr_derefs_field(var_name, base) || expr_derefs_field(var_name, index)
        }
        Expr::Slice { base, start, end } => {
            expr_derefs_field(var_name, base)
                || start
                    .as_deref()
                    .is_some_and(|s| expr_derefs_field(var_name, s))
                || end
                    .as_deref()
                    .is_some_and(|e| expr_derefs_field(var_name, e))
        }
        Expr::StructInit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_derefs_field(var_name, v))
        }
        Expr::ListLit(items) => items.iter().any(|i| match i {
            ListItem::Elem(e) | ListItem::Spread(e) => expr_derefs_field(var_name, e),
        }),
        Expr::Tuple(elems) => elems.iter().any(|e| expr_derefs_field(var_name, e)),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_derefs_field(var_name, cond)
                || (expr_derefs_field(var_name, then_expr)
                    && expr_derefs_field(var_name, else_expr))
        }
        Expr::ForFold {
            list_expr,
            init_expr,
            ..
        } => expr_derefs_field(var_name, list_expr) || expr_derefs_field(var_name, init_expr),
        Expr::ForMap { list_expr, .. } => expr_derefs_field(var_name, list_expr),
        // A lambda definition does NOT execute its body at definition time!
        Expr::Lambda { .. } => false,
        _ => false,
    }
}

fn is_canonical_int_clvm(expr: &ClvmExpr) -> bool {
    match expr {
        ClvmExpr::Atom(b) => b.is_empty(),
        ClvmExpr::Pair(head, rest) => {
            let ClvmExpr::Atom(hb) = head.as_ref() else {
                return false;
            };
            if hb.len() != 1 {
                return false;
            }
            match hb[0] {
                op::QUOTE => match rest.as_ref() {
                    ClvmExpr::Atom(b) if b.len() <= 15 => {
                        blue_clvm::encode_clvm_int(decode_clvm_int(b)) == *b
                    }
                    _ => false,
                },
                op::ADD
                | op::SUB
                | op::MUL
                | op::DIV
                | op::MOD
                | op::GT
                | op::GT_BYTES
                | op::NOT
                | op::LISTP
                | op::EQ
                | op::STRLEN
                | op::ASH
                | op::LSH
                | op::LOGAND
                | op::LOGIOR
                | op::LOGXOR
                | op::LOGNOT
                | op::ALL
                | op::ANY
                | op::MODPOW => true,
                op::IF => {
                    if let ClvmExpr::Pair(_, t_rest) = rest.as_ref() {
                        if let ClvmExpr::Pair(t, e_rest) = t_rest.as_ref() {
                            if let ClvmExpr::Pair(el, tail) = e_rest.as_ref() {
                                return tail.is_nil()
                                    && is_canonical_int_clvm(t)
                                    && is_canonical_int_clvm(el);
                            }
                        }
                    }
                    false
                }
                op::APPLY => {
                    if let ClvmExpr::Pair(prog, _) = rest.as_ref() {
                        if let ClvmExpr::Pair(ph, prest) = prog.as_ref() {
                            if matches!(ph.as_ref(), ClvmExpr::Atom(b) if b == &[op::IF]) {
                                if let ClvmExpr::Pair(_, qt_rest) = prest.as_ref() {
                                    if let ClvmExpr::Pair(qt, qe_rest) = qt_rest.as_ref() {
                                        if let ClvmExpr::Pair(qe, tail) = qe_rest.as_ref() {
                                            if tail.is_nil() {
                                                let unq = |q: &ClvmExpr| -> Option<ClvmExpr> {
                                                    if q.is_nil() {
                                                        return Some(ClvmExpr::nil());
                                                    }
                                                    if let ClvmExpr::Pair(qh, qr) = q {
                                                        if matches!(qh.as_ref(), ClvmExpr::Atom(b) if b == &[op::QUOTE]) {
                                                            return Some((**qr).clone());
                                                        }
                                                    }
                                                    None
                                                };
                                                if let (Some(ut), Some(ue)) = (unq(qt), unq(qe)) {
                                                    return is_canonical_int_clvm(&ut)
                                                        && is_canonical_int_clvm(&ue);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    false
                }
                _ => false,
            }
        }
    }
}

fn expr_is_guaranteed_canonical_int(
    expr: &Expr,
    canon_vars: &BTreeSet<String>,
    consts: &BTreeMap<String, ClvmExpr>,
    byte_consts: &BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Int(_) | Expr::BigInt { .. } => true,
        Expr::Ident(id) => {
            canon_vars.contains(id)
                || (consts.contains_key(id)
                    && !byte_consts.contains(id)
                    && matches!(consts.get(id), Some(ClvmExpr::Atom(b)) if b.len() <= 16 && blue_clvm::try_decode_clvm_int(b).is_some()))
        }
        Expr::Unary { .. } => true,
        Expr::Binary {
            op:
                BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Mod
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::UShr
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::LogAnd
                | BinOp::LogOr,
            ..
        } => true,
        Expr::Binary {
            op: BinOp::Add,
            left,
            right,
        } => {
            expr_is_guaranteed_canonical_int(left, canon_vars, consts, byte_consts)
                || expr_is_guaranteed_canonical_int(right, canon_vars, consts, byte_consts)
        }
        Expr::Field { field, .. } if field == "length" => true,
        Expr::Call { callee, .. } if callee == "strlen" || callee == "modpow" => true,
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => {
            expr_is_guaranteed_canonical_int(then_expr, canon_vars, consts, byte_consts)
                && expr_is_guaranteed_canonical_int(else_expr, canon_vars, consts, byte_consts)
        }
        Expr::Block { expr: tail, .. } => {
            expr_is_guaranteed_canonical_int(tail, canon_vars, consts, byte_consts)
        }
        Expr::ForFold {
            acc_var,
            init_expr,
            result_expr,
            ..
        } => {
            if !expr_is_guaranteed_canonical_int(init_expr, canon_vars, consts, byte_consts) {
                return false;
            }
            let mut sub = canon_vars.clone();
            sub.insert(acc_var.clone());
            expr_is_guaranteed_canonical_int(result_expr, &sub, consts, byte_consts)
        }
        _ => false,
    }
}

fn collect_local_bindings_for_canon(
    stmts: &[Stmt],
    canon_vars: &mut BTreeSet<String>,
    tainted_vars: &mut BTreeSet<String>,
    consts: &BTreeMap<String, ClvmExpr>,
    byte_consts: &BTreeSet<String>,
) {
    let walk_expr = |e: &Expr,
                     cv: &mut BTreeSet<String>,
                     tv: &mut BTreeSet<String>| {
        blue_syntax::walk::visit_expr(e, &mut |sub| match sub {
            Expr::Block { stmts: bs, .. } => {
                collect_local_bindings_for_canon(bs, cv, tv, consts, byte_consts);
            }
            Expr::ForFold {
                item_var,
                acc_var,
                init_expr,
                body_stmts,
                result_expr,
                ..
            } => {
                tv.insert(item_var.clone());
                cv.remove(item_var);
                let init_ok =
                    expr_is_guaranteed_canonical_int(init_expr, cv, consts, byte_consts);
                if init_ok && !tv.contains(acc_var) {
                    cv.insert(acc_var.clone());
                } else {
                    tv.insert(acc_var.clone());
                    cv.remove(acc_var);
                }
                collect_local_bindings_for_canon(body_stmts, cv, tv, consts, byte_consts);
                if !expr_is_guaranteed_canonical_int(result_expr, cv, consts, byte_consts) {
                    tv.insert(acc_var.clone());
                    cv.remove(acc_var);
                }
            }
            Expr::ForMap {
                item_var,
                body_stmts,
                ..
            } => {
                tv.insert(item_var.clone());
                cv.remove(item_var);
                collect_local_bindings_for_canon(body_stmts, cv, tv, consts, byte_consts);
            }
            Expr::Lambda { params, .. } => {
                for p in params {
                    tv.insert(p.name.clone());
                    cv.remove(&p.name);
                }
            }
            _ => {}
        });
    };

    for st in stmts {
        match st {
            Stmt::Let { name, value, .. } => {
                walk_expr(value, canon_vars, tainted_vars);
                if !tainted_vars.contains(name)
                    && expr_is_guaranteed_canonical_int(value, canon_vars, consts, byte_consts)
                {
                    canon_vars.insert(name.clone());
                } else {
                    tainted_vars.insert(name.clone());
                    canon_vars.remove(name);
                }
            }
            Stmt::LetStructDestructure {
                bindings, value, ..
            } => {
                walk_expr(value, canon_vars, tainted_vars);
                for (_, alias) in bindings {
                    tainted_vars.insert(alias.clone());
                    canon_vars.remove(alias);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                walk_expr(cond, canon_vars, tainted_vars);
                collect_local_bindings_for_canon(
                    then_branch,
                    canon_vars,
                    tainted_vars,
                    consts,
                    byte_consts,
                );
                if let Some(eb) = else_branch {
                    collect_local_bindings_for_canon(
                        eb,
                        canon_vars,
                        tainted_vars,
                        consts,
                        byte_consts,
                    );
                }
            }
            Stmt::Prove { expr: e, .. }
            | Stmt::Emit { condition: e, .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Return { value: Some(e), .. }
            | Stmt::Expr(e) => walk_expr(e, canon_vars, tainted_vars),
            Stmt::Consume { args, .. } => {
                for a in args {
                    walk_expr(a, canon_vars, tainted_vars);
                }
            }
            Stmt::Fail { .. } | Stmt::Return { value: None, .. } => {}
        }
    }
}

fn compute_canonical_int_vars(
    puzzle_fn: &FnDecl,
    fns: &BTreeMap<String, FnDecl>,
    consts: &BTreeMap<String, ClvmExpr>,
    byte_consts: &BTreeSet<String>,
) -> BTreeMap<String, BTreeSet<String>> {
    let is_int_param = |p: &Param| matches!(&p.ty, TypeExpr::Named(n) if n == "Int");
    let any_curried = puzzle_fn.params.iter().any(|p| p.is_curried);

    let mut param_canon: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut has_external_caller: BTreeSet<String> = BTreeSet::new();

    for f in fns.values() {
        if f.name == puzzle_fn.name || f.is_puzzle {
            let curried_ints = puzzle_fn
                .params
                .iter()
                .filter(|p| any_curried && p.is_curried && is_int_param(p))
                .map(|p| p.name.clone())
                .collect();
            param_canon.insert(f.name.clone(), curried_ints);
        } else {
            let cand_ints = f
                .params
                .iter()
                .filter(|p| is_int_param(p))
                .map(|p| p.name.clone())
                .collect();
            param_canon.insert(f.name.clone(), cand_ints);
        }
        blue_syntax::walk::visit_stmts(&f.body, &mut |e| {
            if let Expr::Call { callee, .. } = e {
                if callee != &f.name {
                    has_external_caller.insert(callee.clone());
                }
            }
        });
    }

    for (fname, set) in &mut param_canon {
        if fname != &puzzle_fn.name && !has_external_caller.contains(fname) {
            set.clear();
        }
    }

    let mut full_canon: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    loop {
        full_canon.clear();
        for f in fns.values() {
            let mut cv = param_canon.get(&f.name).cloned().unwrap_or_default();
            let mut tv: BTreeSet<String> = f
                .params
                .iter()
                .filter(|p| !cv.contains(&p.name))
                .map(|p| p.name.clone())
                .collect();
            collect_local_bindings_for_canon(&f.body, &mut cv, &mut tv, consts, byte_consts);
            full_canon.insert(f.name.clone(), cv);
        }

        let mut changed = false;
        for f in fns.values() {
            let caller_cv = full_canon.get(&f.name).cloned().unwrap_or_default();
            blue_syntax::walk::visit_stmts(&f.body, &mut |e| {
                if let Expr::Call { callee, args } = e {
                    if let Some(target_fn) = fns.get(callee) {
                        if let Some(target_set) = param_canon.get_mut(callee) {
                            for (p, arg) in target_fn.params.iter().zip(args.iter()) {
                                if target_set.contains(&p.name)
                                    && !expr_is_guaranteed_canonical_int(
                                        arg,
                                        &caller_cv,
                                        consts,
                                        byte_consts,
                                    )
                                {
                                    target_set.remove(&p.name);
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            });
        }
        if !changed {
            break;
        }
    }

    full_canon
}

fn canonicalize_int_operand_for_eq(
    lowered: ClvmExpr,
    hir_expr: &Expr,
    env: &BTreeMap<String, VarBinding>,
    fn_canon: Option<&BTreeSet<String>>,
) -> ClvmExpr {
    if is_canonical_int_clvm(&lowered) {
        return lowered;
    }
    if let Expr::Ident(name) = hir_expr {
        if fn_canon.is_some_and(|s| s.contains(name)) {
            return lowered;
        }
        if let Some(VarBinding::InlineExpr { expr, .. }) = env.get(name) {
            if is_canonical_int_clvm(expr) {
                return lowered;
            }
        }
    }
    ClvmExpr::call_op(op::ADD, [lowered])
}

fn is_known_condition_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(n) => {
            n == "Condition"
                || n == "CatCondition"
                || n == "NftCondition"
                || n == "ActionCondition"
                || builtin_condition_struct(n).is_some()
                || blue_types::condition_capability(n).is_some()
        }
        TypeExpr::Union(parts) => !parts.is_empty() && parts.iter().all(is_known_condition_type),
        _ => false,
    }
}

fn fn_calls_self(fn_name: &str, stmts: &[Stmt]) -> bool {
    count_fn_calls_in_stmts(fn_name, stmts) > 0
}

/// Floor division matching CLVM's `/` and `divmod` (rounds toward negative infinity).
fn floor_div_i128(a: i128, b: i128) -> Option<i128> {
    let q = a.checked_div(b)?;
    if a % b != 0 && ((a < 0) != (b < 0)) {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CurveKind {
    /// BLS12-381 G1 (`PublicKey`, 48 bytes).
    G1,
    /// BLS12-381 G2 (`Signature`, 96 bytes).
    G2,
}

fn curve_kind(ty: Option<&TypeExpr>) -> Option<CurveKind> {
    match ty {
        Some(TypeExpr::Named(n)) if n == "PublicKey" || n == "G1Element" => Some(CurveKind::G1),
        Some(TypeExpr::Named(n)) if n == "Signature" || n == "G2Element" => Some(CurveKind::G2),
        // `PublicKey | nil`: arithmetic on it only type-checks on the non-nil member.
        Some(TypeExpr::Union(parts)) => {
            let mut kinds = parts
                .iter()
                .filter(|p| !matches!(p, TypeExpr::Nil | TypeExpr::Unit))
                .map(|p| curve_kind(Some(p)));
            let first = kinds.next()??;
            kinds.all(|k| k == Some(first)).then_some(first)
        }
        _ => None,
    }
}

/// Rue-compatible operator overloading on BLS points: `+`/`-` between points of the same
/// group and `*` by an integer scalar map to the G1/G2 opcodes instead of byte `concat`.
fn curve_binary_opcode(op: BinOp, lt: Option<&TypeExpr>, rt: Option<&TypeExpr>) -> Option<u8> {
    let is_int = |t: Option<&TypeExpr>| matches!(t, Some(TypeExpr::Named(n)) if n == "Int");
    match (curve_kind(lt), curve_kind(rt), op) {
        (Some(CurveKind::G1), Some(CurveKind::G1), BinOp::Add) => Some(op::POINT_ADD),
        (Some(CurveKind::G1), Some(CurveKind::G1), BinOp::Sub) => Some(op::G1_SUBTRACT),
        (Some(CurveKind::G2), Some(CurveKind::G2), BinOp::Add) => Some(op::G2_ADD),
        (Some(CurveKind::G2), Some(CurveKind::G2), BinOp::Sub) => Some(op::G2_SUBTRACT),
        (Some(CurveKind::G1), None, BinOp::Mul) if is_int(rt) => Some(op::G1_MULTIPLY),
        (Some(CurveKind::G2), None, BinOp::Mul) if is_int(rt) => Some(op::G2_MULTIPLY),
        _ => None,
    }
}

/// Builtins whose lowering is a single CLVM operator applied to all arguments.
fn direct_opcode_builtin(name: &str) -> Option<(u8, TypeExpr)> {
    let t = |n: &str| TypeExpr::Named(n.into());
    Some(match name {
        "point_add" | "g1_add" => (op::POINT_ADD, t("PublicKey")),
        "pubkey_for_exp" => (op::PUBKEY_FOR_EXP, t("PublicKey")),
        "g1_subtract" => (op::G1_SUBTRACT, t("PublicKey")),
        "g1_multiply" => (op::G1_MULTIPLY, t("PublicKey")),
        "g1_negate" => (op::G1_NEGATE, t("PublicKey")),
        "g2_add" => (op::G2_ADD, t("Signature")),
        "g2_subtract" => (op::G2_SUBTRACT, t("Signature")),
        "g2_multiply" => (op::G2_MULTIPLY, t("Signature")),
        "g2_negate" => (op::G2_NEGATE, t("Signature")),
        "g1_map" => (op::G1_MAP, t("PublicKey")),
        "g2_map" => (op::G2_MAP, t("Signature")),
        "bls_pairing_identity" => (op::BLS_PAIRING_IDENTITY, TypeExpr::Unit),
        "bls_verify" => (op::BLS_VERIFY, TypeExpr::Unit),
        "clvm_verify" => (op::VERIFY, TypeExpr::Unit),
        "modpow" => (op::MODPOW, t("Int")),
        "lognot" => (op::LOGNOT, t("Int")),
        "strlen" => (op::STRLEN, t("Int")),
        "concat" => (op::CONCAT, t("Bytes")),
        "substr" => (op::SUBSTR, t("Bytes")),
        _ => return None,
    })
}

/// Validate a `PublicKey` / `Signature` literal: exact length plus on-curve and subgroup checks
/// performed by running the consensus `point_add` / `g2_add` operator on it.
fn validate_bls_literal(bytes: &[u8], kind: CurveKind, what: &str) -> Result<(), String> {
    let (len, opcode, label) = match kind {
        CurveKind::G1 => (48, op::POINT_ADD, "PublicKey (G1)"),
        CurveKind::G2 => (96, op::G2_ADD, "Signature (G2)"),
    };
    if bytes.len() != len {
        return Err(format!(
            "{what}: {label} literal must be exactly {len} bytes, found {}",
            bytes.len()
        ));
    }
    if bytes[0] == 0xc0 && bytes[1..].iter().all(|&b| b == 0) {
        return Err(format!(
            "{what}: {label} literal cannot be the identity / point-at-infinity (0xc000..00); identity public keys and signatures forge BLS verification"
        ));
    }
    let prog = ClvmExpr::call_op(opcode, [ClvmExpr::quote(ClvmExpr::Atom(bytes.to_vec()))]);
    execute_puzzle(&prog, &ClvmExpr::nil(), None).map(|_| ()).map_err(|_| {
        format!("{what}: literal is not a valid {label} point (fails the on-curve/subgroup check)")
    })
}

/// Check every literal or folded constant bound to a `PublicKey`/`Signature` type across the module.
fn validate_bls_literals_in_module(
    module: &Module,
    consts: &BTreeMap<String, ClvmExpr>,
    byte_consts: &BTreeSet<String>,
    structs: &BTreeMap<String, StructDecl>,
    fns: &BTreeMap<String, FnDecl>,
) -> Result<(), String> {
    let const_bytes = |e: &Expr| -> Option<Vec<u8>> {
        if matches!(e, Expr::Nil) {
            return None;
        }
        match eval_const_expr_typed(e, consts, byte_consts)? {
            ClvmExpr::Atom(b) if !b.is_empty() => Some(b),
            _ => None,
        }
    };
    let check_expr_as_curve = |e: &Expr, ty: &TypeExpr, what: &str, errs: &mut Vec<String>| {
        if let Some(k) = curve_kind(Some(ty)) {
            if let Some(b) = const_bytes(e) {
                if let Err(msg) = validate_bls_literal(&b, k, what) {
                    errs.push(msg);
                }
            }
        }
    };
    #[allow(clippy::too_many_arguments)]
    fn check_stmts(
        stmts: &[Stmt],
        fn_name: &str,
        ret_ty: Option<&TypeExpr>,
        consts: &BTreeMap<String, ClvmExpr>,
        byte_consts: &BTreeSet<String>,
        structs: &BTreeMap<String, StructDecl>,
        fns: &BTreeMap<String, FnDecl>,
        errs: &mut Vec<String>,
    ) {
        let const_bytes = |e: &Expr| -> Option<Vec<u8>> {
            if matches!(e, Expr::Nil) {
                return None;
            }
            match eval_const_expr_typed(e, consts, byte_consts)? {
                ClvmExpr::Atom(b) if !b.is_empty() => Some(b),
                _ => None,
            }
        };
        let check_curve = |e: &Expr, ty: &TypeExpr, what: &str, errs: &mut Vec<String>| {
            if let Some(k) = curve_kind(Some(ty)) {
                if let Some(b) = const_bytes(e) {
                    if let Err(msg) = validate_bls_literal(&b, k, what) {
                        errs.push(msg);
                    }
                }
            }
        };
        for st in stmts {
            match st {
                Stmt::Let {
                    name,
                    ty: Some(ty),
                    value,
                    ..
                } => {
                    check_curve(
                        value,
                        ty,
                        &format!("let '{name}' in fn '{fn_name}'"),
                        errs,
                    );
                }
                Stmt::Return {
                    value: Some(val), ..
                } => {
                    if let Some(rt) = ret_ty {
                        check_curve(val, rt, &format!("return in fn '{fn_name}'"), errs);
                    }
                }
                Stmt::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    check_stmts(
                        then_branch,
                        fn_name,
                        ret_ty,
                        consts,
                        byte_consts,
                        structs,
                        fns,
                        errs,
                    );
                    if let Some(eb) = else_branch {
                        check_stmts(
                            eb,
                            fn_name,
                            ret_ty,
                            consts,
                            byte_consts,
                            structs,
                            fns,
                            errs,
                        );
                    }
                }
                _ => {}
            }
        }
        blue_syntax::walk::visit_stmts(stmts, &mut |e| match e {
            Expr::Cast { expr, ty } => {
                check_curve(expr, ty, &format!("in fn '{fn_name}'"), errs);
            }
            Expr::StructInit { name, fields } => {
                let bsd;
                let maybe_sd = if let Some(sd) = structs.get(name) {
                    Some(sd)
                } else if let Some(sd) = builtin_condition_struct(name) {
                    bsd = sd;
                    Some(&bsd)
                } else {
                    None
                };
                if let Some(sd) = maybe_sd {
                    for (fname, fexpr) in fields {
                        let resolved_fname = match (name.as_str(), fname.as_str()) {
                            (
                                "AggSigMe"
                                | "AggSigUnsafe"
                                | "AggSigParent"
                                | "AggSigPuzzle"
                                | "AggSigAmount"
                                | "AggSigPuzzleAmount"
                                | "AggSigParentAmount"
                                | "AggSigParentPuzzle",
                                "pubkey",
                            ) => "public_key",
                            _ => fname.as_str(),
                        };
                        if let Some(sf) = sd.fields.iter().find(|f| f.name == resolved_fname) {
                            if let Some(fty) = &sf.ty {
                                check_curve(
                                    fexpr,
                                    fty,
                                    &format!("field '{name}.{fname}' in fn '{fn_name}'"),
                                    errs,
                                );
                            }
                        }
                    }
                }
            }
            Expr::Call { callee, args } => {
                if let Some(target_fn) = fns.get(callee) {
                    for (p, a) in target_fn.params.iter().zip(args.iter()) {
                        check_curve(
                            a,
                            &p.ty,
                            &format!("arg '{}' to fn '{callee}' in fn '{fn_name}'", p.name),
                            errs,
                        );
                    }
                } else {
                    for (idx, a) in args.iter().enumerate() {
                        let expected_curve = match callee.as_str() {
                            "point_add" | "g1_add" | "g1_subtract" => Some(CurveKind::G1),
                            "g1_multiply" | "g1_negate" if idx == 0 => Some(CurveKind::G1),
                            "g2_add" | "g2_subtract" => Some(CurveKind::G2),
                            "g2_multiply" | "g2_negate" if idx == 0 => Some(CurveKind::G2),
                            "bls_pairing_identity" => {
                                Some(if idx % 2 == 0 { CurveKind::G1 } else { CurveKind::G2 })
                            }
                            "bls_verify" => {
                                if idx == 0 {
                                    Some(CurveKind::G2)
                                } else if idx % 2 == 1 {
                                    Some(CurveKind::G1)
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        if let Some(k) = expected_curve {
                            if let Some(b) = const_bytes(a) {
                                if let Err(msg) = validate_bls_literal(
                                    &b,
                                    k,
                                    &format!("arg {} to '{callee}' in fn '{fn_name}'", idx + 1),
                                ) {
                                    errs.push(msg);
                                }
                            }
                        }
                    }
                }
            }
            Expr::Block { stmts: inner, .. } => {
                check_stmts(
                    inner,
                    fn_name,
                    ret_ty,
                    consts,
                    byte_consts,
                    structs,
                    fns,
                    errs,
                );
            }
            _ => {}
        });
    }
    let mut errs = Vec::new();
    for item in &module.items {
        match item {
            Item::Const(c) => {
                check_expr_as_curve(&c.value, &c.ty, &format!("const '{}'", c.name), &mut errs);
            }
            Item::Fn(f) => check_stmts(
                &f.body,
                &f.name,
                f.ret_ty.as_ref(),
                consts,
                byte_consts,
                structs,
                fns,
                &mut errs,
            ),
            _ => {}
        }
    }
    errs.sort();
    errs.dedup();
    if errs.is_empty() {
        Ok(())
    } else {
        Err(errs.join("\n"))
    }
}

fn encode_unsigned_big_endian_bytes(mut v: u128) -> ClvmExpr {
    if v == 0 {
        return ClvmExpr::Atom(vec![0x00]);
    }
    let mut rev = Vec::new();
    while v > 0 {
        rev.push((v & 0xff) as u8);
        v >>= 8;
    }
    rev.reverse();
    ClvmExpr::Atom(rev)
}

impl<'a> ClvmLowerer<'a> {
    fn infer_static_byte_len(
        &self,
        expr: &Expr,
        env: &BTreeMap<String, VarBinding>,
    ) -> Option<usize> {
        if let Some(ClvmExpr::Atom(b)) =
            eval_const_expr_typed(expr, self.consts, self.byte_consts)
        {
            return Some(b.len());
        }
        match expr {
            Expr::Bytes(b) => Some(b.len()),
            Expr::Str(s) => Some(s.len()),
            Expr::Index { .. } => Some(1),
            Expr::Binary {
                op: BinOp::Add,
                left,
                right,
            } => {
                let ll = self.infer_static_byte_len(left, env)?;
                let rl = self.infer_static_byte_len(right, env)?;
                Some(ll + rl)
            }
            Expr::Cast { expr: inner, ty } => {
                Self::fixed_type_byte_len(ty).or_else(|| self.infer_static_byte_len(inner, env))
            }
            _ => {
                let ty = self.infer_expr_type(expr, env)?;
                Self::fixed_type_byte_len(&ty)
            }
        }
    }

    fn fixed_type_byte_len(ty: &TypeExpr) -> Option<usize> {
        match ty {
            TypeExpr::Named(n) => match n.as_str() {
                "Bytes32" => Some(32),
                "Bytes48" | "PublicKey" | "G1Element" => Some(48),
                "Signature" | "G2Element" => Some(96),
                "K1PublicKey" | "R1PublicKey" => Some(33),
                "K1Signature" | "R1Signature" => Some(64),
                _ => None,
            },
            _ => None,
        }
    }

    fn lower_single_emit_arm(
        &mut self,
        fn_name: &str,
        stmts: &[Stmt],
        env: &BTreeMap<String, VarBinding>,
        rec_self: Option<&RecursiveSelfInfo>,
    ) -> Result<ClvmExpr, String> {
        let mut arm_stmts = stmts[..stmts.len() - 1].to_vec();
        if let Stmt::Emit { condition, span } = &stmts[stmts.len() - 1] {
            arm_stmts.push(Stmt::Return {
                value: Some(condition.clone()),
                span: *span,
            });
        }
        self.lower_fn_body(fn_name, &arm_stmts, env, rec_self)
    }
}

fn is_single_emit_arm(stmts: &[Stmt]) -> bool {
    if stmts.is_empty() {
        return false;
    }
    let last_is_emit = matches!(stmts.last(), Some(Stmt::Emit { .. }));
    last_is_emit
        && stmts[..stmts.len() - 1]
            .iter()
            .all(|s| matches!(s, Stmt::Let { .. } | Stmt::Assert { .. }))
}

/// Resolve 2-hop mutual recursion (`A -> B -> A` where `!fn_calls_self(B)`) by alpha-renaming
/// `B`'s parameters and substituting `B(args...)` directly into `A`, turning `A` into a single
/// directly self-recursive function eligible for Blue's 7-byte Identity-Frame Trampoline!
fn inline_mutual_recursive_helpers(fns: &mut BTreeMap<String, FnDecl>) {
    let names: Vec<String> = fns.keys().cloned().collect();
    for a_name in &names {
        for b_name in &names {
            if a_name == b_name {
                continue;
            }
            let (Some(a_fn), Some(b_fn)) = (fns.get(a_name).cloned(), fns.get(b_name).cloned())
            else {
                continue;
            };
            if !b_fn.is_puzzle
                && !fn_calls_self(b_name, &b_fn.body)
                && count_fn_calls_in_stmts(b_name, &a_fn.body) > 0
                && count_fn_calls_in_stmts(a_name, &b_fn.body) > 0
            {
                let mut updated_a = a_fn.clone();
                updated_a.body = substitute_helper_in_stmts(&a_fn.body, &b_fn);
                fns.insert(a_name.clone(), updated_a);
            }
        }
    }
}

fn substitute_helper_in_stmts(stmts: &[Stmt], helper: &FnDecl) -> Vec<Stmt> {
    stmts
        .iter()
        .map(|s| match s {
            Stmt::Let {
                name,
                ty,
                value,
                span,
            } => Stmt::Let {
                name: name.clone(),
                ty: ty.clone(),
                value: substitute_helper_in_expr(value, helper),
                span: *span,
            },
            Stmt::Emit { condition, span } => Stmt::Emit {
                condition: substitute_helper_in_expr(condition, helper),
                span: *span,
            },
            Stmt::Consume {
                token,
                action,
                args,
                span,
            } => Stmt::Consume {
                token: token.clone(),
                action: action.clone(),
                args: args
                    .iter()
                    .map(|a| substitute_helper_in_expr(a, helper))
                    .collect(),
                span: *span,
            },
            Stmt::Assert {
                cond,
                fail_tag,
                span,
            } => Stmt::Assert {
                cond: substitute_helper_in_expr(cond, helper),
                fail_tag: fail_tag.clone(),
                span: *span,
            },
            Stmt::Fail { tag, span } => Stmt::Fail {
                tag: tag.clone(),
                span: *span,
            },
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                span,
            } => Stmt::If {
                cond: substitute_helper_in_expr(cond, helper),
                then_branch: substitute_helper_in_stmts(then_branch, helper),
                else_branch: else_branch
                    .as_ref()
                    .map(|eb| substitute_helper_in_stmts(eb, helper)),
                span: *span,
            },
            Stmt::Return { value, span } => Stmt::Return {
                value: value.as_ref().map(|v| substitute_helper_in_expr(v, helper)),
                span: *span,
            },
            Stmt::Expr(e) => Stmt::Expr(substitute_helper_in_expr(e, helper)),
            Stmt::LetStructDestructure {
                struct_name,
                bindings,
                allow_omitted,
                value,
                span,
            } => Stmt::LetStructDestructure {
                struct_name: struct_name.clone(),
                bindings: bindings.clone(),
                allow_omitted: *allow_omitted,
                value: substitute_helper_in_expr(value, helper),
                span: *span,
            },
            Stmt::Prove { expr, span } => Stmt::Prove {
                expr: substitute_helper_in_expr(expr, helper),
                span: *span,
            },
        })
        .collect()
}

fn substitute_helper_in_expr(expr: &Expr, helper: &FnDecl) -> Expr {
    match expr {
        Expr::Call { callee, args }
            if callee == &helper.name && args.len() == helper.params.len() =>
        {
            let new_args: Vec<Expr> = args
                .iter()
                .map(|a| substitute_helper_in_expr(a, helper))
                .collect();
            let mut rename_map = BTreeMap::new();
            let mut block_stmts = Vec::new();
            for (p, arg_val) in helper.params.iter().zip(new_args) {
                let fresh = format!("__mut_{}_{}", helper.name, p.name);
                rename_map.insert(p.name.clone(), fresh.clone());
                block_stmts.push(Stmt::Let {
                    name: fresh,
                    ty: Some(p.ty.clone()),
                    value: arg_val,
                    span: helper.span,
                });
            }
            let mut renamed_body = rename_vars_in_stmts(&helper.body, &rename_map);
            let tail = match renamed_body.pop() {
                Some(Stmt::Expr(e)) | Some(Stmt::Return { value: Some(e), .. }) => e,
                other => {
                    if let Some(s) = other {
                        renamed_body.push(s);
                    }
                    Expr::Nil
                }
            };
            block_stmts.extend(renamed_body);
            Expr::Block {
                stmts: block_stmts,
                expr: Box::new(tail),
            }
        }
        Expr::Call { callee, args } => Expr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| substitute_helper_in_expr(a, helper))
                .collect(),
        },
        Expr::Invoke { callee, args } => Expr::Invoke {
            callee: Box::new(substitute_helper_in_expr(callee, helper)),
            args: args
                .iter()
                .map(|i| match i {
                    ListItem::Elem(e) => ListItem::Elem(substitute_helper_in_expr(e, helper)),
                    ListItem::Spread(e) => ListItem::Spread(substitute_helper_in_expr(e, helper)),
                })
                .collect(),
        },
        Expr::Unary { op, expr: i } => Expr::Unary {
            op: *op,
            expr: Box::new(substitute_helper_in_expr(i, helper)),
        },
        Expr::Binary { op, left, right } => Expr::Binary {
            op: *op,
            left: Box::new(substitute_helper_in_expr(left, helper)),
            right: Box::new(substitute_helper_in_expr(right, helper)),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(substitute_helper_in_expr(base, helper)),
            field: field.clone(),
        },
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(substitute_helper_in_expr(base, helper)),
            index: Box::new(substitute_helper_in_expr(index, helper)),
        },
        Expr::Slice { base, start, end } => Expr::Slice {
            base: Box::new(substitute_helper_in_expr(base, helper)),
            start: start
                .as_ref()
                .map(|s| Box::new(substitute_helper_in_expr(s, helper))),
            end: end
                .as_ref()
                .map(|e| Box::new(substitute_helper_in_expr(e, helper))),
        },
        Expr::IsType { expr: i, ty } => Expr::IsType {
            expr: Box::new(substitute_helper_in_expr(i, helper)),
            ty: ty.clone(),
        },
        Expr::Cast { expr: i, ty } => Expr::Cast {
            expr: Box::new(substitute_helper_in_expr(i, helper)),
            ty: ty.clone(),
        },
        Expr::StructInit { name, fields } => Expr::StructInit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), substitute_helper_in_expr(v, helper)))
                .collect(),
        },
        Expr::ListLit(items) => Expr::ListLit(
            items
                .iter()
                .map(|i| match i {
                    ListItem::Elem(e) => ListItem::Elem(substitute_helper_in_expr(e, helper)),
                    ListItem::Spread(e) => ListItem::Spread(substitute_helper_in_expr(e, helper)),
                })
                .collect(),
        ),
        Expr::Tuple(elems) => Expr::Tuple(
            elems
                .iter()
                .map(|e| substitute_helper_in_expr(e, helper))
                .collect(),
        ),
        Expr::Block { stmts, expr: tail } => Expr::Block {
            stmts: substitute_helper_in_stmts(stmts, helper),
            expr: Box::new(substitute_helper_in_expr(tail, helper)),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(substitute_helper_in_expr(cond, helper)),
            then_expr: Box::new(substitute_helper_in_expr(then_expr, helper)),
            else_expr: Box::new(substitute_helper_in_expr(else_expr, helper)),
        },
        Expr::Lambda {
            params,
            ret_ty,
            body,
        } => Expr::Lambda {
            params: params.clone(),
            ret_ty: ret_ty.clone(),
            body: Box::new(substitute_helper_in_expr(body, helper)),
        },
        other => other.clone(),
    }
}

fn rename_vars_in_stmts(stmts: &[Stmt], map: &BTreeMap<String, String>) -> Vec<Stmt> {
    let mut cur_map = map.clone();
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            Stmt::Let {
                name,
                ty,
                value,
                span,
            } => {
                let new_val = rename_vars_in_expr(value, &cur_map);
                cur_map.remove(name);
                out.push(Stmt::Let {
                    name: name.clone(),
                    ty: ty.clone(),
                    value: new_val,
                    span: *span,
                });
            }
            Stmt::Emit { condition, span } => out.push(Stmt::Emit {
                condition: rename_vars_in_expr(condition, &cur_map),
                span: *span,
            }),
            Stmt::Consume {
                token,
                action,
                args,
                span,
            } => out.push(Stmt::Consume {
                token: cur_map.get(token).cloned().unwrap_or_else(|| token.clone()),
                action: action.clone(),
                args: args
                    .iter()
                    .map(|a| rename_vars_in_expr(a, &cur_map))
                    .collect(),
                span: *span,
            }),
            Stmt::Assert {
                cond,
                fail_tag,
                span,
            } => out.push(Stmt::Assert {
                cond: rename_vars_in_expr(cond, &cur_map),
                fail_tag: fail_tag.clone(),
                span: *span,
            }),
            Stmt::Fail { tag, span } => out.push(Stmt::Fail {
                tag: tag.clone(),
                span: *span,
            }),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                span,
            } => out.push(Stmt::If {
                cond: rename_vars_in_expr(cond, &cur_map),
                then_branch: rename_vars_in_stmts(then_branch, &cur_map),
                else_branch: else_branch
                    .as_ref()
                    .map(|eb| rename_vars_in_stmts(eb, &cur_map)),
                span: *span,
            }),
            Stmt::Return { value, span } => out.push(Stmt::Return {
                value: value.as_ref().map(|v| rename_vars_in_expr(v, &cur_map)),
                span: *span,
            }),
            Stmt::Expr(e) => out.push(Stmt::Expr(rename_vars_in_expr(e, &cur_map))),
            Stmt::LetStructDestructure {
                struct_name,
                bindings,
                allow_omitted,
                value,
                span,
            } => {
                let new_val = rename_vars_in_expr(value, &cur_map);
                for (_, alias) in bindings {
                    cur_map.remove(alias);
                }
                out.push(Stmt::LetStructDestructure {
                    struct_name: struct_name.clone(),
                    bindings: bindings.clone(),
                    allow_omitted: *allow_omitted,
                    value: new_val,
                    span: *span,
                });
            }
            Stmt::Prove { expr, span } => out.push(Stmt::Prove {
                expr: rename_vars_in_expr(expr, &cur_map),
                span: *span,
            }),
        }
    }
    out
}

fn rename_vars_in_expr(expr: &Expr, map: &BTreeMap<String, String>) -> Expr {
    match expr {
        Expr::Ident(id) => Expr::Ident(map.get(id).cloned().unwrap_or_else(|| id.clone())),
        Expr::Unary { op, expr: i } => Expr::Unary {
            op: *op,
            expr: Box::new(rename_vars_in_expr(i, map)),
        },
        Expr::Binary { op, left, right } => Expr::Binary {
            op: *op,
            left: Box::new(rename_vars_in_expr(left, map)),
            right: Box::new(rename_vars_in_expr(right, map)),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(rename_vars_in_expr(base, map)),
            field: field.clone(),
        },
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(rename_vars_in_expr(base, map)),
            index: Box::new(rename_vars_in_expr(index, map)),
        },
        Expr::Slice { base, start, end } => Expr::Slice {
            base: Box::new(rename_vars_in_expr(base, map)),
            start: start
                .as_ref()
                .map(|s| Box::new(rename_vars_in_expr(s, map))),
            end: end.as_ref().map(|e| Box::new(rename_vars_in_expr(e, map))),
        },
        Expr::IsType { expr: i, ty } => Expr::IsType {
            expr: Box::new(rename_vars_in_expr(i, map)),
            ty: ty.clone(),
        },
        Expr::Cast { expr: i, ty } => Expr::Cast {
            expr: Box::new(rename_vars_in_expr(i, map)),
            ty: ty.clone(),
        },
        Expr::Call { callee, args } => Expr::Call {
            callee: map.get(callee).cloned().unwrap_or_else(|| callee.clone()),
            args: args.iter().map(|a| rename_vars_in_expr(a, map)).collect(),
        },
        Expr::Invoke { callee, args } => Expr::Invoke {
            callee: Box::new(rename_vars_in_expr(callee, map)),
            args: args
                .iter()
                .map(|i| match i {
                    ListItem::Elem(e) => ListItem::Elem(rename_vars_in_expr(e, map)),
                    ListItem::Spread(e) => ListItem::Spread(rename_vars_in_expr(e, map)),
                })
                .collect(),
        },
        Expr::StructInit { name, fields } => Expr::StructInit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), rename_vars_in_expr(v, map)))
                .collect(),
        },
        Expr::ListLit(items) => Expr::ListLit(
            items
                .iter()
                .map(|i| match i {
                    ListItem::Elem(e) => ListItem::Elem(rename_vars_in_expr(e, map)),
                    ListItem::Spread(e) => ListItem::Spread(rename_vars_in_expr(e, map)),
                })
                .collect(),
        ),
        Expr::Tuple(elems) => {
            Expr::Tuple(elems.iter().map(|e| rename_vars_in_expr(e, map)).collect())
        }
        Expr::Block { stmts, expr: tail } => Expr::Block {
            stmts: rename_vars_in_stmts(stmts, map),
            expr: Box::new(rename_vars_in_expr(tail, map)),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(rename_vars_in_expr(cond, map)),
            then_expr: Box::new(rename_vars_in_expr(then_expr, map)),
            else_expr: Box::new(rename_vars_in_expr(else_expr, map)),
        },
        Expr::Lambda {
            params,
            ret_ty,
            body,
        } => {
            let mut inner = map.clone();
            for p in params {
                inner.remove(&p.name);
            }
            Expr::Lambda {
                params: params.clone(),
                ret_ty: ret_ty.clone(),
                body: Box::new(rename_vars_in_expr(body, &inner)),
            }
        }
        other => other.clone(),
    }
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
                            is_rest_spread: pp.is_rest_spread,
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
            | Stmt::LetStructDestructure { value, .. }
            | Stmt::Prove { expr: value, .. }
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
        Expr::Invoke { callee, args } => {
            count_fn_calls_in_expr(target, callee)
                + args
                    .iter()
                    .map(|i| match i {
                        ListItem::Elem(e) | ListItem::Spread(e) => {
                            count_fn_calls_in_expr(target, e)
                        }
                    })
                    .sum::<usize>()
        }
        Expr::Index { base, index } => {
            count_fn_calls_in_expr(target, base) + count_fn_calls_in_expr(target, index)
        }
        Expr::Slice { base, start, end } => {
            count_fn_calls_in_expr(target, base)
                + start
                    .as_deref()
                    .map(|s| count_fn_calls_in_expr(target, s))
                    .unwrap_or(0)
                + end
                    .as_deref()
                    .map(|e| count_fn_calls_in_expr(target, e))
                    .unwrap_or(0)
        }
        Expr::Tuple(elems) => elems
            .iter()
            .map(|e| count_fn_calls_in_expr(target, e))
            .sum(),
        Expr::Block { stmts, expr: tail } => {
            count_fn_calls_in_stmts(target, stmts) + count_fn_calls_in_expr(target, tail)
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
            item_var: _,
            list_expr,
            acc_var: _,
            init_expr,
            body_stmts,
            result_expr,
        } => {
            count_fn_calls_in_expr(target, list_expr)
                + count_fn_calls_in_expr(target, init_expr)
                + count_fn_calls_in_stmts(target, body_stmts)
                + count_fn_calls_in_expr(target, result_expr)
        }
        Expr::ForMap {
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
            ..
        } => {
            count_fn_calls_in_expr(target, list_expr)
                + filter_cond
                    .as_deref()
                    .map(|fc| count_fn_calls_in_expr(target, fc))
                    .unwrap_or(0)
                + count_fn_calls_in_stmts(target, body_stmts)
                + count_fn_calls_in_expr(target, result_expr)
        }
        Expr::Lambda { body, .. } => count_fn_calls_in_expr(target, body),
        _ => 0,
    }
}

fn count_var_uses_in_stmts(var: &str, stmts: &[Stmt], weight: u64) -> u64 {
    let mut total = 0u64;
    for s in stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                total += count_var_uses_in_expr(var, value, weight);
                if name == var {
                    break;
                }
            }
            Stmt::LetStructDestructure {
                bindings, value, ..
            } => {
                total += count_var_uses_in_expr(var, value, weight);
                if bindings.iter().any(|(_, alias)| alias == var) {
                    break;
                }
            }
            Stmt::Prove { .. } => {}
            Stmt::Emit {
                condition: value, ..
            }
            | Stmt::Assert { cond: value, .. }
            | Stmt::Return {
                value: Some(value), ..
            }
            | Stmt::Expr(value) => {
                total += count_var_uses_in_expr(var, value, weight);
            }
            Stmt::Consume { token, args, .. } => {
                total += (if token == var { weight } else { 0 })
                    + args
                        .iter()
                        .map(|a| count_var_uses_in_expr(var, a, weight))
                        .sum::<u64>();
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                total += count_var_uses_in_expr(var, cond, weight)
                    + count_var_uses_in_stmts(var, then_branch, weight)
                    + else_branch
                        .as_ref()
                        .map(|eb| count_var_uses_in_stmts(var, eb, weight))
                        .unwrap_or(0);
            }
            _ => {}
        }
    }
    total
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
        Expr::Call { callee, args } => {
            (if callee == var { weight } else { 0 })
                + args
                    .iter()
                    .map(|a| count_var_uses_in_expr(var, a, weight))
                    .sum::<u64>()
        }
        Expr::Invoke { callee, args } => {
            count_var_uses_in_expr(var, callee, weight)
                + args
                    .iter()
                    .map(|i| match i {
                        ListItem::Elem(e) | ListItem::Spread(e) => {
                            count_var_uses_in_expr(var, e, weight)
                        }
                    })
                    .sum::<u64>()
        }
        Expr::Index { base, index } => {
            count_var_uses_in_expr(var, base, weight) + count_var_uses_in_expr(var, index, weight)
        }
        Expr::Slice { base, start, end } => {
            count_var_uses_in_expr(var, base, weight)
                + start
                    .as_deref()
                    .map(|s| count_var_uses_in_expr(var, s, weight))
                    .unwrap_or(0)
                + end
                    .as_deref()
                    .map(|e| count_var_uses_in_expr(var, e, weight))
                    .unwrap_or(0)
        }
        Expr::Tuple(elems) => elems
            .iter()
            .map(|e| count_var_uses_in_expr(var, e, weight))
            .sum(),
        Expr::Block { stmts, expr: tail } => {
            count_var_uses_in_stmts(var, stmts, weight) + count_var_uses_in_expr(var, tail, weight)
        }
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
            item_var,
            list_expr,
            acc_var,
            init_expr,
            body_stmts,
            result_expr,
        } => {
            let body_v = if var == item_var || var == acc_var {
                0
            } else {
                count_var_uses_in_stmts(var, body_stmts, weight * 10)
                    + count_var_uses_in_expr(var, result_expr, weight * 10)
            };
            count_var_uses_in_expr(var, list_expr, weight)
                + count_var_uses_in_expr(var, init_expr, weight)
                + body_v
        }
        Expr::ForMap {
            item_var,
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
        } => {
            let body_v = if var == item_var {
                0
            } else {
                filter_cond
                    .as_deref()
                    .map(|fc| count_var_uses_in_expr(var, fc, weight * 10))
                    .unwrap_or(0)
                    + count_var_uses_in_stmts(var, body_stmts, weight * 10)
                    + count_var_uses_in_expr(var, result_expr, weight * 10)
            };
            count_var_uses_in_expr(var, list_expr, weight) + body_v
        }
        Expr::Lambda { params, body, .. } => {
            if params.iter().any(|p| p.name == var) {
                0
            } else {
                // A captured variable is read when the closure is built (and may be curried).
                count_var_uses_in_expr(var, body, weight.saturating_mul(2))
            }
        }
        _ => 0,
    }
}

fn prune_unreachable_fns(root: &FnDecl, fns: &mut BTreeMap<String, FnDecl>) {
    let all_names: Vec<String> = fns.keys().cloned().collect();
    let mut reachable = BTreeSet::new();
    let mut queue = vec![root.name.clone()];
    reachable.insert(root.name.clone());
    while let Some(cur) = queue.pop() {
        let body_opt = if cur == root.name {
            Some(&root.body)
        } else {
            fns.get(&cur).map(|f| &f.body)
        };
        if let Some(body) = body_opt {
            for cand in &all_names {
                if !reachable.contains(cand) && count_fn_calls_in_stmts(cand, body) > 0 {
                    reachable.insert(cand.clone());
                    queue.push(cand.clone());
                }
            }
        }
    }
    fns.retain(|k, _| reachable.contains(k));
}

fn count_curry_args_in_stmts(stmts: &[Stmt]) -> usize {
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
            | Stmt::Expr(value) => count_curry_args_in_expr(value),
            Stmt::Consume { args, .. } => args.iter().map(count_curry_args_in_expr).sum(),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                count_curry_args_in_expr(cond)
                    + count_curry_args_in_stmts(then_branch)
                    + else_branch
                        .as_ref()
                        .map(|eb| count_curry_args_in_stmts(eb))
                        .unwrap_or(0)
            }
            _ => 0,
        })
        .sum()
}

fn count_curry_args_in_expr(expr: &Expr) -> usize {
    match expr {
        Expr::Call { callee, args } => {
            let own = if callee == "curry_tree_hash" {
                match args.get(1) {
                    Some(Expr::ListLit(items)) => items.len(),
                    _ => 0,
                }
            } else {
                0
            };
            own + args.iter().map(count_curry_args_in_expr).sum::<usize>()
        }
        Expr::Invoke { callee, args } => {
            count_curry_args_in_expr(callee)
                + args
                    .iter()
                    .map(|i| match i {
                        ListItem::Elem(e) | ListItem::Spread(e) => count_curry_args_in_expr(e),
                    })
                    .sum::<usize>()
        }
        Expr::Index { base, index } => {
            count_curry_args_in_expr(base) + count_curry_args_in_expr(index)
        }
        Expr::Slice { base, start, end } => {
            count_curry_args_in_expr(base)
                + start.as_deref().map(count_curry_args_in_expr).unwrap_or(0)
                + end.as_deref().map(count_curry_args_in_expr).unwrap_or(0)
        }
        Expr::Tuple(elems) => elems.iter().map(count_curry_args_in_expr).sum(),
        Expr::Block { stmts, expr: tail } => {
            count_curry_args_in_stmts(stmts) + count_curry_args_in_expr(tail)
        }
        Expr::Unary { expr: i, .. }
        | Expr::Field { base: i, .. }
        | Expr::IsType { expr: i, .. }
        | Expr::Cast { expr: i, .. } => count_curry_args_in_expr(i),
        Expr::Binary { left, right, .. } => {
            count_curry_args_in_expr(left) + count_curry_args_in_expr(right)
        }
        Expr::StructInit { fields, .. } => fields
            .iter()
            .map(|(_, v)| count_curry_args_in_expr(v))
            .sum(),
        Expr::ListLit(items) => items
            .iter()
            .map(|i| match i {
                ListItem::Elem(e) | ListItem::Spread(e) => count_curry_args_in_expr(e),
            })
            .sum(),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            count_curry_args_in_expr(cond)
                + count_curry_args_in_expr(then_expr)
                + count_curry_args_in_expr(else_expr)
        }
        Expr::ForFold {
            list_expr,
            init_expr,
            body_stmts,
            result_expr,
            ..
        } => {
            count_curry_args_in_expr(list_expr)
                + count_curry_args_in_expr(init_expr)
                + count_curry_args_in_stmts(body_stmts)
                + count_curry_args_in_expr(result_expr)
        }
        Expr::ForMap {
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
            ..
        } => {
            count_curry_args_in_expr(list_expr)
                + filter_cond
                    .as_deref()
                    .map(count_curry_args_in_expr)
                    .unwrap_or(0)
                + count_curry_args_in_stmts(body_stmts)
                + count_curry_args_in_expr(result_expr)
        }
        Expr::Lambda { body, .. } => count_curry_args_in_expr(body),
        _ => 0,
    }
}

fn stmts_contain_branch(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::If { .. } => true,
        Stmt::Let { value, .. }
        | Stmt::Emit {
            condition: value, ..
        }
        | Stmt::Assert { cond: value, .. }
        | Stmt::Return {
            value: Some(value), ..
        }
        | Stmt::Expr(value) => expr_contains_branch(value),
        Stmt::Consume { args, .. } => args.iter().any(expr_contains_branch),
        _ => false,
    })
}

fn expr_contains_branch(expr: &Expr) -> bool {
    match expr {
        Expr::IfExpr { .. } | Expr::ForFold { .. } | Expr::ForMap { .. } => true,
        Expr::Binary { op, left, right } => {
            matches!(op, BinOp::LogAnd | BinOp::LogOr)
                || expr_contains_branch(left)
                || expr_contains_branch(right)
        }
        Expr::Unary { expr: i, .. }
        | Expr::Field { base: i, .. }
        | Expr::IsType { expr: i, .. }
        | Expr::Cast { expr: i, .. } => expr_contains_branch(i),
        Expr::Call { args, .. } | Expr::Tuple(args) => args.iter().any(expr_contains_branch),
        Expr::Invoke { callee, args } => {
            expr_contains_branch(callee)
                || args.iter().any(|i| match i {
                    ListItem::Elem(e) | ListItem::Spread(e) => expr_contains_branch(e),
                })
        }
        Expr::Index { base, index } => expr_contains_branch(base) || expr_contains_branch(index),
        Expr::Slice { base, start, end } => {
            expr_contains_branch(base)
                || start.as_deref().is_some_and(expr_contains_branch)
                || end.as_deref().is_some_and(expr_contains_branch)
        }
        Expr::Block { stmts, expr: tail } => {
            stmts_contain_branch(stmts) || expr_contains_branch(tail)
        }
        Expr::StructInit { fields, .. } => fields.iter().any(|(_, v)| expr_contains_branch(v)),
        Expr::ListLit(items) => items.iter().any(|i| match i {
            ListItem::Elem(e) | ListItem::Spread(e) => expr_contains_branch(e),
        }),
        _ => false,
    }
}

// ============================================================================
// First-Class Inline `test` Consensus Runner (`blue test`, Decision D11)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TestCaseResult {
    pub name: String,
    pub passed: bool,
    pub should_fail: bool,
    pub exec_cost: u64,
    pub puzzle_bytes: usize,
    pub detail: String,
}

/// Compile and execute all `test name() { ... }` blocks in `module` directly on `clvmr 0.22.0` (`ChiaDialect`).
pub fn run_module_tests(
    module_name: &str,
    module: &Module,
    opt_config: OptConfig,
) -> Result<Vec<TestCaseResult>, String> {
    // Always run static type, effect, and linear checks across the host module first
    check_module(module).map_err(|errs| errs.join("\n"))?;

    let mut results = Vec::new();
    for item in &module.items {
        let Item::Test(test_decl) = item else {
            continue;
        };

        // Build synthetic module where existing puzzle functions become callable helpers
        // and `__blue_test_<name>` is the zero-argument `#[puzzle]` entrypoint.
        let mut synth_items = Vec::with_capacity(module.items.len());
        let mut all_needs = BTreeSet::new();
        let mut all_fails = BTreeSet::new();
        for other in &module.items {
            match other {
                Item::Test(_) => {}
                Item::Fn(f) => {
                    let mut demoted = f.clone();
                    demoted.is_puzzle = false;
                    for n in &demoted.needs {
                        all_needs.insert(n.clone());
                    }
                    for fl in &demoted.fails {
                        all_fails.insert(fl.clone());
                    }
                    synth_items.push(Item::Fn(demoted));
                }
                keep => synth_items.push(keep.clone()),
            }
        }
        // Scan test body itself for direct `emit` / `fail` / `assert` capabilities
        collect_test_effects(&test_decl.body, &mut all_needs, &mut all_fails);

        let entry_name = format!("__blue_test_{}", test_decl.name);
        synth_items.push(Item::Fn(FnDecl {
            exported: true,
            is_inline: false,
            is_puzzle: true,
            is_spec: false,
            is_total: false,
            is_partial: false,
            abi: PuzzleAbi::ChiaStandard,
            name: entry_name.clone(),
            params: Vec::new(),
            ret_ty: Some(TypeExpr::Named("Any".into())),
            needs: all_needs.into_iter().collect(),
            fails: all_fails.into_iter().collect(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: None,
            max_cost: None,
            body: test_decl.body.clone(),
            span: test_decl.span,
        }));

        let synth_mod = Module {
            is_total: module.is_total,
            is_pqc_strict: module.is_pqc_strict,
            imports: module.imports.clone(),
            items: synth_items,
        };
        let compiled = compile_module(
            &format!("{module_name}::{}", test_decl.name),
            &synth_mod,
            opt_config,
        )?;
        let exec_res = execute_puzzle(&compiled.clvm_expr, &ClvmExpr::nil(), None);

        match (exec_res, test_decl.should_fail) {
            (Ok(metrics), false) => {
                if let Some(limit) = test_decl.max_cost {
                    if metrics.exec_cost > limit {
                        results.push(TestCaseResult {
                            name: test_decl.name.clone(),
                            passed: false,
                            should_fail: false,
                            exec_cost: metrics.exec_cost,
                            puzzle_bytes: compiled.puzzle_bytes,
                            detail: format!(
                                "exceeded #[max_cost({limit})]: actual CLVM exec cost = {}",
                                metrics.exec_cost
                            ),
                        });
                        continue;
                    }
                }
                results.push(TestCaseResult {
                    name: test_decl.name.clone(),
                    passed: true,
                    should_fail: false,
                    exec_cost: metrics.exec_cost,
                    puzzle_bytes: compiled.puzzle_bytes,
                    detail: format!("ok ({} CLVM cost)", metrics.exec_cost),
                });
            }
            (Err(_), true) => {
                results.push(TestCaseResult {
                    name: test_decl.name.clone(),
                    passed: true,
                    should_fail: true,
                    exec_cost: 0,
                    puzzle_bytes: compiled.puzzle_bytes,
                    detail: "ok (trapped `(x)` as expected)".to_string(),
                });
            }
            (Ok(metrics), true) => {
                results.push(TestCaseResult {
                    name: test_decl.name.clone(),
                    passed: false,
                    should_fail: true,
                    exec_cost: metrics.exec_cost,
                    puzzle_bytes: compiled.puzzle_bytes,
                    detail:
                        "expected failure (#[should_fail]), but spend succeeded without trapping"
                            .to_string(),
                });
            }
            (Err(err), false) => {
                results.push(TestCaseResult {
                    name: test_decl.name.clone(),
                    passed: false,
                    should_fail: false,
                    exec_cost: 0,
                    puzzle_bytes: compiled.puzzle_bytes,
                    detail: format!("CLVM execution trapped: {err}"),
                });
            }
        }
    }
    Ok(results)
}

fn collect_test_effects(
    stmts: &[Stmt],
    needs: &mut BTreeSet<String>,
    fails: &mut BTreeSet<String>,
) {
    for s in stmts {
        match s {
            Stmt::Assert { fail_tag, .. } => {
                fails.insert(
                    fail_tag
                        .clone()
                        .unwrap_or_else(|| "AssertionFailed".to_string()),
                );
            }
            Stmt::Fail { tag, .. } => {
                fails.insert(tag.clone());
            }
            Stmt::Emit {
                condition: Expr::StructInit { name, .. },
                ..
            } => {
                if let Some(cap) = blue_types::condition_capability(name) {
                    needs.insert(cap.to_string());
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_test_effects(then_branch, needs, fails);
                if let Some(eb) = else_branch {
                    collect_test_effects(eb, needs, fails);
                }
            }
            _ => {}
        }
    }
}

// ============================================================================
// Multi-Puzzle SpendBundle Protocol Verifier (`blue vp`, Decision D11)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProtocolMessageEndpoint {
    pub module: String,
    pub direction: String, // "send" | "receive"
    pub modes: Vec<u8>,
    pub domain_tags: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProtocolModuleSummary {
    pub module: String,
    pub mod_hash: String,
    pub puzzle_bytes: usize,
    pub needs: Vec<String>,
    pub z3_proven: usize,
    pub guards_erased: usize,
    pub translation_verified: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProtocolVerificationReport {
    pub modules_verified: Vec<ProtocolModuleSummary>,
    pub total_puzzle_bytes: usize,
    pub total_z3_proven: usize,
    pub total_guards_erased: usize,
    pub all_translation_receipts_valid: bool,
    pub message_endpoints: Vec<ProtocolMessageEndpoint>,
    pub unmatched_modes: Vec<String>,
    pub protocol_sound: bool,
}

#[cfg(not(target_arch = "wasm32"))]
pub fn verify_protocol_directory(dir: &Path) -> Result<ProtocolVerificationReport, String> {
    let mut files: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("cannot read protocol directory {}: {e}", dir.display()))?
        .filter_map(|e| e.ok().map(|de| de.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("blue"))
        .collect();
    files.sort();

    if files.is_empty() {
        return Err(format!(
            "no .blue puzzle modules found in {}",
            dir.display()
        ));
    }

    let mut loaded = Vec::new();
    for f in files {
        let stem = f
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("module")
            .to_string();
        let ast = load_module_with_imports(&f)?;
        // Skip pure shared libraries that have no `#[puzzle]` entrypoint (e.g., `dao_lib`, `lockup_lib`, `shrincs_lib`)
        let has_explicit_puzzle = ast
            .items
            .iter()
            .any(|it| matches!(it, Item::Fn(fn_d) if fn_d.is_puzzle));
        if has_explicit_puzzle {
            loaded.push((stem, ast));
        }
    }
    verify_protocol_modules(&loaded, OptConfig::default())
}

pub fn verify_protocol_modules(
    named_modules: &[(String, Module)],
    opt_config: OptConfig,
) -> Result<ProtocolVerificationReport, String> {
    let mut modules_verified = Vec::new();
    let mut total_puzzle_bytes = 0usize;
    let mut total_z3_proven = 0usize;
    let mut total_guards_erased = 0usize;
    let mut all_translation_receipts_valid = true;
    let mut message_endpoints = Vec::new();

    let mut sent_modes: BTreeSet<u8> = BTreeSet::new();
    let mut recv_modes: BTreeSet<u8> = BTreeSet::new();

    for (name, ast) in named_modules {
        let cm = compile_module(name, ast, opt_config)?;
        let mut consts = builtin_constants();
        for it in &ast.items {
            if let Item::Const(c) = it {
                if let Some(v) = eval_const_expr(&c.value, &consts) {
                    consts.insert(c.name.clone(), v);
                }
            }
        }

        let mut send_m = BTreeSet::new();
        let mut recv_m = BTreeSet::new();
        let mut send_tags = BTreeSet::new();
        let mut recv_tags = BTreeSet::new();

        for it in &ast.items {
            if let Item::Fn(f) = it {
                scan_stmts_for_messages(
                    &f.body,
                    &consts,
                    &mut send_m,
                    &mut recv_m,
                    &mut send_tags,
                    &mut recv_tags,
                );
            }
        }

        if !send_m.is_empty() || !send_tags.is_empty() || cm.needs.iter().any(|n| n == "Msg.Send") {
            for &m in &send_m {
                sent_modes.insert(m);
            }
            message_endpoints.push(ProtocolMessageEndpoint {
                module: name.clone(),
                direction: "send".to_string(),
                modes: send_m.into_iter().collect(),
                domain_tags: send_tags.into_iter().collect(),
            });
        }
        if !recv_m.is_empty()
            || !recv_tags.is_empty()
            || cm.needs.iter().any(|n| n == "Msg.Receive")
        {
            for &m in &recv_m {
                recv_modes.insert(m);
            }
            message_endpoints.push(ProtocolMessageEndpoint {
                module: name.clone(),
                direction: "receive".to_string(),
                modes: recv_m.into_iter().collect(),
                domain_tags: recv_tags.into_iter().collect(),
            });
        }

        let proven = cm
            .z3_outcomes
            .iter()
            .filter(|o| matches!(o, VerifyOutcome::Proven { .. }))
            .count();
        total_puzzle_bytes += cm.puzzle_bytes;
        total_z3_proven += proven;
        total_guards_erased += cm.crash_subsumed_guards.len();
        all_translation_receipts_valid &= cm.translation_receipt.verified;

        modules_verified.push(ProtocolModuleSummary {
            module: name.clone(),
            mod_hash: format!("0x{}", cm.mod_hash),
            puzzle_bytes: cm.puzzle_bytes,
            needs: cm.needs,
            z3_proven: proven,
            guards_erased: cm.crash_subsumed_guards.len(),
            translation_verified: cm.translation_receipt.verified,
        });
    }

    let mut unmatched_modes = Vec::new();
    for &m in &sent_modes {
        if m > 0x3f {
            unmatched_modes.push(format!("invalid CHIP-0025 mode 0x{m:02x} (> 0x3f)"));
        } else if !recv_modes.is_empty() && !recv_modes.contains(&m) {
            unmatched_modes.push(format!(
                "sent mode 0x{m:02x} has no matching ReceiveMessage consumer in directory"
            ));
        }
    }

    let protocol_sound = all_translation_receipts_valid
        && unmatched_modes
            .iter()
            .all(|u| !u.starts_with("invalid CHIP-0025"));

    Ok(ProtocolVerificationReport {
        modules_verified,
        total_puzzle_bytes,
        total_z3_proven,
        total_guards_erased,
        all_translation_receipts_valid,
        message_endpoints,
        unmatched_modes,
        protocol_sound,
    })
}

fn scan_stmts_for_messages(
    stmts: &[Stmt],
    consts: &BTreeMap<String, ClvmExpr>,
    send_modes: &mut BTreeSet<u8>,
    recv_modes: &mut BTreeSet<u8>,
    send_tags: &mut BTreeSet<String>,
    recv_tags: &mut BTreeSet<String>,
) {
    for s in stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::Emit {
                condition: value, ..
            }
            | Stmt::Assert { cond: value, .. }
            | Stmt::Return {
                value: Some(value), ..
            }
            | Stmt::Expr(value) => {
                scan_expr_for_messages(value, consts, send_modes, recv_modes, send_tags, recv_tags);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                // Also capture allowed dynamic mode guards like `if (mode == MSG_PUZZLE_TO_PUZZLE) | (mode == MSG_PUZZLE_TO_COIN)`
                let mut guarded_modes = BTreeSet::new();
                collect_mode_comparisons(cond, consts, &mut guarded_modes);
                scan_stmts_for_messages(
                    then_branch,
                    consts,
                    send_modes,
                    recv_modes,
                    send_tags,
                    recv_tags,
                );
                if !guarded_modes.is_empty() && stmts_mention_receive_msg(then_branch) {
                    recv_modes.extend(&guarded_modes);
                }
                if !guarded_modes.is_empty() && stmts_mention_send_msg(then_branch) {
                    send_modes.extend(&guarded_modes);
                }
                if let Some(eb) = else_branch {
                    scan_stmts_for_messages(
                        eb, consts, send_modes, recv_modes, send_tags, recv_tags,
                    );
                }
            }
            _ => {}
        }
    }
}

fn collect_mode_comparisons(
    expr: &Expr,
    consts: &BTreeMap<String, ClvmExpr>,
    out: &mut BTreeSet<u8>,
) {
    match expr {
        Expr::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => {
            if matches!(left.as_ref(), Expr::Ident(id) if id.contains("mode")) {
                if let Some(ClvmExpr::Atom(b)) = eval_const_expr(right, consts) {
                    let v = decode_clvm_int(&b);
                    if (0..=0x3f).contains(&v) {
                        out.insert(v as u8);
                    }
                }
            }
        }
        Expr::Binary { left, right, .. } => {
            collect_mode_comparisons(left, consts, out);
            collect_mode_comparisons(right, consts, out);
        }
        _ => {}
    }
}

fn stmts_mention_receive_msg(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Emit { condition: e, .. } | Stmt::Return { value: Some(e), .. } | Stmt::Expr(e) => {
            format!("{e:?}").contains("ReceiveMessage")
        }
        _ => false,
    })
}

fn stmts_mention_send_msg(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Emit { condition: e, .. } | Stmt::Return { value: Some(e), .. } | Stmt::Expr(e) => {
            format!("{e:?}").contains("SendMessage")
        }
        _ => false,
    })
}

fn scan_expr_for_messages(
    expr: &Expr,
    consts: &BTreeMap<String, ClvmExpr>,
    send_modes: &mut BTreeSet<u8>,
    recv_modes: &mut BTreeSet<u8>,
    send_tags: &mut BTreeSet<String>,
    recv_tags: &mut BTreeSet<String>,
) {
    match expr {
        Expr::StructInit { name, fields } if name == "SendMessage" || name == "ReceiveMessage" => {
            let is_send = name == "SendMessage";
            for (fname, fexpr) in fields {
                if fname == "mode" {
                    if let Some(ClvmExpr::Atom(b)) = eval_const_expr(fexpr, consts) {
                        let v = decode_clvm_int(&b);
                        if (0..=255).contains(&v) {
                            if is_send {
                                send_modes.insert(v as u8);
                            } else {
                                recv_modes.insert(v as u8);
                            }
                        }
                    }
                } else if fname == "message" {
                    collect_string_literals(fexpr, if is_send { send_tags } else { recv_tags });
                }
            }
        }
        Expr::Call { args, .. } | Expr::Tuple(args) => {
            for a in args {
                collect_string_literals_in_call(a, send_tags, recv_tags);
                scan_expr_for_messages(a, consts, send_modes, recv_modes, send_tags, recv_tags);
            }
        }
        Expr::ListLit(items) => {
            for i in items {
                match i {
                    ListItem::Elem(e) | ListItem::Spread(e) => {
                        scan_expr_for_messages(
                            e, consts, send_modes, recv_modes, send_tags, recv_tags,
                        );
                    }
                }
            }
        }
        Expr::Binary { left, right, .. } => {
            scan_expr_for_messages(left, consts, send_modes, recv_modes, send_tags, recv_tags);
            scan_expr_for_messages(right, consts, send_modes, recv_modes, send_tags, recv_tags);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_for_messages(cond, consts, send_modes, recv_modes, send_tags, recv_tags);
            scan_expr_for_messages(
                then_expr, consts, send_modes, recv_modes, send_tags, recv_tags,
            );
            scan_expr_for_messages(
                else_expr, consts, send_modes, recv_modes, send_tags, recv_tags,
            );
        }
        _ => {}
    }
}

fn collect_string_literals(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Str(s) if !s.is_empty() => {
            out.insert(s.clone());
        }
        Expr::Binary { left, right, .. } => {
            collect_string_literals(left, out);
            collect_string_literals(right, out);
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_string_literals(a, out);
            }
        }
        _ => {}
    }
}

fn collect_string_literals_in_call(
    expr: &Expr,
    send_tags: &mut BTreeSet<String>,
    recv_tags: &mut BTreeSet<String>,
) {
    if let Expr::Str(s) = expr {
        if s.starts_with("chia-dao-v1-") {
            recv_tags.insert(s.clone());
            let _ = send_tags;
        }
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

        let rue_curried = rue_expr.curry(std::slice::from_ref(&outputs));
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

    #[test]
    fn test_v060_shrincs_primitives_closures_and_filter_comprehension() {
        let src = r#"
            fn shrincs_uint(bytes: Bytes) -> Int {
                return ((0x00 + bytes) as Int) + 0;
            }
            #[puzzle]
            export fn check_v060(
                buf: Bytes,
                idx: Int,
                nums: List<Int>,
                cb: fn(...sol: Any) -> Any,
                cb_sol: Any,
            ) -> Any {
                let u = shrincs_uint(buf[0]);
                let shifted = (idx >>> 1) + (u >> 4);
                let kept = for x in nums if (x & 1) != 0 { x };
                return [shifted, buf[1..3], kept, cb(...cb_sol)];
            }
        "#;
        let parsed = Parser::parse_source(src).unwrap();
        let cm = compile_module("check_v060", &parsed, OptConfig::default()).unwrap();

        // `cb = (q . 99)` -> `(1 . 99)`, `buf = 0xffabcd` (`u = 255`, `u >> 4 = 15`), `idx = 6` (`6 >>> 1 = 3`)
        let cb_prog = ClvmExpr::quote(ClvmExpr::int(99));
        let sol = ClvmExpr::list([
            ClvmExpr::Atom(vec![0xff, 0xab, 0xcd]),
            ClvmExpr::int(6),
            ClvmExpr::list([
                ClvmExpr::int(2),
                ClvmExpr::int(5),
                ClvmExpr::int(8),
                ClvmExpr::int(7),
            ]),
            cb_prog,
            ClvmExpr::nil(),
        ]);
        let res = execute_puzzle(&cm.clvm_expr, &sol, None).unwrap();
        assert_eq!(
            res.output,
            ClvmExpr::list([
                ClvmExpr::int(18),
                ClvmExpr::Atom(vec![0xab, 0xcd]),
                ClvmExpr::list([ClvmExpr::int(5), ClvmExpr::int(7)]),
                ClvmExpr::int(99),
            ])
        );
    }
}
