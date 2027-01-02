//! Chialisp Preprocessor, Canonical Stdlib Recognizer & Macro Expander.
//!
//! Performs 4 structured transformations prior to HIR idiom lifting:
//! 1. Recognizes standard Chialisp includes (`*standard-cl-21*..26*`, `condition_codes.clib`,
//!    `sha256tree.clib`, `curry-and-treehash.clinc`, `curry.clib`, `utility_macros.clib`) and
//!    resolves user `.clib` / `.clinc` files from `include_dirs` (either inlining them or
//!    tracking external `import` library stems).
//! 2. Preserves high-level Chia stdlib helpers (`sha256tree`, `sha256tree1`, `sha256tree_atom`,
//!    `sha256tree_pair`, `curry_hashes`, `curry_hashes_inline`, `puzzle-hash-of-curried-function`,
//!    `b32`, `canon_int`) as canonical intrinsics instead of drowning the output in raw
//!    byte-level `sha256` plumbing!
//! 3. Expands `(assert c1 c2 ... body)`, `qq` / `unquote`, and user `(defmacro ...)` / `(defmac ...)`
//!    definitions deterministically (evaluating arbitrary CLVM macro bodies via `blue_clvm` when needed).
//! 4. Normalizes Chialisp 23/26 multi-arm `(if c1 t1 c2 t2 ... else_e)` into binary `(if c1 t1 ...)`.

use crate::chialisp_reader::{parse_single_chialisp_form, ClspAtom, ClspNode, ClspSpan};
use blue_clvm::{decode_clvm_int, encode_clvm_int, execute_puzzle, op, ClvmExpr};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone)]
pub struct ClspConstDef {
    pub name: String,
    pub value: ClspNode,
    pub from_include: Option<String>,
    pub span: ClspSpan,
}

#[derive(Debug, Clone)]
pub struct ClspFnDef {
    pub name: String,
    pub params: ClspNode,
    pub body: ClspNode,
    pub is_inline: bool,
    pub from_include: Option<String>,
    pub span: ClspSpan,
}

#[derive(Debug, Clone)]
pub struct ClspMacroDef {
    pub name: String,
    pub params: ClspNode,
    pub body: ClspNode,
}

#[derive(Debug, Clone)]
pub struct ExpandedClspModule {
    pub is_library: bool,
    pub params: Option<ClspNode>,
    pub consts: Vec<ClspConstDef>,
    pub fns: Vec<ClspFnDef>,
    pub external_imports: Vec<String>,
    pub body: Option<ClspNode>,
}

#[derive(Debug, Clone)]
pub struct ExpandOptions {
    pub include_dirs: Vec<PathBuf>,
    pub bundle_includes: bool,
}

impl Default for ExpandOptions {
    fn default() -> Self {
        Self {
            include_dirs: Vec::new(),
            bundle_includes: true,
        }
    }
}

/// Canonical Chia consensus condition constants (`condition_codes.clib`).
pub fn canonical_condition_code_constants() -> &'static [(&'static str, i128)] {
    &[
        ("REMARK", 1),
        ("AGG_SIG_PARENT", 43),
        ("AGG_SIG_PUZZLE", 44),
        ("AGG_SIG_AMOUNT", 45),
        ("AGG_SIG_PUZZLE_AMOUNT", 46),
        ("AGG_SIG_PARENT_AMOUNT", 47),
        ("AGG_SIG_PARENT_PUZZLE", 48),
        ("AGG_SIG_UNSAFE", 49),
        ("AGG_SIG_ME", 50),
        ("CREATE_COIN", 51),
        ("RESERVE_FEE", 52),
        ("CREATE_COIN_ANNOUNCEMENT", 60),
        ("ASSERT_COIN_ANNOUNCEMENT", 61),
        ("CREATE_PUZZLE_ANNOUNCEMENT", 62),
        ("ASSERT_PUZZLE_ANNOUNCEMENT", 63),
        ("ASSERT_CONCURRENT_SPEND", 64),
        ("ASSERT_CONCURRENT_PUZZLE", 65),
        ("SEND_MESSAGE", 66),
        ("RECEIVE_MESSAGE", 67),
        ("ASSERT_MY_COIN_ID", 70),
        ("ASSERT_MY_PARENT_ID", 71),
        ("ASSERT_MY_PUZZLEHASH", 72),
        ("ASSERT_MY_AMOUNT", 73),
        ("ASSERT_MY_BIRTH_SECONDS", 74),
        ("ASSERT_MY_BIRTH_HEIGHT", 75),
        ("ASSERT_EPHEMERAL", 76),
        ("ASSERT_SECONDS_RELATIVE", 80),
        ("ASSERT_SECONDS_ABSOLUTE", 81),
        ("ASSERT_HEIGHT_RELATIVE", 82),
        ("ASSERT_HEIGHT_ABSOLUTE", 83),
        ("ASSERT_BEFORE_SECONDS_RELATIVE", 84),
        ("ASSERT_BEFORE_SECONDS_ABSOLUTE", 85),
        ("ASSERT_BEFORE_HEIGHT_RELATIVE", 86),
        ("ASSERT_BEFORE_HEIGHT_ABSOLUTE", 87),
        ("SOFTFORK", 90),
        ("CAT_TAIL_MAGIC", -113),
        ("SINGLETON_MELT_AMOUNT", -113),
    ]
}

/// Names of standard Chialisp tree-hash / curry plumbing helpers that map directly to Blue
/// built-in intrinsics (`tree_hash`, `tree_hash_atom`, `tree_hash_pair`, `curry_tree_hash`)
/// and should therefore NOT be re-emitted as manual recursive `sha256` boilerplate!
pub fn is_stdlib_plumbing_def_name(name: &str) -> bool {
    matches!(
        name,
        "sha256tree"
            | "sha256tree1"
            | "sha256tree_atom"
            | "sha256tree_pair"
            | "curry_hashes"
            | "curry_hashes_inline"
            | "curry_env_hash"
            | "curried_env_hash"
            | "hash_expr_f"
            | "puzzle-hash-of-curried-function"
            | "tree-hash-of-apply"
            | "build-curry-list"
            | "update-hash-for-parameter-hash"
            | "environment-hash"
            | "function-hash"
            | "h_op_a"
            | "h_op_q"
            | "h_op_c"
            | "ONE"
            | "TWO"
            | "A_KW"
            | "Q_KW"
            | "C_KW"
    )
}

fn is_builtin_condition_code_const(name: &str, val: &ClspNode) -> bool {
    if let Some(iv) = val.as_int() {
        canonical_condition_code_constants()
            .iter()
            .any(|(k, v)| *k == name && *v == iv)
    } else {
        false
    }
}

fn is_virtual_standard_include(inc_name: &str) -> bool {
    let clean = inc_name.trim_matches('"');
    clean.starts_with("*standard-cl-")
        || matches!(
            clean,
            "condition_codes.clib"
                | "condition_codes.clvm"
                | "sha256tree.clib"
                | "sha256tree1.clvm"
                | "curry-and-treehash.clinc"
                | "curry.clib"
                | "curry.clinc"
                | "utility_macros.clib"
        )
}

pub fn expand_chialisp_root(
    root: &ClspNode,
    opts: &ExpandOptions,
) -> Result<ExpandedClspModule, String> {
    let items = root
        .into_proper_list()
        .ok_or_else(|| "top-level Chialisp form must be a proper list".to_string())?;
    if items.is_empty() {
        return Err("empty top-level Chialisp list".to_string());
    }

    let (is_library, params, raw_decls, raw_body) = if items[0].as_sym() == Some("mod") {
        if items.len() < 3 {
            return Err("Chialisp `(mod ARGS ... BODY)` requires arguments and a body".to_string());
        }
        let p = items[1].clone();
        let decls = items[2..items.len() - 1].to_vec();
        let body = items[items.len() - 1].clone();
        (false, Some(p), decls, Some(body))
    } else {
        // `.clib` / `.clinc` library file `( (defconstant ...) (defun ...) ... )`
        (true, None, items, None)
    };

    let mut consts = Vec::new();
    let mut fns = Vec::new();
    let mut macros = BTreeMap::new();
    let mut external_imports = Vec::new();
    let mut loaded_includes = BTreeSet::new();

    collect_declarations(
        &raw_decls,
        None,
        opts,
        &mut loaded_includes,
        &mut external_imports,
        &mut consts,
        &mut fns,
        &mut macros,
    )?;

    // Expand macros and normalize forms across all collected constants, helper functions, and body!
    let helper_snapshot = fns.clone();
    let const_snapshot = consts.clone();
    for c in &mut consts {
        c.value = expand_expr(&c.value, &macros, &helper_snapshot, &const_snapshot, 0)?;
    }
    for f in &mut fns {
        f.body = expand_expr(&f.body, &macros, &helper_snapshot, &const_snapshot, 0)?;
    }
    let body = match raw_body {
        Some(b) => Some(expand_expr(&b, &macros, &helper_snapshot, &const_snapshot, 0)?),
        None => None,
    };

    // Prune unused included helper definitions (while preserving all definitions declared directly in the root file
    // and keeping all exported helpers when migrating a standalone `.clib` library!).
    if !is_library {
        prune_unused_included_defs(&mut consts, &mut fns, body.as_ref());
    }

    Ok(ExpandedClspModule {
        is_library,
        params,
        consts,
        fns,
        external_imports,
        body,
    })
}

#[allow(clippy::too_many_arguments)]
fn collect_declarations(
    decls: &[ClspNode],
    from_include: Option<&str>,
    opts: &ExpandOptions,
    loaded_includes: &mut BTreeSet<String>,
    external_imports: &mut Vec<String>,
    consts: &mut Vec<ClspConstDef>,
    fns: &mut Vec<ClspFnDef>,
    macros: &mut BTreeMap<String, ClspMacroDef>,
) -> Result<(), String> {
    for d in decls {
        let sp = d.span();
        let Some(parts) = d.into_proper_list() else {
            return Err(format!(
                "malformed top-level declaration at {}:{}",
                sp.line, sp.col
            ));
        };
        if parts.is_empty() {
            continue;
        }
        let Some(head) = parts[0].as_sym() else {
            return Err(format!(
                "expected declaration keyword at {}:{}",
                sp.line, sp.col
            ));
        };

        match head {
            "include" => {
                if parts.len() != 2 {
                    return Err(format!(
                        "`(include ...)` expects 1 path at {}:{}",
                        sp.line, sp.col
                    ));
                }
                let raw_inc = match &parts[1] {
                    ClspNode::Atom(ClspAtom::Sym(s), _) | ClspNode::Atom(ClspAtom::Str(s), _) => {
                        s.trim_matches('"').to_string()
                    }
                    _ => {
                        return Err(format!(
                            "invalid `(include ...)` target at {}:{}",
                            sp.line, sp.col
                        ));
                    }
                };
                if raw_inc.starts_with("*standard-cl-") {
                    continue;
                }
                if !loaded_includes.insert(raw_inc.clone()) {
                    continue;
                }
                if let Some(inc_path) = resolve_include_file(&raw_inc, &opts.include_dirs) {
                    let inc_src = fs::read_to_string(&inc_path).map_err(|e| {
                        format!("failed to read include '{}': {e}", inc_path.display())
                    })?;
                    let inc_node = parse_single_chialisp_form(&inc_src).map_err(|e| {
                        format!("parse error in include '{}': {e}", inc_path.display())
                    })?;
                    let inc_items = inc_node.into_proper_list().ok_or_else(|| {
                        format!(
                            "include file '{}' must contain a proper list of declarations",
                            inc_path.display()
                        )
                    })?;
                    let stem = inc_path
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or(&raw_inc)
                        .to_string();
                    if !opts.bundle_includes && !external_imports.contains(&stem) {
                        external_imports.push(stem.clone());
                    }
                    collect_declarations(
                        &inc_items,
                        Some(&stem),
                        opts,
                        loaded_includes,
                        external_imports,
                        consts,
                        fns,
                        macros,
                    )?;
                } else if !opts.bundle_includes && !is_virtual_standard_include(&raw_inc) {
                    let stem = Path::new(&raw_inc)
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or(&raw_inc)
                        .to_string();
                    if !external_imports.contains(&stem) {
                        external_imports.push(stem);
                    }
                }
            }

            "defconstant" | "defconst" => {
                if parts.len() != 3 {
                    return Err(format!(
                        "`({head} NAME VALUE)` expects 2 arguments at {}:{}",
                        sp.line, sp.col
                    ));
                }
                let name = parts[1]
                    .as_sym()
                    .ok_or_else(|| format!("expected constant name at {}:{}", sp.line, sp.col))?
                    .to_string();
                if is_stdlib_plumbing_def_name(&name)
                    || is_builtin_condition_code_const(&name, &parts[2])
                {
                    continue;
                }
                if !consts.iter().any(|c| c.name == name) {
                    consts.push(ClspConstDef {
                        name,
                        value: parts[2].clone(),
                        from_include: from_include.map(str::to_string),
                        span: sp,
                    });
                }
            }

            "defun" | "defun-inline" => {
                if parts.len() != 4 {
                    return Err(format!(
                        "`({head} NAME PARAMS BODY)` expects 3 arguments at {}:{}",
                        sp.line, sp.col
                    ));
                }
                let name = parts[1]
                    .as_sym()
                    .ok_or_else(|| format!("expected function name at {}:{}", sp.line, sp.col))?
                    .to_string();
                if is_stdlib_plumbing_def_name(&name) {
                    continue;
                }
                if !fns.iter().any(|f| f.name == name) {
                    fns.push(ClspFnDef {
                        name,
                        params: parts[2].clone(),
                        body: parts[3].clone(),
                        is_inline: head == "defun-inline",
                        from_include: from_include.map(str::to_string),
                        span: sp,
                    });
                }
            }

            "defmacro" | "defmac" => {
                if parts.len() != 4 {
                    return Err(format!(
                        "`({head} NAME PARAMS BODY)` expects 3 arguments at {}:{}",
                        sp.line, sp.col
                    ));
                }
                let name = parts[1]
                    .as_sym()
                    .ok_or_else(|| format!("expected macro name at {}:{}", sp.line, sp.col))?
                    .to_string();
                macros.insert(
                    name.clone(),
                    ClspMacroDef {
                        name,
                        params: parts[2].clone(),
                        body: parts[3].clone(),
                    },
                );
            }

            _ => {
                // Ignore unknown compile-time metadata directives (e.g., `(embed-file ...)` if unused)
            }
        }
    }
    Ok(())
}

fn resolve_include_file(raw_inc: &str, include_dirs: &[PathBuf]) -> Option<PathBuf> {
    let rel = Path::new(raw_inc);
    for dir in include_dirs {
        let direct = dir.join(rel);
        if direct.is_file() {
            return Some(direct);
        }
        if let Some(fname) = rel.file_name() {
            let flat = dir.join(fname);
            if flat.is_file() {
                return Some(flat);
            }
            let sub_inc = dir.join("include").join(fname);
            if sub_inc.is_file() {
                return Some(sub_inc);
            }
        }
    }
    None
}

fn expand_expr(
    node: &ClspNode,
    macros: &BTreeMap<String, ClspMacroDef>,
    fns: &[ClspFnDef],
    consts: &[ClspConstDef],
    depth: usize,
) -> Result<ClspNode, String> {
    if depth > 64 {
        return Err("Chialisp macro expansion depth exceeded limit (64)".to_string());
    }
    let sp = node.span();
    let ClspNode::Pair(head, rest, _) = node else {
        return Ok(node.clone());
    };

    // Preserve quoted literals `(q . X)` untouched!
    if head.as_sym() == Some("q") {
        return Ok(node.clone());
    }

    let (raw_args, improper_tail) = rest.unpack_list();

    if let Some(h_sym) = head.as_sym() {
        // 1. Canonical pre-macro stdlib idioms (`b32`, `canon_int`, `assert`, `qq`, multi-arm `if`)
        match h_sym {
            "b32" if improper_tail.is_none() && raw_args.len() == 1 => {
                let inner = expand_expr(raw_args[0], macros, fns, consts, depth + 1)?;
                return Ok(ClspNode::list(
                    vec![ClspNode::sym("__blue_is_b32", sp), inner],
                    sp,
                ));
            }
            "canon_int" if improper_tail.is_none() && raw_args.len() == 1 => {
                let inner = expand_expr(raw_args[0], macros, fns, consts, depth + 1)?;
                return Ok(ClspNode::list(
                    vec![ClspNode::sym("__blue_is_int", sp), inner],
                    sp,
                ));
            }
            "assert" if improper_tail.is_none() && raw_args.len() >= 2 => {
                // `(assert c1 c2 ... body)` -> `(if c1 (if c2 ... body (x)) (x))`
                let mut acc =
                    expand_expr(raw_args[raw_args.len() - 1], macros, fns, consts, depth + 1)?;
                for cond in raw_args[..raw_args.len() - 1].iter().rev() {
                    let ec = expand_expr(cond, macros, fns, consts, depth + 1)?;
                    let trap = ClspNode::list(vec![ClspNode::sym("x", sp)], sp);
                    acc = ClspNode::list(vec![ClspNode::sym("if", sp), ec, acc, trap], sp);
                }
                return Ok(acc);
            }
            "qq" if improper_tail.is_none() && raw_args.len() == 1 => {
                let expanded_qq = expand_quasiquote(raw_args[0], sp)?;
                return expand_expr(&expanded_qq, macros, fns, consts, depth + 1);
            }
            "if" if improper_tail.is_none() && raw_args.len() >= 5 && raw_args.len() % 2 == 1 => {
                // Chialisp 23/26 multi-arm `(if c1 t1 c2 t2 ... else_e)`
                let mut acc =
                    expand_expr(raw_args[raw_args.len() - 1], macros, fns, consts, depth + 1)?;
                let mut idx = raw_args.len() - 1;
                while idx >= 2 {
                    let t = expand_expr(raw_args[idx - 1], macros, fns, consts, depth + 1)?;
                    let c = expand_expr(raw_args[idx - 2], macros, fns, consts, depth + 1)?;
                    acc = ClspNode::list(vec![ClspNode::sym("if", sp), c, t, acc], sp);
                    idx -= 2;
                }
                return Ok(acc);
            }
            "pack" if improper_tail.is_none() && raw_args.len() == 1 => {
                // `(pack #(a b c))` / `(pack (a . b))` constructs a cons tree directly!
                let expanded_pack = expand_pack_tree(raw_args[0]);
                return expand_expr(&expanded_pack, macros, fns, consts, depth + 1);
            }
            _ => {}
        }

        // 2. User-defined `(defmacro ...)` / `(defmac ...)` expansion
        if let Some(mac) = macros.get(h_sym) {
            let expanded_mac = eval_user_macro(mac, rest, macros, fns, consts, sp)?;
            return expand_expr(&expanded_mac, macros, fns, consts, depth + 1);
        }
    }

    // 3. Recursively expand sub-forms
    let exp_head = expand_expr(head, macros, fns, consts, depth + 1)?;
    let mut exp_args = Vec::with_capacity(raw_args.len());
    for a in raw_args {
        exp_args.push(expand_expr(a, macros, fns, consts, depth + 1)?);
    }
    let exp_tail = match improper_tail {
        Some(t) => expand_expr(t, macros, fns, consts, depth + 1)?,
        None => ClspNode::nil(sp),
    };
    Ok(ClspNode::pair(
        exp_head,
        ClspNode::improper_list(exp_args, exp_tail, sp),
        sp,
    ))
}

fn expand_pack_tree(tree: &ClspNode) -> ClspNode {
    match tree {
        ClspNode::Pair(l, r, psp) => {
            if l.as_sym() == Some("q") {
                return tree.clone();
            }
            ClspNode::list(
                vec![
                    ClspNode::sym("c", *psp),
                    expand_pack_tree(l),
                    expand_pack_tree(r),
                ],
                *psp,
            )
        }
        other => other.clone(),
    }
}

fn expand_quasiquote(template: &ClspNode, sp: ClspSpan) -> Result<ClspNode, String> {
    match template {
        ClspNode::Atom(_, _) => Ok(ClspNode::pair(
            ClspNode::sym("q", sp),
            template.clone(),
            sp,
        )),
        ClspNode::Pair(h, r, psp) => {
            if h.as_sym() == Some("unquote") {
                let (args, tail) = r.unpack_list();
                if tail.is_none() && args.len() == 1 {
                    return Ok(args[0].clone());
                }
            }
            if let ClspNode::Pair(hh, hr, _) = h.as_ref() {
                if hh.as_sym() == Some("unquote-splicing") {
                    let (args, tail) = hr.unpack_list();
                    if tail.is_none() && args.len() == 1 && r.is_nil() {
                        return Ok(args[0].clone());
                    }
                }
            }
            let left_q = expand_quasiquote(h, *psp)?;
            let right_q = expand_quasiquote(r, *psp)?;
            Ok(ClspNode::list(
                vec![ClspNode::sym("c", *psp), left_q, right_q],
                *psp,
            ))
        }
    }
}

fn eval_user_macro(
    mac: &ClspMacroDef,
    arg_sexp: &ClspNode,
    macros: &BTreeMap<String, ClspMacroDef>,
    fns: &[ClspFnDef],
    consts: &[ClspConstDef],
    sp: ClspSpan,
) -> Result<ClspNode, String> {
    // Compile the macro body as a mini CLVM evaluator over `ClvmExpr`-encoded syntax trees!
    let mut bindings = BTreeMap::new();
    bind_macro_pattern(&mac.params, &clsp_node_to_clvm(arg_sexp), &mut bindings)?;
    let out_clvm = eval_compile_time_clsp(&mac.body, &bindings, macros, fns, consts, 0)?;
    Ok(clvm_to_clsp_node(&out_clvm, sp))
}

fn bind_macro_pattern(
    pat: &ClspNode,
    val: &ClvmExpr,
    out: &mut BTreeMap<String, ClvmExpr>,
) -> Result<(), String> {
    match pat {
        ClspNode::Atom(ClspAtom::Nil, _) => Ok(()),
        ClspNode::Atom(ClspAtom::Sym(name), _) => {
            if name != "_" {
                out.insert(name.clone(), val.clone());
            }
            Ok(())
        }
        ClspNode::Pair(h, r, _) => {
            if h.as_sym() == Some("@") {
                let (items, _) = r.unpack_list();
                if items.len() == 2 {
                    bind_macro_pattern(items[0], val, out)?;
                    bind_macro_pattern(items[1], val, out)?;
                    return Ok(());
                }
            }
            let ClvmExpr::Pair(vl, vr) = val else {
                return Err("macro argument pattern mismatch: expected pair".to_string());
            };
            bind_macro_pattern(h, vl, out)?;
            bind_macro_pattern(r, vr, out)
        }
        _ => Err("unsupported literal in macro parameter pattern".to_string()),
    }
}

fn eval_compile_time_clsp(
    expr: &ClspNode,
    env: &BTreeMap<String, ClvmExpr>,
    macros: &BTreeMap<String, ClspMacroDef>,
    fns: &[ClspFnDef],
    consts: &[ClspConstDef],
    depth: usize,
) -> Result<ClvmExpr, String> {
    if depth > 128 {
        return Err("compile-time Chialisp macro evaluation depth exceeded (128)".to_string());
    }
    match expr {
        ClspNode::Atom(ClspAtom::Nil, _) => Ok(ClvmExpr::nil()),
        ClspNode::Atom(ClspAtom::Int(v), _) => Ok(ClvmExpr::int(*v)),
        ClspNode::Atom(ClspAtom::BigInt { bytes, .. }, _)
        | ClspNode::Atom(ClspAtom::Hex(bytes), _) => Ok(ClvmExpr::Atom(bytes.clone())),
        ClspNode::Atom(ClspAtom::Str(s), _) => Ok(ClvmExpr::Atom(s.as_bytes().to_vec())),
        ClspNode::Atom(ClspAtom::Sym(name), _) => {
            if let Some(v) = env.get(name) {
                return Ok(v.clone());
            }
            if name == "nil" {
                return Ok(ClvmExpr::nil());
            }
            if let Some(c) = consts.iter().find(|c| c.name == *name) {
                return eval_compile_time_clsp(&c.value, &BTreeMap::new(), macros, fns, consts, depth + 1);
            }
            Err(format!("unbound symbol '{name}' during Chialisp macro expansion"))
        }
        ClspNode::Pair(h, r, sp) => {
            if h.as_sym() == Some("q") {
                return Ok(clsp_node_to_clvm(r));
            }
            if h.as_sym() == Some("qq") {
                let (args, _) = r.unpack_list();
                if args.len() == 1 {
                    let qq_exp = expand_quasiquote(args[0], *sp)?;
                    return eval_compile_time_clsp(&qq_exp, env, macros, fns, consts, depth + 1);
                }
            }
            let (args, tail) = r.unpack_list();
            if tail.is_some() {
                return Err("improper operator application in macro body".to_string());
            }
            let Some(op_name) = h.as_sym() else {
                return Err("non-symbol operator in macro body".to_string());
            };
            match op_name {
                "if" if args.len() >= 3 && args.len() % 2 == 1 => {
                    let mut idx = 0;
                    while idx + 1 < args.len() {
                        let c = eval_compile_time_clsp(args[idx], env, macros, fns, consts, depth + 1)?;
                        if !c.is_nil() {
                            return eval_compile_time_clsp(
                                args[idx + 1],
                                env,
                                macros,
                                fns,
                                consts,
                                depth + 1,
                            );
                        }
                        idx += 2;
                    }
                    eval_compile_time_clsp(
                        args[args.len() - 1],
                        env,
                        macros,
                        fns,
                        consts,
                        depth + 1,
                    )
                }
                "assign" if args.len() >= 3 && args.len() % 2 == 1 => {
                    let mut sub_env = env.clone();
                    let mut idx = 0;
                    while idx + 1 < args.len() {
                        let v = eval_compile_time_clsp(
                            args[idx + 1],
                            &sub_env,
                            macros,
                            fns,
                            consts,
                            depth + 1,
                        )?;
                        bind_macro_pattern(args[idx], &v, &mut sub_env)?;
                        idx += 2;
                    }
                    eval_compile_time_clsp(
                        args[args.len() - 1],
                        &sub_env,
                        macros,
                        fns,
                        consts,
                        depth + 1,
                    )
                }
                "list" => {
                    let mut items = Vec::with_capacity(args.len());
                    for a in args {
                        items.push(eval_compile_time_clsp(a, env, macros, fns, consts, depth + 1)?);
                    }
                    Ok(ClvmExpr::list(items))
                }
                "c" if args.len() == 2 => {
                    let l = eval_compile_time_clsp(args[0], env, macros, fns, consts, depth + 1)?;
                    let rr = eval_compile_time_clsp(args[1], env, macros, fns, consts, depth + 1)?;
                    Ok(ClvmExpr::pair(l, rr))
                }
                "f" if args.len() == 1 => {
                    match eval_compile_time_clsp(args[0], env, macros, fns, consts, depth + 1)? {
                        ClvmExpr::Pair(l, _) => Ok(*l),
                        _ => Err("`f` on atom in macro expansion".to_string()),
                    }
                }
                "r" if args.len() == 1 => {
                    match eval_compile_time_clsp(args[0], env, macros, fns, consts, depth + 1)? {
                        ClvmExpr::Pair(_, rr) => Ok(*rr),
                        _ => Err("`r` on atom in macro expansion".to_string()),
                    }
                }
                "l" if args.len() == 1 => {
                    let v = eval_compile_time_clsp(args[0], env, macros, fns, consts, depth + 1)?;
                    Ok(if matches!(v, ClvmExpr::Pair(_, _)) {
                        ClvmExpr::int(1)
                    } else {
                        ClvmExpr::nil()
                    })
                }
                "not" if args.len() == 1 => {
                    let v = eval_compile_time_clsp(args[0], env, macros, fns, consts, depth + 1)?;
                    Ok(if v.is_nil() {
                        ClvmExpr::int(1)
                    } else {
                        ClvmExpr::nil()
                    })
                }
                "=" if args.len() == 2 => {
                    let a = eval_compile_time_clsp(args[0], env, macros, fns, consts, depth + 1)?;
                    let b = eval_compile_time_clsp(args[1], env, macros, fns, consts, depth + 1)?;
                    Ok(if a == b {
                        ClvmExpr::int(1)
                    } else {
                        ClvmExpr::nil()
                    })
                }
                "+" | "-" | "*" | "/" | ">" | "logand" | "logior" | "logxor" | "strlen" => {
                    let opcode = match op_name {
                        "+" => op::ADD,
                        "-" => op::SUB,
                        "*" => op::MUL,
                        "/" => op::DIV,
                        ">" => op::GT,
                        "logand" => op::LOGAND,
                        "logior" => op::LOGIOR,
                        "logxor" => op::LOGXOR,
                        _ => op::STRLEN,
                    };
                    let mut quoted_args = Vec::with_capacity(args.len());
                    for a in args {
                        let v = eval_compile_time_clsp(a, env, macros, fns, consts, depth + 1)?;
                        quoted_args.push(ClvmExpr::quote(v));
                    }
                    let prog = ClvmExpr::call_op(opcode, quoted_args);
                    execute_puzzle(&prog, &ClvmExpr::nil(), None).map(|m| m.output)
                }
                "x" => Err(format!("Chialisp macro raised `(x)` at {}:{}", sp.line, sp.col)),
                other => {
                    if let Some(f) = fns.iter().find(|f| f.name == other) {
                        let mut evaled = Vec::with_capacity(args.len());
                        for a in args {
                            evaled.push(eval_compile_time_clsp(
                                a,
                                env,
                                macros,
                                fns,
                                consts,
                                depth + 1,
                            )?);
                        }
                        let mut fn_env = BTreeMap::new();
                        bind_macro_pattern(&f.params, &ClvmExpr::list(evaled), &mut fn_env)?;
                        return eval_compile_time_clsp(
                            &f.body,
                            &fn_env,
                            macros,
                            fns,
                            consts,
                            depth + 1,
                        );
                    }
                    if let Some(m) = macros.get(other) {
                        let sub = eval_user_macro(m, r, macros, fns, consts, *sp)?;
                        return eval_compile_time_clsp(&sub, env, macros, fns, consts, depth + 1);
                    }
                    Err(format!("unsupported macro-time call '{other}'"))
                }
            }
        }
    }
}

fn clsp_node_to_clvm(node: &ClspNode) -> ClvmExpr {
    match node {
        ClspNode::Atom(ClspAtom::Nil, _) => ClvmExpr::nil(),
        ClspNode::Atom(ClspAtom::Int(v), _) => ClvmExpr::Atom(encode_clvm_int(*v)),
        ClspNode::Atom(ClspAtom::BigInt { bytes, .. }, _)
        | ClspNode::Atom(ClspAtom::Hex(bytes), _) => ClvmExpr::Atom(bytes.clone()),
        ClspNode::Atom(ClspAtom::Str(s), _) => ClvmExpr::Atom(s.as_bytes().to_vec()),
        ClspNode::Atom(ClspAtom::Sym(s), _) => {
            let mut tagged = b"\x00sym:".to_vec();
            tagged.extend_from_slice(s.as_bytes());
            ClvmExpr::Atom(tagged)
        }
        ClspNode::Pair(l, r, _) => ClvmExpr::pair(clsp_node_to_clvm(l), clsp_node_to_clvm(r)),
    }
}

fn clvm_to_clsp_node(expr: &ClvmExpr, sp: ClspSpan) -> ClspNode {
    match expr {
        ClvmExpr::Atom(b) if b.is_empty() => ClspNode::nil(sp),
        ClvmExpr::Atom(b) if b.starts_with(b"\x00sym:") => {
            let s = String::from_utf8_lossy(&b[5..]).to_string();
            ClspNode::sym(s, sp)
        }
        ClvmExpr::Atom(b) => {
            if b.len() <= 16 {
                let v = decode_clvm_int(b);
                if encode_clvm_int(v) == b.as_slice() {
                    return ClspNode::int(v, sp);
                }
            }
            ClspNode::Atom(ClspAtom::Hex(b.clone()), sp)
        }
        ClvmExpr::Pair(l, r) => {
            ClspNode::pair(clvm_to_clsp_node(l, sp), clvm_to_clsp_node(r, sp), sp)
        }
    }
}

fn collect_referenced_syms(node: &ClspNode, out: &mut BTreeSet<String>) {
    match node {
        ClspNode::Atom(ClspAtom::Sym(s), _) => {
            out.insert(s.clone());
        }
        ClspNode::Pair(h, r, _) => {
            if h.as_sym() == Some("q") {
                return;
            }
            collect_referenced_syms(h, out);
            collect_referenced_syms(r, out);
        }
        _ => {}
    }
}

fn prune_unused_included_defs(
    consts: &mut Vec<ClspConstDef>,
    fns: &mut Vec<ClspFnDef>,
    body: Option<&ClspNode>,
) {
    let mut reachable = BTreeSet::new();
    let mut queue = Vec::new();
    if let Some(b) = body {
        collect_referenced_syms(b, &mut reachable);
    }
    for c in consts.iter() {
        if c.from_include.is_none() {
            reachable.insert(c.name.clone());
            collect_referenced_syms(&c.value, &mut reachable);
        }
    }
    for f in fns.iter() {
        if f.from_include.is_none() {
            reachable.insert(f.name.clone());
            collect_referenced_syms(&f.body, &mut reachable);
        }
    }
    queue.extend(reachable.iter().cloned());

    while let Some(sym) = queue.pop() {
        if let Some(c) = consts.iter().find(|c| c.name == sym) {
            let mut sub = BTreeSet::new();
            collect_referenced_syms(&c.value, &mut sub);
            for s in sub {
                if reachable.insert(s.clone()) {
                    queue.push(s);
                }
            }
        }
        if let Some(f) = fns.iter().find(|f| f.name == sym) {
            let mut sub = BTreeSet::new();
            collect_referenced_syms(&f.body, &mut sub);
            for s in sub {
                if reachable.insert(s.clone()) {
                    queue.push(s);
                }
            }
        }
    }

    consts.retain(|c| c.from_include.is_none() || reachable.contains(&c.name));
    fns.retain(|f| f.from_include.is_none() || reachable.contains(&f.name));
}
