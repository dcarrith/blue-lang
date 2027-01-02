//! Automated Chialisp (`.clsp` / `.clib` / `.clinc`) & Rue (`.rue`) -> `.blue` Source Migrator (`blue migrate`, Decision D2 & v0.16.0).
//!
//! Upgrades both native Chialisp (classic Chialisp through `*standard-cl-26*`) and Rue (`0.13.x`)
//! smart contracts into capability-typed, canonically formatted, Z3-verified Blue modules:
//! 1. 4-Stage Chialisp Compiler Pipeline (`chialisp_reader` -> `chialisp_expand` -> `chialisp_lift` -> `chialisp_typeinfer`).
//! 2. Infers complete transitive Blood capability signatures (`needs { ... }` & `fails { ... }`).
//! 3. Eliminates Rue `unchecked_cast::<T>(x)` escape hatches, converting them into safe Z3
//!    crash-subsumption narrowing (`assert x is T;`).
//! 4. Extracts curried parameter annotations (`UPPER_SNAKE_CASE`, `; Curried:`, `// Curried:`, or `--curried`) into `#[curried]`.
//! 5. Automatically infers `decreases` termination measures and promotes proven modules to `#![total]`.

pub mod chialisp_expand;
pub mod chialisp_lift;
pub mod chialisp_reader;
pub mod chialisp_typeinfer;

use crate::chialisp_expand::{expand_chialisp_root, ExpandOptions};
use crate::chialisp_lift::{lift_expanded_chialisp, LiftOptions};
use crate::chialisp_reader::{
    extract_chialisp_curried_doc_hints, looks_like_chialisp_source, parse_single_chialisp_form,
};
use crate::chialisp_typeinfer::infer_types_and_totality;
use blue_fmt::format_source;
use blue_syntax::*;
use blue_types::condition_capability;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SourceDialect {
    #[default]
    Auto,
    Rue,
    Chialisp,
}

impl SourceDialect {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "" | "auto" => Ok(Self::Auto),
            "rue" | ".rue" => Ok(Self::Rue),
            "chialisp" | "clsp" | "clib" | "clinc" | ".clsp" | ".clib" | ".clinc" => {
                Ok(Self::Chialisp)
            }
            other => Err(format!(
                "unknown migration source dialect '{other}' (expected 'auto', 'chialisp', or 'rue')"
            )),
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Rue => "rue",
            Self::Chialisp => "chialisp",
        }
    }
}

#[derive(Debug, Clone)]
pub struct MigrateOptions {
    pub dialect: SourceDialect,
    pub module_name: String,
    pub include_dirs: Vec<PathBuf>,
    pub bundle_includes: bool,
    pub explicit_curried: Option<Vec<String>>,
    pub run_totality_probe: bool,
}

impl Default for MigrateOptions {
    fn default() -> Self {
        Self {
            dialect: SourceDialect::Auto,
            module_name: "migrated_puzzle".to_string(),
            include_dirs: Vec::new(),
            bundle_includes: true,
            explicit_curried: None,
            run_totality_probe: true,
        }
    }
}

#[derive(Debug, Clone)]
pub struct MigrationReport {
    pub detected_dialect: SourceDialect,
    pub blue_source: String,
    pub inferred_curried: Vec<String>,
    pub inferred_needs: Vec<String>,
    pub inferred_fails: Vec<String>,
    pub unchecked_casts_eliminated: usize,
    pub promoted_total: bool,
}

/// Detect whether `source` (with optional `file_path`) is Chialisp or Rue and migrate to idiomatic `.blue`.
pub fn migrate_to_blue(source: &str, opts: &MigrateOptions) -> Result<MigrationReport, String> {
    let resolved_dialect = match opts.dialect {
        SourceDialect::Auto => {
            if looks_like_chialisp_source(source) {
                SourceDialect::Chialisp
            } else {
                SourceDialect::Rue
            }
        }
        explicit => explicit,
    };
    match resolved_dialect {
        SourceDialect::Chialisp => migrate_chialisp_to_blue_with_options(source, opts),
        SourceDialect::Rue | SourceDialect::Auto => migrate_rue_to_blue(source),
    }
}

/// Migrate a `.clsp`, `.clib`, `.clinc`, or `.rue` file on disk, automatically wiring sibling
/// `./` and `./include/` directories into the include search path.
pub fn migrate_file_to_blue(
    path: &Path,
    mut opts: MigrateOptions,
) -> Result<MigrationReport, String> {
    let src =
        fs::read_to_string(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    if opts.module_name.is_empty() || opts.module_name == "migrated_puzzle" {
        if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
            opts.module_name = stem.to_string();
        }
    }
    if opts.dialect == SourceDialect::Auto {
        if let Some(ext) = path.extension().and_then(|s| s.to_str()) {
            match ext.to_ascii_lowercase().as_str() {
                "clsp" | "clib" | "clinc" => opts.dialect = SourceDialect::Chialisp,
                "rue" => opts.dialect = SourceDialect::Rue,
                _ => {}
            }
        }
    }
    if let Some(parent) = path.parent() {
        let p_buf = parent.to_path_buf();
        if !opts.include_dirs.contains(&p_buf) {
            opts.include_dirs.insert(0, p_buf.clone());
        }
        let inc_sub = p_buf.join("include");
        if inc_sub.is_dir() && !opts.include_dirs.contains(&inc_sub) {
            opts.include_dirs.push(inc_sub);
        }
    }
    migrate_to_blue(&src, &opts)
}

/// Migrate native Chialisp (`.clsp` / `.clib` / `.clinc`) source string to idiomatic `.blue` using default options.
pub fn migrate_chialisp_to_blue(clsp_src: &str) -> Result<MigrationReport, String> {
    migrate_chialisp_to_blue_with_options(clsp_src, &MigrateOptions::default())
}

pub fn migrate_chialisp_to_blue_with_options(
    clsp_src: &str,
    opts: &MigrateOptions,
) -> Result<MigrationReport, String> {
    let doc_curried_hints = extract_chialisp_curried_doc_hints(clsp_src);
    let root = parse_single_chialisp_form(clsp_src)?;
    let expanded = expand_chialisp_root(
        &root,
        &ExpandOptions {
            include_dirs: opts.include_dirs.clone(),
            bundle_includes: opts.bundle_includes,
        },
    )?;
    let mut module = lift_expanded_chialisp(
        &expanded,
        &LiftOptions {
            module_name: opts.module_name.clone(),
            doc_curried_hints,
            explicit_curried: opts.explicit_curried.clone(),
        },
    )?;

    infer_types_and_totality(&mut module, opts.run_totality_probe)?;

    let mut top_curried = Vec::new();
    let mut top_needs = Vec::new();
    let mut top_fails = Vec::new();
    for item in &module.items {
        if let Item::Fn(f) = item {
            if f.is_puzzle {
                top_curried = f
                    .params
                    .iter()
                    .filter(|p| p.is_curried)
                    .map(|p| p.name.clone())
                    .collect();
                top_needs = f.needs.clone();
                top_fails = f.fails.clone();
            }
        }
    }

    let raw_blue = render_blue_module_with_banner(&module, "--from chialisp");
    let blue_source =
        format_source(&raw_blue).map_err(|e| format!("{e}\n--- raw output ---\n{raw_blue}"))?;

    Ok(MigrationReport {
        detected_dialect: SourceDialect::Chialisp,
        blue_source,
        inferred_curried: top_curried,
        inferred_needs: top_needs,
        inferred_fails: top_fails,
        unchecked_casts_eliminated: 0,
        promoted_total: module.is_total,
    })
}

pub fn migrate_rue_to_blue(rue_src: &str) -> Result<MigrationReport, String> {
    let curried_hint_names = parse_curried_doc_hints(rue_src);
    let mut module = Parser::parse_source(rue_src)?;

    let mut unchecked_casts_eliminated = 0usize;
    let mut direct_needs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut direct_fails: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut call_edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for item in &mut module.items {
        if let Item::Fn(f) = item {
            if f.name == "main" {
                f.is_puzzle = true;
                f.exported = true;
            }
            if f.is_puzzle {
                for p in &mut f.params {
                    if curried_hint_names.contains(&p.name.to_ascii_lowercase()) {
                        p.is_curried = true;
                    }
                }
            }

            let mut needs = BTreeSet::new();
            let mut fails = BTreeSet::new();
            let mut callees = BTreeSet::new();

            f.body = upgrade_stmts(
                &f.body,
                &mut needs,
                &mut fails,
                &mut callees,
                &mut unchecked_casts_eliminated,
            );

            direct_needs.insert(f.name.clone(), needs);
            direct_fails.insert(f.name.clone(), fails);
            call_edges.insert(f.name.clone(), callees);
            if f.decreases.is_none() {
                if let Some(dec_expr) = infer_structural_list_decreases(f) {
                    f.decreases = Some(dec_expr);
                }
            }
        } else if let Item::Test(t) = item {
            let mut t_needs = BTreeSet::new();
            let mut t_fails = BTreeSet::new();
            let mut t_callees = BTreeSet::new();
            t.body = upgrade_stmts(
                &t.body,
                &mut t_needs,
                &mut t_fails,
                &mut t_callees,
                &mut unchecked_casts_eliminated,
            );
        }
    }

    // Fixed-point transitive propagation of `needs` and `fails` across call graph
    let mut changed = true;
    while changed {
        changed = false;
        let fn_names: Vec<String> = call_edges.keys().cloned().collect();
        for fname in fn_names {
            let callees = call_edges[&fname].clone();
            for callee in callees {
                if let Some(c_needs) = direct_needs.get(&callee).cloned() {
                    let entry = direct_needs.entry(fname.clone()).or_default();
                    for cap in c_needs {
                        if entry.insert(cap) {
                            changed = true;
                        }
                    }
                }
                if let Some(c_fails) = direct_fails.get(&callee).cloned() {
                    let entry = direct_fails.entry(fname.clone()).or_default();
                    for tag in c_fails {
                        if entry.insert(tag) {
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    let mut top_curried = Vec::new();
    let mut top_needs = Vec::new();
    let mut top_fails = Vec::new();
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
            if f.is_puzzle {
                top_curried = f
                    .params
                    .iter()
                    .filter(|p| p.is_curried)
                    .map(|p| p.name.clone())
                    .collect();
                top_needs = f.needs.clone();
                top_fails = f.fails.clone();
            }
        }
    }

    let raw_blue = render_blue_module_with_banner(&module, "--from rue");
    let blue_source = format_source(&raw_blue).unwrap_or(raw_blue);
    Ok(MigrationReport {
        detected_dialect: SourceDialect::Rue,
        blue_source,
        inferred_curried: top_curried,
        inferred_needs: top_needs,
        inferred_fails: top_fails,
        unchecked_casts_eliminated,
        promoted_total: module.is_total,
    })
}

fn infer_structural_list_decreases(f: &FnDecl) -> Option<Expr> {
    // Check if `f` is self-recursive and recurses strictly on `<list_param>.rest` (or a local alias `let rest = <list_param>.rest;`).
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
    for s in &f.body {
        if let Stmt::Let {
            name,
            value: Expr::Field { base, field },
            ..
        } = s
        {
            if field == "rest" {
                if let Expr::Ident(p) = base.as_ref() {
                    rest_aliases.insert(name.clone(), p.clone());
                }
            }
        }
    }

    for (idx, p) in f.params.iter().enumerate() {
        if !matches!(p.ty, TypeExpr::List(_)) {
            continue;
        }
        // Require an `if <p> is nil` base-case guard in `f.body`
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
    None
}

fn parse_curried_doc_hints(src: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for line in src.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("// Curried:") {
            for token in rest.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
                if !token.is_empty()
                    && token
                        .chars()
                        .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
                {
                    out.insert(token.to_ascii_lowercase());
                }
            }
        }
    }
    out
}

fn msg_to_camel_tag(msg: &str) -> String {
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
    if out.is_empty() {
        "AssertionFailed".into()
    } else {
        out
    }
}

fn upgrade_stmts(
    stmts: &[Stmt],
    needs: &mut BTreeSet<String>,
    fails: &mut BTreeSet<String>,
    callees: &mut BTreeSet<String>,
    eliminated_casts: &mut usize,
) -> Vec<Stmt> {
    let mut out = Vec::new();
    for stmt in stmts {
        match stmt {
            Stmt::Let {
                name,
                ty,
                value,
                span,
            } => {
                // Upgrade `let lin = unchecked_cast::<EscrowLineage>(lineage);`
                // into safe Z3 crash-subsumption `assert lineage is EscrowLineage, MalformedEscrowLineage;` + binding!
                let mut target_cast_struct = None;
                if let Expr::Cast {
                    expr: inner,
                    ty: target_ty,
                } = value
                {
                    match target_ty {
                        TypeExpr::Named(ref n)
                            if !matches!(
                                n.as_str(),
                                "Bytes"
                                    | "Bytes32"
                                    | "Int"
                                    | "Bool"
                                    | "Any"
                                    | "Condition"
                                    | "PublicKey"
                                    | "K1PublicKey"
                                    | "R1PublicKey"
                                    | "K1Signature"
                                    | "R1Signature"
                            ) =>
                        {
                            target_cast_struct = Some((inner.clone(), target_ty.clone()));
                        }
                        TypeExpr::Tuple(ref elems) if !elems.is_empty() => {
                            target_cast_struct = Some((inner.clone(), target_ty.clone()));
                        }
                        _ => {}
                    }
                }
                if let Some((inner, target_ty)) = target_cast_struct {
                    *eliminated_casts += 1;
                    let upgraded_inner =
                        upgrade_expr(&inner, needs, fails, callees, eliminated_casts);
                    let fail_tag =
                        msg_to_camel_tag(&format!("Malformed {}", target_ty.display_name()));
                    fails.insert(fail_tag.clone());
                    out.push(Stmt::Assert {
                        cond: Expr::IsType {
                            expr: Box::new(upgraded_inner.clone()),
                            ty: target_ty.clone(),
                        },
                        fail_tag: Some(fail_tag),
                        span: *span,
                    });
                    out.push(Stmt::Let {
                        name: name.clone(),
                        ty: Some(target_ty),
                        value: upgraded_inner,
                        span: *span,
                    });
                    continue;
                }
                let upgraded_val = upgrade_expr(value, needs, fails, callees, eliminated_casts);
                out.push(Stmt::Let {
                    name: name.clone(),
                    ty: ty.clone(),
                    value: upgraded_val,
                    span: *span,
                });
            }
            Stmt::Assert {
                cond,
                fail_tag,
                span,
            } => {
                let upgraded_cond = upgrade_expr(cond, needs, fails, callees, eliminated_casts);
                let tag = fail_tag
                    .as_deref()
                    .map(msg_to_camel_tag)
                    .unwrap_or_else(|| "AssertionFailed".into());
                fails.insert(tag.clone());
                out.push(Stmt::Assert {
                    cond: upgraded_cond,
                    fail_tag: Some(tag),
                    span: *span,
                });
            }
            Stmt::Fail { tag, span } => {
                let clean = msg_to_camel_tag(tag);
                fails.insert(clean.clone());
                out.push(Stmt::Fail {
                    tag: clean,
                    span: *span,
                });
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                span,
            } => {
                let upgraded_cond = upgrade_expr(cond, needs, fails, callees, eliminated_casts);
                let tb = upgrade_stmts(then_branch, needs, fails, callees, eliminated_casts);
                let eb = else_branch
                    .as_ref()
                    .map(|b| upgrade_stmts(b, needs, fails, callees, eliminated_casts));
                out.push(Stmt::If {
                    cond: upgraded_cond,
                    then_branch: tb,
                    else_branch: eb,
                    span: *span,
                });
            }
            Stmt::Return { value, span } => {
                let upgraded_v = value
                    .as_ref()
                    .map(|v| upgrade_expr(v, needs, fails, callees, eliminated_casts));
                out.push(Stmt::Return {
                    value: upgraded_v,
                    span: *span,
                });
            }
            Stmt::Emit { condition, span } => {
                let upgraded_c = upgrade_expr(condition, needs, fails, callees, eliminated_casts);
                out.push(Stmt::Emit {
                    condition: upgraded_c,
                    span: *span,
                });
            }
            Stmt::Consume {
                token,
                action,
                args,
                span,
            } => {
                let upgraded_args = args
                    .iter()
                    .map(|a| upgrade_expr(a, needs, fails, callees, eliminated_casts))
                    .collect();
                out.push(Stmt::Consume {
                    token: token.clone(),
                    action: action.clone(),
                    args: upgraded_args,
                    span: *span,
                });
            }
            Stmt::Expr(e) => {
                let upgraded_e = upgrade_expr(e, needs, fails, callees, eliminated_casts);
                out.push(Stmt::Expr(upgraded_e));
            }
            Stmt::LetStructDestructure {
                struct_name,
                bindings,
                allow_omitted,
                value,
                span,
            } => {
                let upgraded_v = upgrade_expr(value, needs, fails, callees, eliminated_casts);
                out.push(Stmt::LetStructDestructure {
                    struct_name: struct_name.clone(),
                    bindings: bindings.clone(),
                    allow_omitted: *allow_omitted,
                    value: upgraded_v,
                    span: *span,
                });
            }
            Stmt::Prove { expr, span } => {
                let upgraded_e = upgrade_expr(expr, needs, fails, callees, eliminated_casts);
                out.push(Stmt::Prove {
                    expr: upgraded_e,
                    span: *span,
                });
            }
        }
    }
    out
}

fn upgrade_expr(
    expr: &Expr,
    needs: &mut BTreeSet<String>,
    fails: &mut BTreeSet<String>,
    callees: &mut BTreeSet<String>,
    eliminated_casts: &mut usize,
) -> Expr {
    match expr {
        Expr::StructInit { name, fields } => {
            if let Some(cap) = condition_capability(name) {
                needs.insert(cap.to_string());
            }
            let new_fields = fields
                .iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        upgrade_expr(v, needs, fails, callees, eliminated_casts),
                    )
                })
                .collect();
            Expr::StructInit {
                name: name.clone(),
                fields: new_fields,
            }
        }
        Expr::Call { callee, args } => {
            callees.insert(callee.clone());
            let new_args = args
                .iter()
                .map(|a| upgrade_expr(a, needs, fails, callees, eliminated_casts))
                .collect();
            Expr::Call {
                callee: callee.clone(),
                args: new_args,
            }
        }
        Expr::Invoke { callee, args } => {
            let new_callee = upgrade_expr(callee, needs, fails, callees, eliminated_casts);
            let new_args = args
                .iter()
                .map(|item| match item {
                    ListItem::Elem(e) => {
                        ListItem::Elem(upgrade_expr(e, needs, fails, callees, eliminated_casts))
                    }
                    ListItem::Spread(e) => {
                        ListItem::Spread(upgrade_expr(e, needs, fails, callees, eliminated_casts))
                    }
                })
                .collect();
            Expr::Invoke {
                callee: Box::new(new_callee),
                args: new_args,
            }
        }
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(upgrade_expr(base, needs, fails, callees, eliminated_casts)),
            index: Box::new(upgrade_expr(index, needs, fails, callees, eliminated_casts)),
        },
        Expr::Slice { base, start, end } => Expr::Slice {
            base: Box::new(upgrade_expr(base, needs, fails, callees, eliminated_casts)),
            start: start
                .as_ref()
                .map(|s| Box::new(upgrade_expr(s, needs, fails, callees, eliminated_casts))),
            end: end
                .as_ref()
                .map(|e| Box::new(upgrade_expr(e, needs, fails, callees, eliminated_casts))),
        },
        Expr::Unary { op, expr: i } => Expr::Unary {
            op: *op,
            expr: Box::new(upgrade_expr(i, needs, fails, callees, eliminated_casts)),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(upgrade_expr(base, needs, fails, callees, eliminated_casts)),
            field: field.clone(),
        },
        Expr::IsType { expr: i, ty } => Expr::IsType {
            expr: Box::new(upgrade_expr(i, needs, fails, callees, eliminated_casts)),
            ty: ty.clone(),
        },
        Expr::Cast { expr: i, ty } => {
            let upgraded_i = upgrade_expr(i, needs, fails, callees, eliminated_casts);
            if let TypeExpr::Named(ref n) = ty {
                if n == "Bool" {
                    *eliminated_casts += 1;
                    return Expr::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(Expr::IsType {
                            expr: Box::new(upgraded_i),
                            ty: TypeExpr::Nil,
                        }),
                    };
                }
                if let Some(cap) = condition_capability(n) {
                    needs.insert(cap.to_string());
                    *eliminated_casts += 1;
                    return Expr::Cast {
                        expr: Box::new(upgraded_i),
                        ty: TypeExpr::Named("Condition".into()),
                    };
                }
            }
            Expr::Cast {
                expr: Box::new(upgraded_i),
                ty: ty.clone(),
            }
        }
        Expr::Binary { op, left, right } => Expr::Binary {
            op: *op,
            left: Box::new(upgrade_expr(left, needs, fails, callees, eliminated_casts)),
            right: Box::new(upgrade_expr(right, needs, fails, callees, eliminated_casts)),
        },
        Expr::ListLit(items) => Expr::ListLit(
            items
                .iter()
                .map(|item| match item {
                    ListItem::Elem(e) => {
                        ListItem::Elem(upgrade_expr(e, needs, fails, callees, eliminated_casts))
                    }
                    ListItem::Spread(e) => {
                        ListItem::Spread(upgrade_expr(e, needs, fails, callees, eliminated_casts))
                    }
                })
                .collect(),
        ),
        Expr::Tuple(elems) => Expr::Tuple(
            elems
                .iter()
                .map(|e| upgrade_expr(e, needs, fails, callees, eliminated_casts))
                .collect(),
        ),
        Expr::Block { stmts, expr: tail } => {
            let new_stmts = upgrade_stmts(stmts, needs, fails, callees, eliminated_casts);
            let new_tail = upgrade_expr(tail, needs, fails, callees, eliminated_casts);
            Expr::Block {
                stmts: new_stmts,
                expr: Box::new(new_tail),
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(upgrade_expr(cond, needs, fails, callees, eliminated_casts)),
            then_expr: Box::new(upgrade_expr(
                then_expr,
                needs,
                fails,
                callees,
                eliminated_casts,
            )),
            else_expr: Box::new(upgrade_expr(
                else_expr,
                needs,
                fails,
                callees,
                eliminated_casts,
            )),
        },
        Expr::ForFold {
            item_var,
            list_expr,
            acc_var,
            init_expr,
            body_stmts,
            result_expr,
        } => Expr::ForFold {
            item_var: item_var.clone(),
            list_expr: Box::new(upgrade_expr(
                list_expr,
                needs,
                fails,
                callees,
                eliminated_casts,
            )),
            acc_var: acc_var.clone(),
            init_expr: Box::new(upgrade_expr(
                init_expr,
                needs,
                fails,
                callees,
                eliminated_casts,
            )),
            body_stmts: upgrade_stmts(body_stmts, needs, fails, callees, eliminated_casts),
            result_expr: Box::new(upgrade_expr(
                result_expr,
                needs,
                fails,
                callees,
                eliminated_casts,
            )),
        },
        Expr::ForMap {
            item_var,
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
        } => Expr::ForMap {
            item_var: item_var.clone(),
            list_expr: Box::new(upgrade_expr(
                list_expr,
                needs,
                fails,
                callees,
                eliminated_casts,
            )),
            filter_cond: filter_cond
                .as_ref()
                .map(|fc| Box::new(upgrade_expr(fc, needs, fails, callees, eliminated_casts))),
            body_stmts: upgrade_stmts(body_stmts, needs, fails, callees, eliminated_casts),
            result_expr: Box::new(upgrade_expr(
                result_expr,
                needs,
                fails,
                callees,
                eliminated_casts,
            )),
        },
        Expr::Lambda {
            params,
            ret_ty,
            body,
        } => Expr::Lambda {
            params: params.clone(),
            ret_ty: ret_ty.clone(),
            body: Box::new(upgrade_expr(body, needs, fails, callees, eliminated_casts)),
        },
        other => other.clone(),
    }
}

fn render_blue_module_with_banner(m: &Module, flag_label: &str) -> String {
    let mut out = format!(
        "// Auto-migrated to Blue v{} (`blue migrate {flag_label}`)\n\n",
        env!("CARGO_PKG_VERSION")
    );
    if m.is_total {
        out.push_str("#![total]\n\n");
    }
    if !m.imports.is_empty() {
        let mut emitted_stems = BTreeSet::new();
        for imp in &m.imports {
            let trimmed = imp.strip_prefix("super::").unwrap_or(imp.as_str());
            let stem = trimmed
                .split("::")
                .next()
                .unwrap_or(trimmed)
                .split('.')
                .next()
                .unwrap_or(trimmed)
                .trim();
            if !stem.is_empty() && emitted_stems.insert(stem.to_string()) {
                out.push_str(&format!("import {stem};\n"));
            }
        }
        out.push('\n');
    }
    for item in &m.items {
        match item {
            Item::Const(c) => {
                if c.exported {
                    out.push_str("export ");
                }
                if c.is_inline {
                    out.push_str("inline ");
                }
                let rendered_val = match (&c.ty, &c.value) {
                    (TypeExpr::Named(n), Expr::Int(v))
                        if (n == "Bytes" || n == "Bytes32") && (1..=255).contains(v) =>
                    {
                        format!("0x{:02x}", *v as u8)
                    }
                    _ => render_expr(&c.value),
                };
                out.push_str(&format!(
                    "const {}: {} = {};\n\n",
                    c.name,
                    c.ty.display_name(),
                    rendered_val
                ));
            }
            Item::Struct(s) => {
                if s.exported {
                    out.push_str("export ");
                }
                if s.is_linear {
                    out.push_str("linear ");
                }
                out.push_str(&format!("struct {} {{\n", s.name));
                for f in &s.fields {
                    out.push_str("    ");
                    if f.is_rest_spread {
                        out.push_str("...");
                    }
                    out.push_str(&f.name);
                    if let Some(t) = &f.ty {
                        out.push_str(&format!(": {}", t.display_name()));
                    }
                    if let Some(v) = &f.fixed_value {
                        out.push_str(&format!(" = {}", render_expr(v)));
                    }
                    out.push_str(",\n");
                }
                out.push_str("}\n\n");
            }
            Item::TypeAlias(ta) => {
                if ta.exported {
                    out.push_str("export ");
                }
                out.push_str(&format!(
                    "type {} = {};\n\n",
                    ta.name,
                    ta.target.display_name()
                ));
            }
            Item::Fn(f) => {
                if f.is_puzzle {
                    out.push_str("#[puzzle]\n");
                }
                if f.is_total {
                    out.push_str("#[total]\n");
                }
                if f.is_partial {
                    out.push_str("#[partial]\n");
                }
                if let Some(mc) = f.max_cost {
                    out.push_str(&format!("#[max_cost({mc})]\n"));
                }
                if f.exported {
                    out.push_str("export ");
                }
                if f.is_spec {
                    out.push_str("spec ");
                }
                if f.is_inline {
                    out.push_str("inline ");
                }
                let params: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| {
                        let prefix = if p.is_curried { "#[curried] " } else { "" };
                        let dots = if p.is_rest_spread { "..." } else { "" };
                        format!("{prefix}{dots}{}: {}", p.name, p.ty.display_name())
                    })
                    .collect();
                out.push_str(&format!("fn {}({})", f.name, params.join(", ")));
                if let Some(rt) = &f.ret_ty {
                    out.push_str(&format!(" -> {}", rt.display_name()));
                }
                for req in &f.requires {
                    out.push_str(&format!("\n  requires {{ {} }}", render_expr(req)));
                }
                for ens in &f.ensures {
                    out.push_str(&format!("\n  ensures {{ {} }}", render_expr(ens)));
                }
                if let Some(dec) = &f.decreases {
                    out.push_str(&format!("\n  decreases {{ {} }}", render_expr(dec)));
                }
                if !f.needs.is_empty() {
                    out.push_str(&format!("\n  needs {{ {} }}", f.needs.join(", ")));
                }
                if !f.fails.is_empty() {
                    out.push_str(&format!("\n  fails {{ {} }}", f.fails.join(", ")));
                }
                out.push_str(" {\n");
                for s in &f.body {
                    render_stmt(s, 1, &mut out);
                }
                out.push_str("}\n\n");
            }
            Item::Verify(v) => {
                let ps: Vec<String> = v
                    .params
                    .iter()
                    .map(|p| format!("{}: {}", p.name, p.ty.display_name()))
                    .collect();
                out.push_str(&format!("verify {}({}) {{\n", v.name, ps.join(", ")));
                for vs in &v.body {
                    match vs {
                        VerifyStmt::Assume(e) => {
                            out.push_str(&format!("    assume {};\n", render_expr(e)));
                        }
                        VerifyStmt::Assert(e) => {
                            out.push_str(&format!("    assert {};\n", render_expr(e)));
                        }
                        VerifyStmt::Let { name, value } => {
                            out.push_str(&format!("    let {name} = {};\n", render_expr(value)));
                        }
                    }
                }
                out.push_str("}\n\n");
            }
            Item::Test(t) => {
                if t.should_fail {
                    out.push_str("#[should_fail]\n");
                }
                if let Some(mc) = t.max_cost {
                    out.push_str(&format!("#[max_cost({mc})]\n"));
                }
                out.push_str(&format!("test {}() {{\n", t.name));
                for s in &t.body {
                    render_stmt(s, 1, &mut out);
                }
                out.push_str("}\n\n");
            }
        }
    }
    out
}

fn render_stmt(stmt: &Stmt, indent: usize, out: &mut String) {
    let pad = "    ".repeat(indent);
    match stmt {
        Stmt::Let {
            name, ty, value, ..
        } => {
            if let Some(t) = ty {
                out.push_str(&format!(
                    "{pad}let {name}: {} = {};\n",
                    t.display_name(),
                    render_expr(value)
                ));
            } else {
                out.push_str(&format!("{pad}let {name} = {};\n", render_expr(value)));
            }
        }
        Stmt::Emit { condition, .. } => {
            out.push_str(&format!("{pad}emit {};\n", render_expr(condition)));
        }
        Stmt::Consume {
            token,
            action,
            args,
            ..
        } => {
            let mut parts = vec![token.clone(), action.clone()];
            parts.extend(args.iter().map(render_expr));
            out.push_str(&format!("{pad}consume({});\n", parts.join(", ")));
        }
        Stmt::Assert { cond, fail_tag, .. } => {
            if let Some(tag) = fail_tag {
                out.push_str(&format!("{pad}assert {}, {tag};\n", render_expr(cond)));
            } else {
                out.push_str(&format!("{pad}assert {};\n", render_expr(cond)));
            }
        }
        Stmt::Fail { tag, .. } => {
            out.push_str(&format!("{pad}fail {tag};\n"));
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            out.push_str(&format!("{pad}if {} {{\n", render_expr(cond)));
            for s in then_branch {
                render_stmt(s, indent + 1, out);
            }
            if let Some(eb) = else_branch {
                out.push_str(&format!("{pad}}} else {{\n"));
                for s in eb {
                    render_stmt(s, indent + 1, out);
                }
            }
            out.push_str(&format!("{pad}}}\n"));
        }
        Stmt::Return { value, .. } => {
            if let Some(v) = value {
                out.push_str(&format!("{pad}return {};\n", render_expr(v)));
            } else {
                out.push_str(&format!("{pad}return;\n"));
            }
        }
        Stmt::Expr(e) => {
            out.push_str(&format!("{pad}{};\n", render_expr(e)));
        }
        Stmt::LetStructDestructure {
            struct_name,
            bindings,
            allow_omitted,
            value,
            ..
        } => {
            let mut parts: Vec<String> = bindings
                .iter()
                .map(|(f, alias)| {
                    if f == alias {
                        f.clone()
                    } else {
                        format!("{f}: {alias}")
                    }
                })
                .collect();
            if *allow_omitted {
                parts.push("..".to_string());
            }
            out.push_str(&format!(
                "{pad}let {struct_name} {{ {} }} = {};\n",
                parts.join(", "),
                render_expr(value)
            ));
        }
        Stmt::Prove { expr, .. } => {
            out.push_str(&format!("{pad}prove! {{ {} }};\n", render_expr(expr)));
        }
    }
}

fn render_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(v) => format!("{v}"),
        Expr::BigInt { text, .. } => text.clone(),
        Expr::Lambda {
            params,
            ret_ty,
            body,
        } => {
            let ps: Vec<String> = params
                .iter()
                .map(|p| format!("{}: {}", p.name, p.ty.display_name()))
                .collect();
            let ret = ret_ty
                .as_ref()
                .map(|t| format!(" -> {}", t.display_name()))
                .unwrap_or_default();
            format!("fn({}){ret} => {}", ps.join(", "), render_expr(body))
        }
        Expr::Bytes(b) => format!("0x{}", hex::encode(b)),
        Expr::Str(s) => format!("\"{}\"", escape_blue_str(s)),
        Expr::Bool(b) => format!("{b}"),
        Expr::Nil => "nil".into(),
        Expr::Ident(id) => id.clone(),
        Expr::Unary { op, expr: i } => match op {
            UnaryOp::Neg => format!("(-{})", render_expr(i)),
            UnaryOp::Not => format!("!({})", render_expr(i)),
        },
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
            format!("({} {sym} {})", render_expr(left), render_expr(right))
        }
        Expr::Field { base, field } => format!("{}.{field}", render_postfix_base(base)),
        Expr::Index { base, index } => {
            format!("{}[{}]", render_postfix_base(base), render_expr(index))
        }
        Expr::Slice { base, start, end } => {
            let st = start.as_deref().map(render_expr).unwrap_or_default();
            let en = end.as_deref().map(render_expr).unwrap_or_default();
            format!("{}[{st}..{en}]", render_postfix_base(base))
        }
        Expr::IsType { expr: i, ty } => {
            let t_str = if matches!(ty, TypeExpr::Union(_)) {
                format!("({})", ty.display_name())
            } else {
                ty.display_name()
            };
            format!("({} is {t_str})", render_expr(i))
        }
        Expr::Cast { expr: i, ty } => {
            let t_str = if matches!(ty, TypeExpr::Union(_)) {
                format!("({})", ty.display_name())
            } else {
                ty.display_name()
            };
            format!("({} as {t_str})", render_expr(i))
        }
        Expr::Call { callee, args } => {
            let a: Vec<String> = args.iter().map(render_expr).collect();
            format!("{callee}({})", a.join(", "))
        }
        Expr::Invoke { callee, args } => {
            let a: Vec<String> = args
                .iter()
                .map(|item| match item {
                    ListItem::Elem(e) => render_expr(e),
                    ListItem::Spread(e) => format!("...{}", render_expr(e)),
                })
                .collect();
            format!("{}({})", render_postfix_base(callee), a.join(", "))
        }
        Expr::StructInit { name, fields } => {
            if fields.is_empty() {
                return format!("{name} {{}}");
            }
            let fs: Vec<String> = fields
                .iter()
                .map(|(k, v)| {
                    if k == "__spread_base" {
                        format!("...{}", render_expr(v))
                    } else {
                        format!("{k}: {}", render_expr(v))
                    }
                })
                .collect();
            format!("{name} {{ {} }}", fs.join(", "))
        }
        Expr::ListLit(items) => {
            let is: Vec<String> = items
                .iter()
                .map(|item| match item {
                    ListItem::Elem(e) => render_expr(e),
                    ListItem::Spread(e) => format!("...{}", render_expr(e)),
                })
                .collect();
            format!("[{}]", is.join(", "))
        }
        Expr::Tuple(elems) => {
            let parts: Vec<String> = elems.iter().map(render_expr).collect();
            format!("({})", parts.join(", "))
        }
        Expr::Block { stmts, expr: tail } => {
            if stmts.iter().any(|s| matches!(s, Stmt::Fail { .. }))
                && matches!(tail.as_ref(), Expr::Nil)
            {
                let mut b = String::from("{\n");
                for s in stmts {
                    render_stmt(s, 2, &mut b);
                }
                b.push_str("    }");
                return b;
            }
            let mut b = String::from("{\n");
            for s in stmts {
                render_stmt(s, 2, &mut b);
            }
            b.push_str(&format!("        {}\n    }}", render_expr(tail)));
            b
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let t_str = if matches!(then_expr.as_ref(), Expr::Block { .. }) {
                render_expr(then_expr)
            } else {
                format!("{{ {} }}", render_expr(then_expr))
            };
            let e_str = if matches!(else_expr.as_ref(), Expr::Block { .. }) {
                render_expr(else_expr)
            } else {
                format!("{{ {} }}", render_expr(else_expr))
            };
            format!("if {} {t_str} else {e_str}", render_expr(cond))
        }
        Expr::ForFold {
            item_var,
            list_expr,
            acc_var,
            init_expr,
            body_stmts,
            result_expr,
        } => {
            let mut body = String::new();
            for s in body_stmts {
                render_stmt(s, 2, &mut body);
            }
            let init_rendered = if matches!(init_expr.as_ref(), Expr::StructInit { .. }) {
                format!("({})", render_expr(init_expr))
            } else {
                render_expr(init_expr)
            };
            format!(
                "for {item_var} in {} fold {acc_var} = {init_rendered} {{\n{body}        {}\n    }}",
                render_expr(list_expr),
                render_expr(result_expr)
            )
        }
        Expr::ForMap {
            item_var,
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
        } => {
            let mut body = String::new();
            for s in body_stmts {
                render_stmt(s, 2, &mut body);
            }
            let filt = filter_cond
                .as_deref()
                .map(|fc| format!(" if {}", render_expr(fc)))
                .unwrap_or_default();
            format!(
                "for {item_var} in {}{filt} {{\n{body}        {}\n    }}",
                render_expr(list_expr),
                render_expr(result_expr)
            )
        }
    }
}

fn escape_blue_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out
}

fn render_postfix_base(base: &Expr) -> String {
    match base {
        Expr::Ident(_)
        | Expr::Field { .. }
        | Expr::Index { .. }
        | Expr::Slice { .. }
        | Expr::Call { .. }
        | Expr::Invoke { .. }
        | Expr::ListLit(_)
        | Expr::Tuple(_) => render_expr(base),
        other => format!("({})", render_expr(other)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_migrator_eliminates_unchecked_cast_and_infers_needs_fails() {
        let rue_snippet = r#"
            // Curried: CONFIG
            export struct EscrowLineage {
                parent_parent_id: Bytes32,
                my_outer_ph: Bytes32,
            }
            fn parent_check(prev_amount: Int, my_amount: Int, lineage: EscrowLineage | nil, tail: List<Condition>) -> List<Condition> {
                if prev_amount != 0 {
                    let lin = unchecked_cast::<EscrowLineage>(lineage);
                    return [
                        AssertMyPuzzleHash { puzzle_hash: lin.my_outer_ph },
                        AssertMyParentId { parent_id: coinid(lin.parent_parent_id, lin.my_outer_ph, my_amount + prev_amount) },
                        ...tail,
                    ];
                }
                return tail;
            }
            export fn main(config: Bytes32, prev_amount: Int, my_amount: Int, lineage: EscrowLineage | nil) -> List<Condition> {
                assert my_amount > 0, "escrow: bad amount";
                return parent_check(prev_amount, my_amount, lineage, nil);
            }
        "#;

        let report = migrate_rue_to_blue(rue_snippet).unwrap();
        assert_eq!(report.unchecked_casts_eliminated, 1);
        assert!(!report.blue_source.contains("unchecked_cast"));
        assert!(report
            .inferred_needs
            .contains(&"Coin.AssertPuzzleHash".to_string()));
        assert!(report
            .inferred_needs
            .contains(&"Coin.AssertParentId".to_string()));
        assert!(report
            .inferred_fails
            .contains(&"MalformedEscrowLineage".to_string()));
        assert!(report
            .inferred_fails
            .contains(&"EscrowBadAmount".to_string()));
        assert!(report.blue_source.contains("#[curried] config: Bytes32"));
    }
}
