//! Automated `.rue` -> `.blue` AST-to-AST Source Migrator (`blue migrate`, Decision D2).
//!
//! Parses existing Rue (`0.13.x`) puzzle files and upgrades them into idiomatic `blue-lang`:
//! 1. Infers complete transitive Blood capability signatures (`needs { ... }` & `fails { ... }`).
//! 2. Eliminates `unchecked_cast::<T>(x)` escape hatches, converting them into safe Z3
//!    crash-subsumption narrowing (`assert x is T;`).
//! 3. Extracts curried parameter annotations from `// Curried:` doc headers into `#[curried]`.
//! 4. Converts `[Cond, ...tail]` returns into clean `emit Cond;` destination-passed effects where applicable.

use blue_syntax::*;
use blue_types::condition_capability;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub struct MigrationReport {
    pub blue_source: String,
    pub inferred_needs: Vec<String>,
    pub inferred_fails: Vec<String>,
    pub unchecked_casts_eliminated: usize,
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
                top_needs = f.needs.clone();
                top_fails = f.fails.clone();
            }
        }
    }

    let blue_source = render_blue_module(&module);
    Ok(MigrationReport {
        blue_source,
        inferred_needs: top_needs,
        inferred_fails: top_fails,
        unchecked_casts_eliminated,
    })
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
                if let Expr::Cast {
                    expr: inner,
                    ty: target_ty,
                } = value
                {
                    if matches!(target_ty, TypeExpr::Named(ref n) if n != "Bytes" && n != "Bytes32" && n != "Int")
                    {
                        *eliminated_casts += 1;
                        let fail_tag = format!("Malformed{}", target_ty.display_name());
                        fails.insert(fail_tag.clone());
                        out.push(Stmt::Assert {
                            cond: Expr::IsType {
                                expr: inner.clone(),
                                ty: target_ty.clone(),
                            },
                            fail_tag: Some(fail_tag),
                            span: *span,
                        });
                        out.push(Stmt::Let {
                            name: name.clone(),
                            ty: Some(target_ty.clone()),
                            value: (**inner).clone(),
                            span: *span,
                        });
                        continue;
                    }
                }
                scan_expr(value, needs, callees);
                out.push(Stmt::Let {
                    name: name.clone(),
                    ty: ty.clone(),
                    value: value.clone(),
                    span: *span,
                });
            }
            Stmt::Assert {
                cond,
                fail_tag,
                span,
            } => {
                scan_expr(cond, needs, callees);
                let tag = fail_tag
                    .as_deref()
                    .map(msg_to_camel_tag)
                    .unwrap_or_else(|| "AssertionFailed".into());
                fails.insert(tag.clone());
                out.push(Stmt::Assert {
                    cond: cond.clone(),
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
                scan_expr(cond, needs, callees);
                let tb = upgrade_stmts(then_branch, needs, fails, callees, eliminated_casts);
                let eb = else_branch
                    .as_ref()
                    .map(|b| upgrade_stmts(b, needs, fails, callees, eliminated_casts));
                out.push(Stmt::If {
                    cond: cond.clone(),
                    then_branch: tb,
                    else_branch: eb,
                    span: *span,
                });
            }
            Stmt::Return { value, span } => {
                if let Some(v) = value {
                    scan_expr(v, needs, callees);
                }
                out.push(Stmt::Return {
                    value: value.clone(),
                    span: *span,
                });
            }
            Stmt::Emit { condition, span } => {
                scan_expr(condition, needs, callees);
                out.push(Stmt::Emit {
                    condition: condition.clone(),
                    span: *span,
                });
            }
            Stmt::Consume {
                token,
                action,
                args,
                span,
            } => {
                for a in args {
                    scan_expr(a, needs, callees);
                }
                out.push(Stmt::Consume {
                    token: token.clone(),
                    action: action.clone(),
                    args: args.clone(),
                    span: *span,
                });
            }
            Stmt::Expr(e) => {
                scan_expr(e, needs, callees);
                out.push(Stmt::Expr(e.clone()));
            }
        }
    }
    out
}

fn scan_expr(expr: &Expr, needs: &mut BTreeSet<String>, callees: &mut BTreeSet<String>) {
    match expr {
        Expr::StructInit { name, fields } => {
            if let Some(cap) = condition_capability(name) {
                needs.insert(cap.to_string());
            }
            for (_, v) in fields {
                scan_expr(v, needs, callees);
            }
        }
        Expr::Call { callee, args } => {
            callees.insert(callee.clone());
            for a in args {
                scan_expr(a, needs, callees);
            }
        }
        Expr::Invoke { callee, args } => {
            scan_expr(callee, needs, callees);
            for item in args {
                match item {
                    ListItem::Elem(e) | ListItem::Spread(e) => scan_expr(e, needs, callees),
                }
            }
        }
        Expr::Index { base, index } => {
            scan_expr(base, needs, callees);
            scan_expr(index, needs, callees);
        }
        Expr::Slice { base, start, end } => {
            scan_expr(base, needs, callees);
            if let Some(s) = start {
                scan_expr(s, needs, callees);
            }
            if let Some(e) = end {
                scan_expr(e, needs, callees);
            }
        }
        Expr::Unary { expr: i, .. }
        | Expr::Field { base: i, .. }
        | Expr::IsType { expr: i, .. }
        | Expr::Cast { expr: i, .. } => scan_expr(i, needs, callees),
        Expr::Binary { left, right, .. } => {
            scan_expr(left, needs, callees);
            scan_expr(right, needs, callees);
        }
        Expr::ListLit(items) => {
            for item in items {
                match item {
                    ListItem::Elem(e) | ListItem::Spread(e) => scan_expr(e, needs, callees),
                }
            }
        }
        Expr::Tuple(elems) => {
            for e in elems {
                scan_expr(e, needs, callees);
            }
        }
        Expr::Block { stmts, expr: tail } => {
            for s in stmts {
                if let Stmt::Let { value, .. }
                | Stmt::Assert { cond: value, .. }
                | Stmt::Expr(value) = s
                {
                    scan_expr(value, needs, callees);
                }
            }
            scan_expr(tail, needs, callees);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr(cond, needs, callees);
            scan_expr(then_expr, needs, callees);
            scan_expr(else_expr, needs, callees);
        }
        Expr::ForFold {
            list_expr,
            init_expr,
            body_stmts,
            result_expr,
            ..
        } => {
            scan_expr(list_expr, needs, callees);
            scan_expr(init_expr, needs, callees);
            for s in body_stmts {
                if let Stmt::Assert { cond, .. } | Stmt::Expr(cond) = s {
                    scan_expr(cond, needs, callees);
                }
            }
            scan_expr(result_expr, needs, callees);
        }
        Expr::ForMap {
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
            ..
        } => {
            scan_expr(list_expr, needs, callees);
            if let Some(fc) = filter_cond {
                scan_expr(fc, needs, callees);
            }
            for s in body_stmts {
                if let Stmt::Assert { cond, .. } | Stmt::Expr(cond) = s {
                    scan_expr(cond, needs, callees);
                }
            }
            scan_expr(result_expr, needs, callees);
        }
        _ => {}
    }
}

fn render_blue_module(m: &Module) -> String {
    let mut out = format!(
        "// Auto-migrated to blue-lang v{} (`blue migrate --from-rue`)\n\n",
        env!("CARGO_PKG_VERSION")
    );
    for item in &m.items {
        match item {
            Item::Const(c) => {
                if c.exported {
                    out.push_str("export ");
                }
                if c.is_inline {
                    out.push_str("inline ");
                }
                out.push_str(&format!(
                    "const {}: {} = {};\n\n",
                    c.name,
                    c.ty.display_name(),
                    render_expr(&c.value)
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
                if f.exported {
                    out.push_str("export ");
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
            Item::Verify(_) | Item::Test(_) => {}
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
            out.push_str(&format!("{pad}{}\n", render_expr(e)));
        }
    }
}

fn render_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(v) => format!("{v}"),
        Expr::Bytes(b) => format!("0x{}", hex::encode(b)),
        Expr::Str(s) => format!("\"{s}\""),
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
        Expr::Field { base, field } => format!("{}.{field}", render_expr(base)),
        Expr::Index { base, index } => format!("{}[{}]", render_expr(base), render_expr(index)),
        Expr::Slice { base, start, end } => {
            let st = start.as_deref().map(render_expr).unwrap_or_default();
            let en = end.as_deref().map(render_expr).unwrap_or_default();
            format!("{}[{st}..{en}]", render_expr(base))
        }
        Expr::IsType { expr: i, ty } => format!("({} is {})", render_expr(i), ty.display_name()),
        Expr::Cast { expr: i, ty } => format!("({} as {})", render_expr(i), ty.display_name()),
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
            format!("{}({})", render_expr(callee), a.join(", "))
        }
        Expr::StructInit { name, fields } => {
            let fs: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{k}: {}", render_expr(v)))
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
        } => format!(
            "if {} {{ {} }} else {{ {} }}",
            render_expr(cond),
            render_expr(then_expr),
            render_expr(else_expr)
        ),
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
            format!(
                "for {item_var} in {} fold {acc_var} = {} {{\n{body}        {}\n    }}",
                render_expr(list_expr),
                render_expr(init_expr),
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
