//! Lossless, Comment-Preserving Canonical Formatter for Blue (`blue fmt`, Decision D13).
//!
//! Parses `.blue` source via `blue-syntax` (validating syntax + AST round-trip integrity) and
//! emits canonical 4-space-indented Blue source code while preserving all leading, inline, and
//! trailing `//` and `/* ... */` comments.

use blue_syntax::{
    tokenize_with_comments, BinOp, Comment, ConstDecl, Expr, FnDecl, Item, ListItem, Module, Param,
    Parser, PuzzleAbi, Stmt, StructDecl, TestDecl, TypeAliasDecl, UnaryOp, VerifyDecl, VerifyStmt,
};

struct CommentCursor<'a> {
    comments: &'a [Comment],
    idx: usize,
    last_emitted_line: usize,
}

impl<'a> CommentCursor<'a> {
    fn new(comments: &'a [Comment]) -> Self {
        Self {
            comments,
            idx: 0,
            last_emitted_line: 0,
        }
    }

    fn flush_before_line(&mut self, target_line: usize, indent: usize, out: &mut String) {
        let pad = " ".repeat(indent);
        while self.idx < self.comments.len() && self.comments[self.idx].span.line <= target_line {
            let c = &self.comments[self.idx];
            if self.last_emitted_line > 0
                && c.span.line > self.last_emitted_line + 1
                && !out.ends_with("\n\n")
                && !out.is_empty()
            {
                out.push('\n');
            }
            out.push_str(&pad);
            out.push_str(c.text.trim_end());
            out.push('\n');
            self.last_emitted_line = c.span.line;
            self.idx += 1;
        }
    }

    fn flush_remaining(&mut self, indent: usize, out: &mut String) {
        let pad = " ".repeat(indent);
        while self.idx < self.comments.len() {
            let c = &self.comments[self.idx];
            if !out.is_empty() && !out.ends_with("\n\n") && c.span.line > self.last_emitted_line + 1
            {
                out.push('\n');
            }
            out.push_str(&pad);
            out.push_str(c.text.trim_end());
            out.push('\n');
            self.last_emitted_line = c.span.line;
            self.idx += 1;
        }
    }
}

/// Format a `.blue` source string canonically, preserving comments and verifying AST round-trip equivalence.
pub fn format_source(src: &str) -> Result<String, String> {
    let (_, comments) = tokenize_with_comments(src)?;
    let ast = Parser::parse_source(src)?;

    let mut cursor = CommentCursor::new(&comments);
    let mut out = String::new();
    format_module(&ast, &mut cursor, &mut out);
    cursor.flush_remaining(0, &mut out);

    let trimmed = out.trim_end().to_string() + "\n";

    // Fail-closed round-trip AST verification (ignoring source Span offsets)
    let reparsed = Parser::parse_source(&trimmed)
        .map_err(|e| format!("formatter internal round-trip parse failure: {e}"))?;
    if strip_spans_module(&ast) != strip_spans_module(&reparsed) {
        return Err("formatter round-trip AST mismatch (fail-closed safety abort)".to_string());
    }

    Ok(trimmed)
}

/// Check whether `src` is already canonically formatted.
pub fn check_formatted(src: &str) -> Result<bool, String> {
    let formatted = format_source(src)?;
    Ok(src == formatted)
}

fn format_module(m: &Module, comments: &mut CommentCursor<'_>, out: &mut String) {
    let first_item_line = m.items.first().map(item_line).unwrap_or(usize::MAX);

    if m.is_total || m.is_pqc_strict || !m.imports.is_empty() {
        // Flush file-header banner comments appearing before the first import/item
        let import_cut = first_item_line.saturating_sub(1);
        let mut header_end = 0usize;
        for c in comments.comments {
            if c.span.line == header_end + 1 || header_end == 0 && c.span.line <= 3 {
                if c.span.line < import_cut {
                    header_end = c.span.line;
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        if header_end > 0 {
            comments.flush_before_line(header_end, 0, out);
            if !out.ends_with("\n\n") {
                out.push('\n');
            }
        }
        if m.is_total {
            out.push_str("#![total]\n");
        }
        if m.is_pqc_strict {
            out.push_str("#![pqc_strict]\n");
        }
        if (m.is_total || m.is_pqc_strict) && (!m.imports.is_empty() || !m.items.is_empty()) {
            out.push('\n');
        }
        for imp in &m.imports {
            out.push_str(&format!("import {imp};\n"));
        }
        if !m.imports.is_empty() && !m.items.is_empty() {
            out.push('\n');
        }
    }

    for (idx, item) in m.items.iter().enumerate() {
        let line = item_line(item);
        comments.flush_before_line(line.saturating_sub(1), 0, out);
        if idx > 0 && !out.ends_with("\n\n") && !is_compact_const_pair(&m.items[idx - 1], item) {
            if !out.ends_with('\n') {
                out.push('\n');
            }
            // Don't insert a blank line between a doc comment and its item!
            let ended_with_comment =
                out.trim_end_matches('\n').lines().last().is_some_and(|l| {
                    l.trim_start().starts_with("//") || l.trim_end().ends_with("*/")
                });
            if !ended_with_comment {
                out.push('\n');
            }
        }
        format_item(item, comments, out);
        comments.last_emitted_line = line;
    }
}

fn is_compact_const_pair(prev: &Item, cur: &Item) -> bool {
    matches!((prev, cur), (Item::Const(_), Item::Const(_)))
}

fn item_line(item: &Item) -> usize {
    match item {
        Item::Const(c) => c.span.line,
        Item::Struct(s) => s.span.line,
        Item::TypeAlias(t) => t.span.line,
        Item::Fn(f) => f.span.line,
        Item::Verify(v) => v.span.line,
        Item::Test(t) => t.span.line,
    }
}

fn format_item(item: &Item, comments: &mut CommentCursor<'_>, out: &mut String) {
    match item {
        Item::Const(c) => format_const(c, out),
        Item::Struct(s) => format_struct(s, out),
        Item::TypeAlias(t) => format_type_alias(t, out),
        Item::Verify(v) => format_verify(v, out),
        Item::Test(t) => format_test(t, comments, out),
        Item::Fn(f) => format_fn(f, comments, out),
    }
}

fn format_const(c: &ConstDecl, out: &mut String) {
    if c.exported {
        out.push_str("export ");
    }
    if c.is_inline {
        out.push_str("inline ");
    }
    out.push_str(&format!(
        "const {}: {} = {};\n",
        c.name,
        c.ty.display_name(),
        format_expr(&c.value, 0)
    ));
}

fn format_struct(s: &StructDecl, out: &mut String) {
    if s.exported {
        out.push_str("export ");
    }
    if s.is_linear {
        out.push_str("linear ");
    }
    out.push_str(&format!("struct {} {{\n", s.name));
    for f in &s.fields {
        out.push_str("    ");
        if f.is_ghost {
            out.push_str("ghost ");
            out.push_str(&f.name);
            if let Some(inv) = &f.ghost_invariant {
                out.push_str(&format!(": {{ {} }}", format_expr(inv, 4)));
            }
            out.push_str(",\n");
            continue;
        }
        if f.is_rest_spread {
            out.push_str("...");
        }
        out.push_str(&f.name);
        if let Some(ty) = &f.ty {
            out.push_str(&format!(": {}", ty.display_name()));
        }
        if let Some(val) = &f.fixed_value {
            out.push_str(&format!(" = {}", format_expr(val, 4)));
        }
        out.push_str(",\n");
    }
    out.push_str("}\n");
}

fn format_type_alias(t: &TypeAliasDecl, out: &mut String) {
    if t.exported {
        out.push_str("export ");
    }
    out.push_str(&format!("type {} = {};\n", t.name, t.target.display_name()));
}

fn format_verify(v: &VerifyDecl, out: &mut String) {
    out.push_str(&format!("verify {}(", v.name));
    let ps: Vec<String> = v.params.iter().map(format_param).collect();
    out.push_str(&ps.join(", "));
    out.push_str(") {\n");
    for s in &v.body {
        match s {
            VerifyStmt::Assume(e) => out.push_str(&format!("    assume {};\n", format_expr(e, 4))),
            VerifyStmt::Assert(e) => out.push_str(&format!("    assert {};\n", format_expr(e, 4))),
            VerifyStmt::Let { name, value } => {
                out.push_str(&format!("    let {name} = {};\n", format_expr(value, 4)));
            }
        }
    }
    out.push_str("}\n");
}

fn format_test(t: &TestDecl, comments: &mut CommentCursor<'_>, out: &mut String) {
    if t.should_fail {
        out.push_str("#[should_fail]\n");
    }
    if let Some(mc) = t.max_cost {
        out.push_str(&format!("#[max_cost({mc})]\n"));
    }
    out.push_str(&format!("test {}() {{\n", t.name));
    format_stmts(&t.body, 4, comments, out);
    out.push_str("}\n");
}

fn format_fn(f: &FnDecl, comments: &mut CommentCursor<'_>, out: &mut String) {
    let is_implicit_main_puzzle = !f.is_spec && f.exported && f.name == "main";
    if f.is_puzzle && !is_implicit_main_puzzle {
        out.push_str("#[puzzle]\n");
    }
    if f.is_total {
        out.push_str("#[total]\n");
    }
    if f.is_partial {
        out.push_str("#[partial]\n");
    }
    if f.abi == PuzzleAbi::PackedHuffman {
        out.push_str("#[abi(packed)]\n");
    }
    if let Some(mc) = f.max_cost {
        out.push_str(&format!("#[max_cost({mc})]\n"));
    }
    if f.exported {
        out.push_str("export ");
    }
    if f.is_inline {
        out.push_str("inline ");
    }
    if f.is_spec {
        out.push_str("spec ");
    }
    out.push_str(&format!("fn {}(", f.name));
    let ps: Vec<String> = f.params.iter().map(format_param).collect();
    let inline_params = ps.join(", ");
    if ps.len() > 3 || inline_params.len() > 72 || f.params.iter().any(|p| p.is_curried) {
        out.push('\n');
        for p in &ps {
            out.push_str(&format!("    {p},\n"));
        }
        out.push(')');
    } else {
        out.push_str(&inline_params);
        out.push(')');
    }

    if let Some(ret) = &f.ret_ty {
        out.push_str(&format!(" -> {}", ret.display_name()));
    }
    if !f.needs.is_empty() {
        format_cap_clause("needs", &f.needs, out);
    }
    if !f.fails.is_empty() {
        format_cap_clause("fails", &f.fails, out);
    }
    if !f.requires.is_empty() {
        format_contract_clause("requires", &f.requires, out);
    }
    if !f.ensures.is_empty() {
        format_contract_clause("ensures", &f.ensures, out);
    }
    if let Some(dec) = &f.decreases {
        out.push_str(&format!("\n  decreases {{ {} }}", format_expr(dec, 4)));
    }
    out.push_str(" {\n");
    format_stmts(&f.body, 4, comments, out);
    out.push_str("}\n");
}

fn format_contract_clause(kw: &str, exprs: &[Expr], out: &mut String) {
    let rendered: Vec<String> = exprs.iter().map(|e| format_expr(e, 4)).collect();
    if rendered.len() == 1 && rendered[0].len() <= 68 && !rendered[0].contains('\n') {
        out.push_str(&format!("\n  {kw} {{ {} }}", rendered[0]));
    } else {
        out.push_str(&format!("\n  {kw} {{\n"));
        for item in &rendered {
            out.push_str(&format!("    {item};\n"));
        }
        out.push_str("  }");
    }
}

fn format_cap_clause(kw: &str, items: &[String], out: &mut String) {
    let joined = items.join(", ");
    if items.len() > 4 || joined.len() > 68 {
        out.push_str(&format!("\n  {kw} {{\n"));
        for (i, item) in items.iter().enumerate() {
            let comma = if i + 1 < items.len() { "," } else { "" };
            out.push_str(&format!("    {item}{comma}\n"));
        }
        out.push_str("  }");
    } else {
        out.push_str(&format!("\n  {kw} {{ {joined} }}"));
    }
}

fn format_param(p: &Param) -> String {
    let mut s = String::new();
    if p.is_curried {
        s.push_str("#[curried] ");
    }
    if p.is_rest_spread {
        s.push_str("...");
    }
    s.push_str(&format!("{}: {}", p.name, p.ty.display_name()));
    s
}

fn stmt_line(s: &Stmt) -> Option<usize> {
    match s {
        Stmt::Let { span, .. }
        | Stmt::LetStructDestructure { span, .. }
        | Stmt::Prove { span, .. }
        | Stmt::Emit { span, .. }
        | Stmt::Consume { span, .. }
        | Stmt::Assert { span, .. }
        | Stmt::Fail { span, .. }
        | Stmt::If { span, .. }
        | Stmt::Return { span, .. } => Some(span.line),
        Stmt::Expr(_) => None,
    }
}

fn format_stmts(stmts: &[Stmt], indent: usize, comments: &mut CommentCursor<'_>, out: &mut String) {
    let pad = " ".repeat(indent);
    for stmt in stmts {
        if let Some(line) = stmt_line(stmt) {
            if line > 0 {
                comments.flush_before_line(line.saturating_sub(1), indent, out);
            }
        }
        match stmt {
            Stmt::Let {
                name, ty, value, ..
            } => {
                out.push_str(&pad);
                out.push_str("let ");
                out.push_str(name);
                if let Some(t) = ty {
                    out.push_str(&format!(": {}", t.display_name()));
                }
                out.push_str(" = ");
                out.push_str(&format_expr(value, indent));
                out.push_str(";\n");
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
                let inner = if parts.is_empty() {
                    "{}".to_string()
                } else {
                    format!("{{ {} }}", parts.join(", "))
                };
                out.push_str(&format!(
                    "{pad}let {struct_name} {inner} = {};\n",
                    format_expr(value, indent)
                ));
            }
            Stmt::Prove { expr, .. } => {
                out.push_str(&format!("{pad}prove! {{ {} }};\n", format_expr(expr, indent)));
            }
            Stmt::Emit { condition, .. } => {
                out.push_str(&format!("{pad}emit {};\n", format_expr(condition, indent)));
            }
            Stmt::Consume {
                token,
                action,
                args,
                ..
            } => {
                let mut parts = vec![token.clone(), action.clone()];
                for a in args {
                    parts.push(format_expr(a, indent));
                }
                out.push_str(&format!("{pad}consume({});\n", parts.join(", ")));
            }
            Stmt::Assert { cond, fail_tag, .. } => {
                out.push_str(&pad);
                out.push_str("assert ");
                out.push_str(&format_expr(cond, indent));
                if let Some(tag) = fail_tag {
                    out.push_str(", ");
                    out.push_str(tag);
                }
                out.push_str(";\n");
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
                out.push_str(&format!("{pad}if {} {{\n", format_expr(cond, indent)));
                format_stmts(then_branch, indent + 4, comments, out);
                if let Some(eb) = else_branch {
                    if eb.len() == 1 && matches!(eb[0], Stmt::If { .. }) {
                        out.push_str(&format!("{pad}}} else "));
                        let mut nested = String::new();
                        format_stmts(eb, indent, comments, &mut nested);
                        out.push_str(nested.trim_start());
                    } else {
                        out.push_str(&format!("{pad}}} else {{\n"));
                        format_stmts(eb, indent + 4, comments, out);
                        out.push_str(&format!("{pad}}}\n"));
                    }
                } else {
                    out.push_str(&format!("{pad}}}\n"));
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    out.push_str(&format!("{pad}return {};\n", format_expr(v, indent)));
                } else {
                    out.push_str(&format!("{pad}return;\n"));
                }
            }
            Stmt::Expr(e) => {
                out.push_str(&format!("{pad}{};\n", format_expr(e, indent)));
            }
        }
    }
}

fn exact_prec(op: &BinOp) -> u8 {
    match op {
        BinOp::LogOr => 1,
        BinOp::LogAnd => 2,
        BinOp::BitOr => 3,
        BinOp::BitXor => 4,
        BinOp::BitAnd => 5,
        BinOp::Eq | BinOp::Ne | BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le => 6,
        BinOp::Shl | BinOp::Shr | BinOp::UShr => 7,
        BinOp::Add | BinOp::Sub => 8,
        BinOp::Mul | BinOp::Div | BinOp::Mod => 9,
    }
}

fn binop_symbol(op: &BinOp) -> &'static str {
    match op {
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
    }
}

fn format_expr(expr: &Expr, indent: usize) -> String {
    format_expr_prec(expr, 0, indent)
}

fn format_expr_prec(expr: &Expr, parent_prec: u8, indent: usize) -> String {
    let pad = " ".repeat(indent);
    match expr {
        Expr::Int(v) => format!("{v}"),
        Expr::BigInt { text, .. } => text.clone(),
        Expr::Lambda {
            params,
            ret_ty,
            body,
        } => {
            let ps: Vec<String> = params.iter().map(format_param).collect();
            let ret = ret_ty
                .as_ref()
                .map(|t| format!(" -> {}", t.display_name()))
                .unwrap_or_default();
            let out = if matches!(body.as_ref(), Expr::Block { .. }) {
                format!("fn({}){ret} {}", ps.join(", "), format_expr(body, indent))
            } else {
                format!("fn({}){ret} => {}", ps.join(", "), format_expr(body, indent))
            };
            if parent_prec > 0 {
                format!("({out})")
            } else {
                out
            }
        }
        Expr::Bytes(b) => {
            if b.is_empty() {
                "0x00".to_string() // note: empty bytes in Blue is `""` string literal!
            } else {
                let hx = b
                    .iter()
                    .map(|byte| format!("{byte:02x}"))
                    .collect::<String>();
                if hx.len() < 16 && !hx.starts_with("00") {
                    // Pad leading `00`? Wait: `0x00`.. preserves `HexBytes` only if `len >= 16` or `starts_with("00")`!
                    // Otherwise short non-`00` bytes came from string or hex int; render non-ASCII via hex or string!
                    format_bytes_safely(b)
                } else {
                    format!("0x{hx}")
                }
            }
        }
        Expr::Str(s) => format_string_lit(s),
        Expr::Bool(b) => format!("{b}"),
        Expr::Nil => "nil".to_string(),
        Expr::Ident(name) => name.clone(),
        Expr::Unary { op, expr: inner } => {
            let sym = match op {
                UnaryOp::Neg => "-",
                UnaryOp::Not => "!",
            };
            let s = format_expr_prec(inner, 11, indent);
            let out = format!("{sym}{s}");
            if parent_prec > 11 {
                format!("({out})")
            } else {
                out
            }
        }
        Expr::Binary { op, left, right } => {
            let p = exact_prec(op);
            let l = format_expr_prec(left, p, indent);
            let r = format_expr_prec(right, p + 1, indent);
            let s = format!("{l} {} {r}", binop_symbol(op));
            if p < parent_prec {
                format!("({s})")
            } else {
                s
            }
        }
        Expr::Field { base, field } => {
            let b = format_expr_prec(base, 12, indent);
            format!("{b}.{field}")
        }
        Expr::Index { base, index } => {
            let b = format_expr_prec(base, 12, indent);
            let idx = format_expr(index, indent);
            format!("{b}[{idx}]")
        }
        Expr::Slice { base, start, end } => {
            let b = format_expr_prec(base, 12, indent);
            let st = start
                .as_deref()
                .map(|e| format_expr(e, indent))
                .unwrap_or_default();
            let en = end
                .as_deref()
                .map(|e| format_expr(e, indent))
                .unwrap_or_default();
            format!("{b}[{st}..{en}]")
        }
        Expr::IsType { expr: inner, ty } => {
            let inner_s = format_expr_prec(inner, 10, indent);
            let ty_s = format_inline_single_type(ty);
            let s = format!("{inner_s} is {ty_s}");
            if parent_prec >= 6 {
                format!("({s})")
            } else {
                s
            }
        }
        Expr::Cast { expr: inner, ty } => {
            let inner_s = format_expr_prec(inner, 10, indent);
            let ty_s = format_inline_single_type(ty);
            let s = format!("{inner_s} as {ty_s}");
            if parent_prec >= 10 {
                format!("({s})")
            } else {
                s
            }
        }
        Expr::Call { callee, args } => {
            let rendered: Vec<String> = args.iter().map(|a| format_expr(a, indent + 4)).collect();
            let joined = rendered.join(", ");
            if rendered.len() > 4 || joined.len() > 84 {
                let mut s = format!("{callee}(\n");
                for a in &rendered {
                    s.push_str(&format!("{pad}    {a},\n"));
                }
                s.push_str(&format!("{pad})"));
                s
            } else {
                format!("{callee}({joined})")
            }
        }
        Expr::Invoke { callee, args } => {
            let c = format_expr_prec(callee, 12, indent);
            let rendered: Vec<String> = args
                .iter()
                .map(|item| match item {
                    ListItem::Elem(e) => format_expr(e, indent),
                    ListItem::Spread(e) => format!("...{}", format_expr(e, indent)),
                })
                .collect();
            format!("{c}({})", rendered.join(", "))
        }
        Expr::StructInit { name, fields } => {
            if fields.is_empty() {
                return format!("{name} {{}}");
            }
            let rendered: Vec<String> = fields
                .iter()
                .map(|(k, v)| {
                    let vs = format_expr(v, indent + 4);
                    if k == "__spread_base" {
                        format!("...{vs}")
                    } else if k == "__wildcard_rest" {
                        "..".to_string()
                    } else if vs == *k {
                        k.clone()
                    } else {
                        format!("{k}: {vs}")
                    }
                })
                .collect();
            let joined = rendered.join(", ");
            if rendered.len() > 3 || joined.len() > 76 || joined.contains('\n') {
                let mut s = format!("{name} {{\n");
                for f in &rendered {
                    s.push_str(&format!("{pad}    {f},\n"));
                }
                s.push_str(&format!("{pad}}}"));
                s
            } else {
                format!("{name} {{ {joined} }}")
            }
        }
        Expr::ListLit(items) => {
            if items.is_empty() {
                return "[]".to_string();
            }
            let rendered: Vec<String> = items
                .iter()
                .map(|i| match i {
                    ListItem::Elem(e) => format_expr(e, indent + 4),
                    ListItem::Spread(e) => format!("...{}", format_expr(e, indent + 4)),
                })
                .collect();
            let joined = rendered.join(", ");
            if rendered.len() > 3 || joined.len() > 76 || joined.contains('\n') {
                let mut s = "[\n".to_string();
                for r in &rendered {
                    s.push_str(&format!("{pad}    {r},\n"));
                }
                s.push_str(&format!("{pad}]"));
                s
            } else {
                format!("[{joined}]")
            }
        }
        Expr::Tuple(elems) => {
            if elems.is_empty() {
                "()".to_string()
            } else if elems.len() == 1 {
                format!("({},)", format_expr(&elems[0], indent))
            } else {
                let parts: Vec<String> = elems.iter().map(|e| format_expr(e, indent)).collect();
                format!("({})", parts.join(", "))
            }
        }
        Expr::Block { stmts, expr: tail } => {
            let mut s = "{\n".to_string();
            let mut dummy = CommentCursor::new(&[]);
            format_stmts(stmts, indent + 4, &mut dummy, &mut s);
            s.push_str(&format!(
                "{pad}    {}\n{pad}}}",
                format_expr(tail, indent + 4)
            ));
            s
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let out = format_if_expr_chain(cond, then_expr, else_expr, indent);
            if parent_prec > 0 {
                format!("({out})")
            } else {
                out
            }
        }
        Expr::ForFold {
            item_var,
            list_expr,
            acc_var,
            init_expr,
            body_stmts,
            result_expr,
        } => {
            let mut s = format!(
                "for {item_var} in {} fold {acc_var} = {} {{\n",
                format_expr(list_expr, indent),
                format_expr(init_expr, indent)
            );
            let mut dummy = CommentCursor::new(&[]);
            format_stmts(body_stmts, indent + 4, &mut dummy, &mut s);
            s.push_str(&format!(
                "{pad}    {}\n{pad}}}",
                format_expr(result_expr, indent + 4)
            ));
            if parent_prec > 0 {
                format!("({s})")
            } else {
                s
            }
        }
        Expr::ForMap {
            item_var,
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
        } => {
            let filt = filter_cond
                .as_deref()
                .map(|fc| format!(" if {}", format_expr(fc, indent)))
                .unwrap_or_default();
            let mut s = format!(
                "for {item_var} in {}{filt} {{\n",
                format_expr(list_expr, indent)
            );
            let mut dummy = CommentCursor::new(&[]);
            format_stmts(body_stmts, indent + 4, &mut dummy, &mut s);
            s.push_str(&format!(
                "{pad}    {}\n{pad}}}",
                format_expr(result_expr, indent + 4)
            ));
            if parent_prec > 0 {
                format!("({s})")
            } else {
                s
            }
        }
    }
}

fn format_if_branch_body(branch: &Expr, indent: usize) -> (bool, String) {
    let pad = " ".repeat(indent);
    match branch {
        Expr::Block { stmts, expr: tail } => {
            let mut s = String::new();
            let mut dummy = CommentCursor::new(&[]);
            format_stmts(stmts, indent + 4, &mut dummy, &mut s);
            s.push_str(&format!(
                "{pad}    {}\n{pad}",
                format_expr(tail, indent + 4)
            ));
            (true, s)
        }
        other => {
            let rendered = format_expr(other, indent + 4);
            let multi = rendered.contains('\n');
            (multi, rendered)
        }
    }
}

fn format_if_expr_chain(cond: &Expr, then_expr: &Expr, else_expr: &Expr, indent: usize) -> String {
    let pad = " ".repeat(indent);
    let c = format_expr(cond, indent);
    let (t_block, t_str) = format_if_branch_body(then_expr, indent);

    // Handle `else if ...` cleanly without extra brace nesting!
    if let Expr::IfExpr {
        cond: ec,
        then_expr: et,
        else_expr: ee,
    } = else_expr
    {
        let else_chain = format_if_expr_chain(ec, et, ee, indent);
        let then_part = if matches!(then_expr, Expr::Block { .. }) {
            format!("if {c} {{\n{t_str}}}")
        } else {
            format!("if {c} {{\n{pad}    {t_str}\n{pad}}}")
        };
        return format!("{then_part} else {else_chain}");
    }

    let (e_block, e_str) = format_if_branch_body(else_expr, indent);
    let force_multi = t_block
        || e_block
        || matches!(then_expr, Expr::Block { .. })
        || matches!(else_expr, Expr::Block { .. })
        || t_str.len() + e_str.len() > 64;

    if !force_multi {
        return format!("if {c} {{ {t_str} }} else {{ {e_str} }}");
    }

    let then_part = if matches!(then_expr, Expr::Block { .. }) {
        format!("if {c} {{\n{t_str}}}")
    } else {
        format!("if {c} {{\n{pad}    {t_str}\n{pad}}}")
    };
    let else_part = if matches!(else_expr, Expr::Block { .. }) {
        format!(" else {{\n{e_str}}}")
    } else {
        format!(" else {{\n{pad}    {e_str}\n{pad}}}")
    };
    format!("{then_part}{else_part}")
}

fn format_inline_single_type(ty: &blue_syntax::TypeExpr) -> String {
    match ty {
        blue_syntax::TypeExpr::Union(parts) => {
            if parts.len() == 2
                && matches!(parts[1], blue_syntax::TypeExpr::Nil)
                && !matches!(parts[0], blue_syntax::TypeExpr::Union(_))
            {
                format!("{}?", parts[0].display_name())
            } else {
                format!("({})", ty.display_name())
            }
        }
        other => other.display_name(),
    }
}

fn format_bytes_safely(b: &[u8]) -> String {
    let hx = b
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect::<String>();
    format!("0x{hx}")
}

fn format_string_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

fn strip_spans_module(m: &Module) -> Module {
    use blue_syntax::Span;
    let zero = Span::default();
    let strip_stmts = |stmts: &[Stmt]| -> Vec<Stmt> { strip_spans_stmts(stmts) };
    Module {
        is_total: m.is_total,
        is_pqc_strict: m.is_pqc_strict,
        imports: m.imports.clone(),
        items: m
            .items
            .iter()
            .map(|it| match it {
                Item::Const(c) => Item::Const(ConstDecl {
                    span: zero,
                    value: strip_spans_expr(&c.value),
                    ..c.clone()
                }),
                Item::Struct(s) => Item::Struct(StructDecl {
                    span: zero,
                    fields: s
                        .fields
                        .iter()
                        .map(|f| blue_syntax::StructField {
                            fixed_value: f.fixed_value.as_ref().map(strip_spans_expr),
                            ghost_invariant: f.ghost_invariant.as_ref().map(strip_spans_expr),
                            ..f.clone()
                        })
                        .collect(),
                    ..s.clone()
                }),
                Item::TypeAlias(t) => Item::TypeAlias(TypeAliasDecl {
                    span: zero,
                    ..t.clone()
                }),
                Item::Verify(v) => Item::Verify(VerifyDecl {
                    span: zero,
                    body: v
                        .body
                        .iter()
                        .map(|vs| match vs {
                            VerifyStmt::Assume(e) => VerifyStmt::Assume(strip_spans_expr(e)),
                            VerifyStmt::Assert(e) => VerifyStmt::Assert(strip_spans_expr(e)),
                            VerifyStmt::Let { name, value } => VerifyStmt::Let {
                                name: name.clone(),
                                value: strip_spans_expr(value),
                            },
                        })
                        .collect(),
                    ..v.clone()
                }),
                Item::Test(t) => Item::Test(TestDecl {
                    span: zero,
                    body: strip_stmts(&t.body),
                    ..t.clone()
                }),
                Item::Fn(f) => Item::Fn(FnDecl {
                    span: zero,
                    requires: f.requires.iter().map(strip_spans_expr).collect(),
                    ensures: f.ensures.iter().map(strip_spans_expr).collect(),
                    decreases: f.decreases.as_ref().map(strip_spans_expr),
                    body: strip_stmts(&f.body),
                    ..f.clone()
                }),
            })
            .collect(),
    }
}

fn strip_spans_stmts(stmts: &[Stmt]) -> Vec<Stmt> {
    let zero = blue_syntax::Span::default();
    stmts
        .iter()
        .map(|s| match s {
            Stmt::Let {
                name, ty, value, ..
            } => Stmt::Let {
                name: name.clone(),
                ty: ty.clone(),
                value: strip_spans_expr(value),
                span: zero,
            },
            Stmt::LetStructDestructure {
                struct_name,
                bindings,
                allow_omitted,
                value,
                ..
            } => Stmt::LetStructDestructure {
                struct_name: struct_name.clone(),
                bindings: bindings.clone(),
                allow_omitted: *allow_omitted,
                value: strip_spans_expr(value),
                span: zero,
            },
            Stmt::Prove { expr, .. } => Stmt::Prove {
                expr: strip_spans_expr(expr),
                span: zero,
            },
            Stmt::Emit { condition, .. } => Stmt::Emit {
                condition: strip_spans_expr(condition),
                span: zero,
            },
            Stmt::Consume {
                token,
                action,
                args,
                ..
            } => Stmt::Consume {
                token: token.clone(),
                action: action.clone(),
                args: args.iter().map(strip_spans_expr).collect(),
                span: zero,
            },
            Stmt::Assert { cond, fail_tag, .. } => Stmt::Assert {
                cond: strip_spans_expr(cond),
                fail_tag: fail_tag.clone(),
                span: zero,
            },
            Stmt::Fail { tag, .. } => Stmt::Fail {
                tag: tag.clone(),
                span: zero,
            },
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => Stmt::If {
                cond: strip_spans_expr(cond),
                then_branch: strip_spans_stmts(then_branch),
                else_branch: else_branch.as_ref().map(|b| strip_spans_stmts(b)),
                span: zero,
            },
            Stmt::Return { value, .. } => Stmt::Return {
                value: value.as_ref().map(strip_spans_expr),
                span: zero,
            },
            Stmt::Expr(e) => Stmt::Expr(strip_spans_expr(e)),
        })
        .collect()
}

fn strip_spans_expr(e: &Expr) -> Expr {
    match e {
        Expr::Unary { op, expr: i } => Expr::Unary {
            op: *op,
            expr: Box::new(strip_spans_expr(i)),
        },
        Expr::Binary { op, left, right } => Expr::Binary {
            op: *op,
            left: Box::new(strip_spans_expr(left)),
            right: Box::new(strip_spans_expr(right)),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(strip_spans_expr(base)),
            field: field.clone(),
        },
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(strip_spans_expr(base)),
            index: Box::new(strip_spans_expr(index)),
        },
        Expr::Slice { base, start, end } => Expr::Slice {
            base: Box::new(strip_spans_expr(base)),
            start: start.as_deref().map(|s| Box::new(strip_spans_expr(s))),
            end: end.as_deref().map(|en| Box::new(strip_spans_expr(en))),
        },
        Expr::IsType { expr: i, ty } => Expr::IsType {
            expr: Box::new(strip_spans_expr(i)),
            ty: ty.clone(),
        },
        Expr::Cast { expr: i, ty } => Expr::Cast {
            expr: Box::new(strip_spans_expr(i)),
            ty: ty.clone(),
        },
        Expr::Call { callee, args } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(strip_spans_expr).collect(),
        },
        Expr::Invoke { callee, args } => Expr::Invoke {
            callee: Box::new(strip_spans_expr(callee)),
            args: args
                .iter()
                .map(|li| match li {
                    ListItem::Elem(x) => ListItem::Elem(strip_spans_expr(x)),
                    ListItem::Spread(x) => ListItem::Spread(strip_spans_expr(x)),
                })
                .collect(),
        },
        Expr::StructInit { name, fields } => Expr::StructInit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), strip_spans_expr(v)))
                .collect(),
        },
        Expr::ListLit(items) => Expr::ListLit(
            items
                .iter()
                .map(|li| match li {
                    ListItem::Elem(x) => ListItem::Elem(strip_spans_expr(x)),
                    ListItem::Spread(x) => ListItem::Spread(strip_spans_expr(x)),
                })
                .collect(),
        ),
        Expr::Tuple(elems) => Expr::Tuple(elems.iter().map(strip_spans_expr).collect()),
        Expr::Block { stmts, expr: tail } => Expr::Block {
            stmts: strip_spans_stmts(stmts),
            expr: Box::new(strip_spans_expr(tail)),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(strip_spans_expr(cond)),
            then_expr: Box::new(strip_spans_expr(then_expr)),
            else_expr: Box::new(strip_spans_expr(else_expr)),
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
            list_expr: Box::new(strip_spans_expr(list_expr)),
            acc_var: acc_var.clone(),
            init_expr: Box::new(strip_spans_expr(init_expr)),
            body_stmts: strip_spans_stmts(body_stmts),
            result_expr: Box::new(strip_spans_expr(result_expr)),
        },
        Expr::ForMap {
            item_var,
            list_expr,
            filter_cond,
            body_stmts,
            result_expr,
        } => Expr::ForMap {
            item_var: item_var.clone(),
            list_expr: Box::new(strip_spans_expr(list_expr)),
            filter_cond: filter_cond
                .as_deref()
                .map(|f| Box::new(strip_spans_expr(f))),
            body_stmts: strip_spans_stmts(body_stmts),
            result_expr: Box::new(strip_spans_expr(result_expr)),
        },
        Expr::Lambda {
            params,
            ret_ty,
            body,
        } => Expr::Lambda {
            params: params.clone(),
            ret_ty: ret_ty.clone(),
            body: Box::new(strip_spans_expr(body)),
        },
        other => other.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_formatter_is_idempotent_and_preserves_comments() {
        let raw = "// Header comment\nimport dao_lib::*;\n#[puzzle]\nexport fn demo(#[curried] owner:Bytes32,amt:Int) needs {Ledger.CreateCoin} fails {BadAmt} {\n// inner guard\nassert amt>0,BadAmt;\nemit CreateCoin{puzzle_hash:owner,amount:amt,memos:nil};\n}\n";
        let formatted1 = format_source(raw).expect("format pass 1");
        assert!(formatted1.contains("// Header comment"));
        assert!(formatted1.contains("// inner guard"));
        let formatted2 = format_source(&formatted1).expect("format pass 2");
        assert_eq!(formatted1, formatted2, "formatter must be 100% idempotent");
    }

    #[test]
    fn test_formatter_roundtrips_v014_contracts_ghost_prove_spec_and_total() {
        let raw = r#"#![total]

export struct OddAmount {
    val: Int,
    ghost odd: { val % 2 == 1 },
}

spec fn is_positive_odd(x: Int) -> Bool {
    return x > 0 && x % 2 == 1;
}

#[total]
fn sum_down(n: Int) -> Int
  requires { n >= 0 }
  ensures { result >= 0 }
  decreases { n } {
    if n == 0 {
        return 0;
    }
    return n + sum_down(n - 1);
}

#[puzzle]
#[max_cost(15000000)]
export fn pay_odd(#[curried] owner_ph: Bytes32, amt: OddAmount)
  needs { Ledger.CreateCoin }
  requires { amt.val > 0 }
  ensures {
    emitted.count(CreateCoin) == 1;
    emitted.created_mojos == amt.val;
    emitted.has(CreateCoin { puzzle_hash: owner_ph, amount: amt.val, .. });
  } {
    let OddAmount { val: v } = amt;
    prove! { is_positive_odd(v) };
    emit CreateCoin { puzzle_hash: owner_ph, amount: v, memos: nil };
}
"#;
        let f1 = format_source(raw).expect("format pass 1");
        let f2 = format_source(&f1).expect("format pass 2");
        assert_eq!(f1, f2, "v0.14 contract syntax must round-trip idempotently");
    }
}
