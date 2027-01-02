//! Recursive-Descent & Pratt Expression Parser for Blue.

use crate::ast::*;
use crate::lexer::{tokenize, Token, TokenKind};

const MAX_PARSE_DEPTH: usize = 48;

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
}

impl Parser {
    pub fn parse_source(src: &str) -> Result<Module, String> {
        let tokens = tokenize(src)?;
        let mut p = Self {
            tokens,
            pos: 0,
            depth: 0,
        };
        p.parse_module()
    }

    fn peek(&self) -> &TokenKind {
        &self.tokens[self.pos].kind
    }

    fn peek_n(&self, offset: usize) -> &TokenKind {
        let idx = (self.pos + offset).min(self.tokens.len() - 1);
        &self.tokens[idx].kind
    }

    fn span(&self) -> Span {
        self.tokens[self.pos].span
    }

    fn advance(&mut self) -> Token {
        let tok = self.tokens[self.pos].clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn eat(&mut self, expected: &TokenKind) -> bool {
        if self.peek() == expected {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: &TokenKind) -> Result<Span, String> {
        let tok = self.advance();
        if &tok.kind == expected {
            Ok(tok.span)
        } else {
            Err(format!(
                "expected {expected:?}, found {:?} at {}:{}",
                tok.kind, tok.span.line, tok.span.col
            ))
        }
    }

    fn expect_closing_gt(&mut self) -> Result<Span, String> {
        let span = self.span();
        match self.peek() {
            TokenKind::Gt => {
                self.advance();
                Ok(span)
            }
            TokenKind::GtGt => {
                self.tokens[self.pos].kind = TokenKind::Gt;
                Ok(span)
            }
            TokenKind::GtGtGt => {
                self.tokens[self.pos].kind = TokenKind::GtGt;
                Ok(span)
            }
            _ => self.expect(&TokenKind::Gt),
        }
    }

    fn expect_ident(&mut self) -> Result<String, String> {
        let tok = self.advance();
        match tok.kind {
            TokenKind::Ident(s) => Ok(s),
            other => Err(format!(
                "expected identifier, found {other:?} at {}:{}",
                tok.span.line, tok.span.col
            )),
        }
    }

    fn parse_module(&mut self) -> Result<Module, String> {
        let mut is_total = false;
        let mut is_pqc_strict = false;
        let mut imports = Vec::new();
        let mut items = Vec::new();

        while self.eat(&TokenKind::HashBangBracket) {
            let span = self.span();
            let attr = self.expect_ident()?;
            match attr.as_str() {
                "total" => is_total = true,
                "pqc_strict" => is_pqc_strict = true,
                other => {
                    return Err(format!(
                        "unknown inner module attribute `#![{other}]` at {}:{}",
                        span.line, span.col
                    ));
                }
            }
            self.expect(&TokenKind::RBracket)?;
        }

        while self.peek() != &TokenKind::Eof {
            if self.eat(&TokenKind::Import) {
                let mut path = String::new();
                while self.peek() != &TokenKind::Semi && self.peek() != &TokenKind::Eof {
                    let tok = self.advance();
                    match tok.kind {
                        TokenKind::Ident(s) => path.push_str(&s),
                        TokenKind::ColonColon => path.push_str("::"),
                        TokenKind::Star => path.push('*'),
                        TokenKind::Dot => path.push('.'),
                        TokenKind::LBrace => path.push('{'),
                        TokenKind::RBrace => path.push('}'),
                        TokenKind::Comma => path.push(','),
                        _ => {}
                    }
                }
                self.expect(&TokenKind::Semi)?;
                imports.push(path);
                continue;
            }
            items.push(self.parse_item()?);
        }

        Ok(Module {
            is_total,
            is_pqc_strict,
            imports,
            items,
        })
    }

    fn parse_item(&mut self) -> Result<Item, String> {
        let start_span = self.span();
        let mut is_puzzle = false;
        let mut is_total = false;
        let mut is_partial = false;
        let mut abi = PuzzleAbi::ChiaStandard;
        let mut max_cost: Option<u64> = None;
        let mut should_fail = false;

        // Parse attributes `#[puzzle]`, `#[total]`, `#[partial]`, `#[abi(...)]`, `#[max_cost(N)]`, `#[should_fail]`
        while self.eat(&TokenKind::HashBracket) {
            let attr_name = self.expect_ident()?;
            match attr_name.as_str() {
                "puzzle" => is_puzzle = true,
                "total" => is_total = true,
                "partial" => is_partial = true,
                "should_fail" => should_fail = true,
                "max_cost" => {
                    self.expect(&TokenKind::LParen)?;
                    let tok = self.advance();
                    match tok.kind {
                        TokenKind::IntLit(v) if v >= 0 => max_cost = Some(v as u64),
                        other => {
                            return Err(format!(
                                "expected non-negative integer in #[max_cost(...)], found {other:?} at {}:{}",
                                tok.span.line, tok.span.col
                            ));
                        }
                    }
                    self.expect(&TokenKind::RParen)?;
                }
                "abi" => {
                    self.expect(&TokenKind::LParen)?;
                    let mode = self.expect_ident()?;
                    abi = match mode.as_str() {
                        "packed" | "packed_huffman" => PuzzleAbi::PackedHuffman,
                        "chia_standard" => PuzzleAbi::ChiaStandard,
                        other => {
                            return Err(format!(
                                "unknown #[abi({other})] at {}:{}",
                                start_span.line, start_span.col
                            ));
                        }
                    };
                    self.expect(&TokenKind::RParen)?;
                }
                _ => {
                    while self.peek() != &TokenKind::RBracket && self.peek() != &TokenKind::Eof {
                        self.advance();
                    }
                }
            }
            self.expect(&TokenKind::RBracket)?;
        }

        let exported = self.eat(&TokenKind::Export);
        let is_inline = self.eat(&TokenKind::Inline);
        let is_linear = self.eat(&TokenKind::Linear);
        let is_spec = matches!(self.peek(), TokenKind::Ident(w) if w == "spec")
            && self.peek_n(1) == &TokenKind::Fn;
        if is_spec {
            self.advance();
        }

        match self.peek() {
            TokenKind::Const => {
                self.advance();
                let name = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let ty = self.parse_type()?;
                self.expect(&TokenKind::Eq)?;
                let value = self.parse_expr(0)?;
                self.expect(&TokenKind::Semi)?;
                Ok(Item::Const(ConstDecl {
                    exported,
                    is_inline,
                    name,
                    ty,
                    value,
                    span: start_span,
                }))
            }
            TokenKind::Struct => {
                self.advance();
                let name = self.expect_ident()?;
                self.expect(&TokenKind::LBrace)?;
                let mut fields = Vec::new();
                while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
                    let is_ghost = matches!(self.peek(), TokenKind::Ident(w) if w == "ghost")
                        && matches!(self.peek_n(1), TokenKind::Ident(_));
                    if is_ghost {
                        self.advance(); // eat `ghost`
                        let fname = self.expect_ident()?;
                        self.expect(&TokenKind::Colon)?;
                        let inv_expr = if self.eat(&TokenKind::LBrace) {
                            let e = self.parse_expr(0)?;
                            let _ = self.eat(&TokenKind::Semi);
                            self.expect(&TokenKind::RBrace)?;
                            e
                        } else {
                            let _ = self.parse_type()?;
                            self.expect(&TokenKind::Eq)?;
                            self.parse_expr(0)?
                        };
                        fields.push(StructField {
                            name: fname,
                            ty: None,
                            fixed_value: None,
                            is_rest_spread: false,
                            is_ghost: true,
                            ghost_invariant: Some(inv_expr),
                        });
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                        continue;
                    }

                    let is_rest_spread = self.eat(&TokenKind::DotDotDot);
                    let fname = self.expect_ident()?;
                    let ty = if self.eat(&TokenKind::Colon) {
                        Some(self.parse_type()?)
                    } else {
                        None
                    };
                    let fixed_value = if self.eat(&TokenKind::Eq) {
                        Some(self.parse_expr(0)?)
                    } else {
                        None
                    };
                    fields.push(StructField {
                        name: fname,
                        ty,
                        fixed_value,
                        is_rest_spread,
                        is_ghost: false,
                        ghost_invariant: None,
                    });
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RBrace)?;
                Ok(Item::Struct(StructDecl {
                    exported,
                    is_linear,
                    name,
                    fields,
                    span: start_span,
                }))
            }
            TokenKind::Type => {
                self.advance();
                let name = self.expect_ident()?;
                self.expect(&TokenKind::Eq)?;
                let target = self.parse_type()?;
                self.expect(&TokenKind::Semi)?;
                Ok(Item::TypeAlias(TypeAliasDecl {
                    exported,
                    name,
                    target,
                    span: start_span,
                }))
            }
            TokenKind::Verify => {
                self.advance();
                let name = self.expect_ident()?;
                let params = self.parse_params()?;
                self.expect(&TokenKind::LBrace)?;
                let mut body = Vec::new();
                while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
                    if self.eat(&TokenKind::Assume) {
                        let e = self.parse_expr(0)?;
                        self.expect(&TokenKind::Semi)?;
                        body.push(VerifyStmt::Assume(e));
                    } else if self.eat(&TokenKind::Assert) {
                        let e = self.parse_expr(0)?;
                        self.expect(&TokenKind::Semi)?;
                        body.push(VerifyStmt::Assert(e));
                    } else if self.eat(&TokenKind::Let) {
                        let vname = self.expect_ident()?;
                        if self.eat(&TokenKind::Colon) {
                            let _ = self.parse_type()?;
                        }
                        self.expect(&TokenKind::Eq)?;
                        let val = self.parse_expr(0)?;
                        self.expect(&TokenKind::Semi)?;
                        body.push(VerifyStmt::Let {
                            name: vname,
                            value: val,
                        });
                    } else {
                        return Err(format!(
                            "unexpected token {:?} inside verify block at {}:{}",
                            self.peek(),
                            self.span().line,
                            self.span().col
                        ));
                    }
                }
                self.expect(&TokenKind::RBrace)?;
                Ok(Item::Verify(VerifyDecl {
                    name,
                    params,
                    body,
                    span: start_span,
                }))
            }
            TokenKind::Test => {
                self.advance();
                self.eat(&TokenKind::Fn);
                let name = self.expect_ident()?;
                if self.eat(&TokenKind::LParen) {
                    self.expect(&TokenKind::RParen)?;
                }
                if self.eat(&TokenKind::Arrow) {
                    let _ = self.parse_type()?;
                }
                let body = self.parse_block()?;
                Ok(Item::Test(TestDecl {
                    name,
                    should_fail,
                    max_cost,
                    body,
                    span: start_span,
                }))
            }
            TokenKind::Fn => {
                self.advance();
                let name = self.expect_ident()?;
                let (params, mut body_prefix) = self.parse_params_with_destructuring()?;
                let ret_ty = if self.eat(&TokenKind::Arrow) {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                // Parse header clauses in any order: `needs`, `fails`, `requires`, `ensures`, `decreases`
                let mut needs = Vec::new();
                let mut fails = Vec::new();
                let mut requires = Vec::new();
                let mut ensures = Vec::new();
                let mut decreases = None;
                loop {
                    if self.eat(&TokenKind::Needs) {
                        needs.extend(self.parse_capability_set()?);
                    } else if self.eat(&TokenKind::Fails) {
                        fails.extend(self.parse_capability_set()?);
                    } else if matches!(self.peek(), TokenKind::Ident(w) if w == "requires")
                        && self.peek_n(1) == &TokenKind::LBrace
                    {
                        self.advance();
                        requires.extend(self.parse_contract_expr_list()?);
                    } else if matches!(self.peek(), TokenKind::Ident(w) if w == "ensures")
                        && self.peek_n(1) == &TokenKind::LBrace
                    {
                        self.advance();
                        ensures.extend(self.parse_contract_expr_list()?);
                    } else if matches!(self.peek(), TokenKind::Ident(w) if w == "decreases")
                        && self.peek_n(1) == &TokenKind::LBrace
                    {
                        self.advance();
                        self.expect(&TokenKind::LBrace)?;
                        let measure = self.parse_expr(0)?;
                        let _ = self.eat(&TokenKind::Semi) || self.eat(&TokenKind::Comma);
                        self.expect(&TokenKind::RBrace)?;
                        decreases = Some(measure);
                    } else {
                        break;
                    }
                }

                // Treat `fn main` or `export fn main` as `#[puzzle]` automatically if not already marked (unless `spec fn`)
                let effective_puzzle = !is_spec && (is_puzzle || name == "main");
                let parsed_body = self.parse_block()?;
                body_prefix.extend(parsed_body);
                let body = body_prefix;
                Ok(Item::Fn(FnDecl {
                    exported,
                    is_inline,
                    is_puzzle: effective_puzzle,
                    is_spec,
                    is_total,
                    is_partial,
                    abi,
                    name,
                    params,
                    ret_ty,
                    needs,
                    fails,
                    requires,
                    ensures,
                    decreases,
                    max_cost,
                    body,
                    span: start_span,
                }))
            }
            other => Err(format!(
                "unexpected item token {other:?} at {}:{}",
                start_span.line, start_span.col
            )),
        }
    }

    fn parse_capability_set(&mut self) -> Result<Vec<String>, String> {
        self.expect(&TokenKind::LBrace)?;
        let mut caps = Vec::new();
        while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
            let mut cap = self.expect_ident()?;
            while self.eat(&TokenKind::Dot) || self.eat(&TokenKind::ColonColon) {
                cap.push('.');
                cap.push_str(&self.expect_ident()?);
            }
            caps.push(cap);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(caps)
    }

    fn parse_contract_expr_list(&mut self) -> Result<Vec<Expr>, String> {
        self.expect(&TokenKind::LBrace)?;
        let mut clauses = Vec::new();
        while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
            clauses.push(self.parse_expr(0)?);
            if !(self.eat(&TokenKind::Semi) || self.eat(&TokenKind::Comma)) {
                break;
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(clauses)
    }

    fn parse_params(&mut self) -> Result<Vec<Param>, String> {
        Ok(self.parse_params_with_destructuring()?.0)
    }

    fn parse_params_with_destructuring(&mut self) -> Result<(Vec<Param>, Vec<Stmt>), String> {
        self.expect(&TokenKind::LParen)?;
        let mut params = Vec::new();
        let mut prefix_stmts = Vec::new();
        let mut destruct_idx = 0usize;
        while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
            let span = self.span();
            let mut is_curried = false;
            if self.eat(&TokenKind::HashBracket) {
                let attr = self.expect_ident()?;
                if attr == "curried" {
                    is_curried = true;
                }
                self.expect(&TokenKind::RBracket)?;
            }
            let is_rest_spread = self.eat(&TokenKind::DotDotDot);
            if self.eat(&TokenKind::LBrace) {
                let mut fields = Vec::new();
                while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
                    fields.push(self.expect_ident()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RBrace)?;
                self.expect(&TokenKind::Colon)?;
                let ty = self.parse_type()?;
                let synth_name = format!("__param_{destruct_idx}");
                destruct_idx += 1;
                for f in fields {
                    prefix_stmts.push(Stmt::Let {
                        name: f.clone(),
                        ty: None,
                        value: Expr::Field {
                            base: Box::new(Expr::Ident(synth_name.clone())),
                            field: f,
                        },
                        span,
                    });
                }
                params.push(Param {
                    is_curried,
                    is_rest_spread,
                    name: synth_name,
                    ty,
                });
            } else {
                let name = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let ty = self.parse_type()?;
                params.push(Param {
                    is_curried,
                    is_rest_spread,
                    name,
                    ty,
                });
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen)?;
        Ok((params, prefix_stmts))
    }

    fn parse_type(&mut self) -> Result<TypeExpr, String> {
        let first = self.parse_single_type()?;
        if self.peek() == &TokenKind::Pipe {
            let mut parts = vec![first];
            while self.eat(&TokenKind::Pipe) {
                parts.push(self.parse_single_type()?);
            }
            Ok(TypeExpr::Union(parts))
        } else {
            Ok(first)
        }
    }

    fn parse_single_type(&mut self) -> Result<TypeExpr, String> {
        self.depth += 1;
        if self.depth > MAX_PARSE_DEPTH {
            self.depth -= 1;
            let sp = self.span();
            return Err(format!(
                "maximum type nesting depth ({MAX_PARSE_DEPTH}) exceeded at {}:{}",
                sp.line, sp.col
            ));
        }
        let res = self.parse_single_type_inner();
        self.depth -= 1;
        res
    }

    fn parse_single_type_inner(&mut self) -> Result<TypeExpr, String> {
        let mut base = if self.eat(&TokenKind::Nil) {
            TypeExpr::Nil
        } else if self.eat(&TokenKind::Fn) {
            let params = self.parse_params()?;
            let ret = if self.eat(&TokenKind::Arrow) {
                self.parse_single_type()?
            } else {
                TypeExpr::Named("Any".into())
            };
            TypeExpr::Fn {
                params,
                ret: Box::new(ret),
            }
        } else if self.eat(&TokenKind::LParen) {
            if self.eat(&TokenKind::RParen) {
                TypeExpr::Unit
            } else {
                let mut elems = vec![self.parse_type()?];
                while self.eat(&TokenKind::Comma) {
                    if self.peek() == &TokenKind::RParen {
                        break;
                    }
                    elems.push(self.parse_type()?);
                }
                self.expect(&TokenKind::RParen)?;
                if elems.len() == 1 {
                    elems.into_iter().next().unwrap()
                } else {
                    TypeExpr::Tuple(elems)
                }
            }
        } else {
            let name = self.expect_ident()?;
            if name == "List" && self.eat(&TokenKind::Lt) {
                let inner = self.parse_type()?;
                self.expect_closing_gt()?;
                TypeExpr::List(Box::new(inner))
            } else {
                TypeExpr::Named(name)
            }
        };
        // Optional sugar `T?` => `T | nil`
        if self.eat(&TokenKind::Question) {
            base = TypeExpr::Union(vec![base, TypeExpr::Nil]);
        }
        Ok(base)
    }

    fn parse_block_expr(&mut self) -> Result<Expr, String> {
        let all_stmts = self.parse_block()?;
        Ok(Self::stmts_to_block_expr(all_stmts))
    }

    fn stmts_to_block_expr(mut all_stmts: Vec<Stmt>) -> Expr {
        let tail = match all_stmts.pop() {
            Some(Stmt::Expr(e)) | Some(Stmt::Return { value: Some(e), .. }) => e,
            Some(Stmt::If {
                cond,
                then_branch,
                else_branch: Some(eb),
                ..
            }) => Expr::IfExpr {
                cond: Box::new(cond),
                then_expr: Box::new(Self::stmts_to_block_expr(then_branch)),
                else_expr: Box::new(Self::stmts_to_block_expr(eb)),
            },
            other => {
                if let Some(s) = other {
                    all_stmts.push(s);
                }
                Expr::Nil
            }
        };
        if all_stmts.is_empty() {
            tail
        } else {
            Expr::Block {
                stmts: all_stmts,
                expr: Box::new(tail),
            }
        }
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, String> {
        self.depth += 1;
        if self.depth > MAX_PARSE_DEPTH {
            self.depth -= 1;
            let sp = self.span();
            return Err(format!(
                "maximum block nesting depth ({MAX_PARSE_DEPTH}) exceeded at {}:{}",
                sp.line, sp.col
            ));
        }
        let res = self.parse_block_inner();
        self.depth -= 1;
        res
    }

    fn parse_block_inner(&mut self) -> Result<Vec<Stmt>, String> {
        self.expect(&TokenKind::LBrace)?;
        let mut stmts = Vec::new();
        while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
            if self.peek() == &TokenKind::Inline && self.peek_n(1) == &TokenKind::Let {
                self.advance();
            }
            // Desugar tuple destructuring `let (a, b): (T1, T2) = expr;` directly into clean projections!
            if self.peek() == &TokenKind::Let && self.peek_n(1) == &TokenKind::LParen {
                let span = self.span();
                self.advance(); // `let`
                self.advance(); // `(`
                let mut names = Vec::new();
                while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                    names.push(self.expect_ident()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen)?;
                let tup_tys = if self.eat(&TokenKind::Colon) {
                    match self.parse_type()? {
                        TypeExpr::Tuple(ts) => Some(ts),
                        _ => None,
                    }
                } else {
                    None
                };
                self.expect(&TokenKind::Eq)?;
                let value = self.parse_expr(0)?;
                self.expect(&TokenKind::Semi)?;

                let tmp_name = format!("__tup_{}_{}", span.line, span.col);
                stmts.push(Stmt::Let {
                    name: tmp_name.clone(),
                    ty: None,
                    value,
                    span,
                });
                let n = names.len();
                for (idx, vname) in names.into_iter().enumerate() {
                    let mut proj = Expr::Ident(tmp_name.clone());
                    for _ in 0..idx {
                        proj = Expr::Field {
                            base: Box::new(proj),
                            field: "rest".into(),
                        };
                    }
                    if idx + 1 < n {
                        proj = Expr::Field {
                            base: Box::new(proj),
                            field: "first".into(),
                        };
                    }
                    let elem_ty = tup_tys.as_ref().and_then(|ts| ts.get(idx).cloned());
                    stmts.push(Stmt::Let {
                        name: vname,
                        ty: elem_ty,
                        value: proj,
                        span,
                    });
                }
                continue;
            }
            stmts.push(self.parse_stmt()?);
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> Result<Stmt, String> {
        let span = self.span();
        match self.peek() {
            TokenKind::Let => {
                self.advance();
                if matches!(self.peek(), TokenKind::Ident(s) if s.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
                    && self.peek_n(1) == &TokenKind::LBrace
                {
                    let struct_name = self.expect_ident()?;
                    self.expect(&TokenKind::LBrace)?;
                    let mut bindings = Vec::new();
                    let mut allow_omitted = false;
                    while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
                        if self.eat(&TokenKind::DotDot) || self.eat(&TokenKind::DotDotDot) {
                            allow_omitted = true;
                            let _ = self.eat(&TokenKind::Comma);
                            break;
                        }
                        let field = self.expect_ident()?;
                        let alias = if self.eat(&TokenKind::Colon) {
                            self.expect_ident()?
                        } else {
                            field.clone()
                        };
                        bindings.push((field, alias));
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RBrace)?;
                    if self.eat(&TokenKind::Colon) {
                        let _ = self.parse_type()?;
                    }
                    self.expect(&TokenKind::Eq)?;
                    let value = self.parse_expr(0)?;
                    self.expect(&TokenKind::Semi)?;
                    return Ok(Stmt::LetStructDestructure {
                        struct_name,
                        bindings,
                        allow_omitted,
                        value,
                        span,
                    });
                }
                let name = self.expect_ident()?;
                let ty = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                self.expect(&TokenKind::Eq)?;
                let value = self.parse_expr(0)?;
                self.expect(&TokenKind::Semi)?;
                Ok(Stmt::Let {
                    name,
                    ty,
                    value,
                    span,
                })
            }
            TokenKind::Ident(w)
                if w == "prove"
                    && ((self.peek_n(1) == &TokenKind::Bang
                        && self.peek_n(2) == &TokenKind::LBrace)
                        || self.peek_n(1) == &TokenKind::LBrace) =>
            {
                self.advance(); // eat `prove`
                let _ = self.eat(&TokenKind::Bang);
                self.expect(&TokenKind::LBrace)?;
                let expr = self.parse_expr(0)?;
                let _ = self.eat(&TokenKind::Semi);
                self.expect(&TokenKind::RBrace)?;
                let _ = self.eat(&TokenKind::Semi);
                Ok(Stmt::Prove { expr, span })
            }
            TokenKind::Emit => {
                self.advance();
                let condition = self.parse_expr(0)?;
                self.expect(&TokenKind::Semi)?;
                Ok(Stmt::Emit { condition, span })
            }
            TokenKind::Consume => {
                self.advance();
                self.expect(&TokenKind::LParen)?;
                let token = self.expect_ident()?;
                self.expect(&TokenKind::Comma)?;
                let action = self.expect_ident()?;
                let mut args = Vec::new();
                while self.eat(&TokenKind::Comma) {
                    if self.peek() == &TokenKind::RParen {
                        break;
                    }
                    args.push(self.parse_expr(0)?);
                }
                self.expect(&TokenKind::RParen)?;
                self.expect(&TokenKind::Semi)?;
                Ok(Stmt::Consume {
                    token,
                    action,
                    args,
                    span,
                })
            }
            TokenKind::Assert => {
                self.advance();
                let cond = self.parse_expr(0)?;
                let fail_tag = if self.eat(&TokenKind::Comma) {
                    if matches!(self.peek(), TokenKind::Ident(_) | TokenKind::StrLit(_))
                        && self.peek_n(1) == &TokenKind::Semi
                    {
                        match self.advance().kind {
                            TokenKind::Ident(tag) | TokenKind::StrLit(tag) => Some(tag),
                            _ => None,
                        }
                    } else {
                        let msg_expr = self.parse_expr(0)?;
                        Some(extract_fail_msg_from_expr(&msg_expr))
                    }
                } else {
                    None
                };
                self.expect(&TokenKind::Semi)?;
                Ok(Stmt::Assert {
                    cond,
                    fail_tag,
                    span,
                })
            }
            TokenKind::Fail | TokenKind::Raise => {
                self.advance();
                let tag = match self.advance().kind {
                    TokenKind::Ident(t) | TokenKind::StrLit(t) => t,
                    _ => "GenericFailure".to_string(),
                };
                self.expect(&TokenKind::Semi)?;
                Ok(Stmt::Fail { tag, span })
            }
            TokenKind::If => {
                self.advance();
                let cond = self.parse_expr_no_struct()?;
                let then_branch = self.parse_block()?;
                let else_branch = if self.eat(&TokenKind::Else) {
                    if self.peek() == &TokenKind::If {
                        Some(vec![self.parse_stmt()?])
                    } else {
                        Some(self.parse_block()?)
                    }
                } else {
                    None
                };
                Ok(Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                    span,
                })
            }
            TokenKind::Return => {
                self.advance();
                if self.eat(&TokenKind::Semi) {
                    Ok(Stmt::Return { value: None, span })
                } else {
                    let v = self.parse_expr(0)?;
                    self.expect(&TokenKind::Semi)?;
                    Ok(Stmt::Return {
                        value: Some(v),
                        span,
                    })
                }
            }
            _ => {
                let expr = self.parse_expr(0)?;
                let _ = self.eat(&TokenKind::Semi);
                Ok(Stmt::Expr(expr))
            }
        }
    }

    fn parse_expr_no_struct(&mut self) -> Result<Expr, String> {
        self.parse_expr_inner(0, false)
    }

    fn parse_expr(&mut self, min_bp: u8) -> Result<Expr, String> {
        self.parse_expr_inner(min_bp, true)
    }

    fn parse_expr_inner(&mut self, min_bp: u8, allow_struct_lit: bool) -> Result<Expr, String> {
        self.depth += 1;
        if self.depth > MAX_PARSE_DEPTH {
            self.depth -= 1;
            let sp = self.span();
            return Err(format!(
                "maximum expression nesting depth ({MAX_PARSE_DEPTH}) exceeded at {}:{}",
                sp.line, sp.col
            ));
        }
        let res = self.parse_expr_pratt(min_bp, allow_struct_lit);
        self.depth -= 1;
        res
    }

    fn parse_expr_pratt(&mut self, min_bp: u8, allow_struct_lit: bool) -> Result<Expr, String> {
        let mut lhs = self.parse_prefix(allow_struct_lit)?;

        loop {
            // Postfix `.field`
            if self.peek() == &TokenKind::Dot {
                self.advance();
                let field = self.expect_ident()?;
                lhs = Expr::Field {
                    base: Box::new(lhs),
                    field,
                };
                continue;
            }
            // Postfix byte indexing `s[i]` or slicing `s[a..b]`, `s[..b]`, `s[a..]`
            if self.peek() == &TokenKind::LBracket {
                self.advance();
                if self.eat(&TokenKind::DotDot) {
                    let end = if self.peek() != &TokenKind::RBracket {
                        Some(Box::new(self.parse_expr(0)?))
                    } else {
                        None
                    };
                    self.expect(&TokenKind::RBracket)?;
                    lhs = Expr::Slice {
                        base: Box::new(lhs),
                        start: None,
                        end,
                    };
                } else {
                    let first_idx = self.parse_expr(0)?;
                    if self.eat(&TokenKind::DotDot) {
                        let end = if self.peek() != &TokenKind::RBracket {
                            Some(Box::new(self.parse_expr(0)?))
                        } else {
                            None
                        };
                        self.expect(&TokenKind::RBracket)?;
                        lhs = Expr::Slice {
                            base: Box::new(lhs),
                            start: Some(Box::new(first_idx)),
                            end,
                        };
                    } else {
                        self.expect(&TokenKind::RBracket)?;
                        lhs = Expr::Index {
                            base: Box::new(lhs),
                            index: Box::new(first_idx),
                        };
                    }
                }
                continue;
            }
            // Postfix dynamic invocation `expr(a, ...rest)` (e.g. `leaf.member_puzzle(dph, ...sol)`)
            if self.peek() == &TokenKind::LParen {
                self.advance();
                let args = self.parse_call_arg_items()?;
                self.expect(&TokenKind::RParen)?;
                lhs = Expr::Invoke {
                    callee: Box::new(lhs),
                    args,
                };
                continue;
            }
            // Postfix `is Type`
            if self.peek() == &TokenKind::Is && 7 >= min_bp {
                self.advance();
                let ty = self.parse_single_type()?;
                lhs = Expr::IsType {
                    expr: Box::new(lhs),
                    ty,
                };
                continue;
            }
            // Postfix `as Type`
            if self.peek() == &TokenKind::As && 11 >= min_bp {
                self.advance();
                let ty = self.parse_single_type()?;
                lhs = Expr::Cast {
                    expr: Box::new(lhs),
                    ty,
                };
                continue;
            }

            let Some((op, l_bp, r_bp)) = self.peek_binop() else {
                break;
            };
            if l_bp < min_bp {
                break;
            }
            self.advance();
            let rhs = self.parse_expr_inner(r_bp, allow_struct_lit)?;
            lhs = Expr::Binary {
                op,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }

        Ok(lhs)
    }

    fn peek_binop(&self) -> Option<(BinOp, u8, u8)> {
        match self.peek() {
            TokenKind::PipePipe => Some((BinOp::LogOr, 1, 2)),
            TokenKind::AmpAmp => Some((BinOp::LogAnd, 2, 3)),
            TokenKind::Pipe => Some((BinOp::BitOr, 3, 4)),
            TokenKind::Caret => Some((BinOp::BitXor, 4, 5)),
            TokenKind::Amp => Some((BinOp::BitAnd, 5, 6)),
            TokenKind::EqEq => Some((BinOp::Eq, 7, 8)),
            TokenKind::BangEq => Some((BinOp::Ne, 7, 8)),
            TokenKind::Gt => Some((BinOp::Gt, 7, 8)),
            TokenKind::Ge => Some((BinOp::Ge, 7, 8)),
            TokenKind::Lt => Some((BinOp::Lt, 7, 8)),
            TokenKind::Le => Some((BinOp::Le, 7, 8)),
            TokenKind::LtLt => Some((BinOp::Shl, 8, 9)),
            TokenKind::GtGt => Some((BinOp::Shr, 8, 9)),
            TokenKind::GtGtGt => Some((BinOp::UShr, 8, 9)),
            TokenKind::Plus => Some((BinOp::Add, 9, 10)),
            TokenKind::Minus => Some((BinOp::Sub, 9, 10)),
            TokenKind::Star => Some((BinOp::Mul, 11, 12)),
            TokenKind::Slash => Some((BinOp::Div, 11, 12)),
            TokenKind::Percent => Some((BinOp::Mod, 11, 12)),
            _ => None,
        }
    }

    fn parse_call_arg_items(&mut self) -> Result<Vec<ListItem>, String> {
        let mut args = Vec::new();
        while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
            if self.eat(&TokenKind::DotDotDot) {
                args.push(ListItem::Spread(self.parse_expr(0)?));
            } else {
                args.push(ListItem::Elem(self.parse_expr(0)?));
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(args)
    }

    fn parse_prefix(&mut self, allow_struct_lit: bool) -> Result<Expr, String> {
        let tok = self.advance();
        match tok.kind {
            TokenKind::IntLit(v) => Ok(Expr::Int(v)),
            TokenKind::BigIntLit { bytes, text } => Ok(Expr::BigInt { bytes, text }),
            TokenKind::HexBytes(b) => Ok(Expr::Bytes(b)),
            TokenKind::StrLit(s) => Ok(Expr::Str(s)),
            TokenKind::True => Ok(Expr::Bool(true)),
            TokenKind::False => Ok(Expr::Bool(false)),
            TokenKind::Nil => Ok(Expr::Nil),
            TokenKind::Minus => {
                let inner = self.parse_expr_inner(13, allow_struct_lit)?;
                if let Expr::Int(v) = inner {
                    Ok(Expr::Int(-v))
                } else if let Expr::BigInt { bytes, text } = inner {
                    Ok(Expr::BigInt {
                        bytes: crate::bigint::negate_clvm_int(&bytes),
                        text: format!("-{text}"),
                    })
                } else {
                    Ok(Expr::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(inner),
                    })
                }
            }
            TokenKind::Bang => {
                let inner = self.parse_expr_inner(13, allow_struct_lit)?;
                Ok(Expr::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(inner),
                })
            }
            TokenKind::LBrace => {
                self.pos -= 1;
                self.parse_block_expr()
            }
            TokenKind::LParen => {
                let first = self.parse_expr(0)?;
                if self.eat(&TokenKind::Comma) {
                    let mut elems = vec![first];
                    while self.peek() != &TokenKind::RParen && self.peek() != &TokenKind::Eof {
                        elems.push(self.parse_expr(0)?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen)?;
                    Ok(Expr::Tuple(elems))
                } else {
                    self.expect(&TokenKind::RParen)?;
                    Ok(first)
                }
            }
            TokenKind::LBracket => {
                let mut items = Vec::new();
                while self.peek() != &TokenKind::RBracket && self.peek() != &TokenKind::Eof {
                    if self.eat(&TokenKind::DotDotDot) {
                        items.push(ListItem::Spread(self.parse_expr(0)?));
                    } else {
                        items.push(ListItem::Elem(self.parse_expr(0)?));
                    }
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RBracket)?;
                Ok(Expr::ListLit(items))
            }
            TokenKind::Inline => {
                if self.peek() == &TokenKind::If {
                    self.parse_prefix(allow_struct_lit)
                } else {
                    Err(format!(
                        "expected `if` after expression `inline` at {}:{}",
                        tok.span.line, tok.span.col
                    ))
                }
            }
            TokenKind::If => {
                let cond = self.parse_expr_no_struct()?;
                let then_expr = self.parse_block_expr()?;
                self.expect(&TokenKind::Else)?;
                let else_expr =
                    if self.peek() == &TokenKind::If || self.peek() == &TokenKind::Inline {
                        self.parse_prefix(allow_struct_lit)?
                    } else {
                        self.parse_block_expr()?
                    };
                Ok(Expr::IfExpr {
                    cond: Box::new(cond),
                    then_expr: Box::new(then_expr),
                    else_expr: Box::new(else_expr),
                })
            }
            TokenKind::For => {
                let item_var = self.expect_ident()?;
                self.expect(&TokenKind::In)?;
                let list_expr = self.parse_expr_no_struct()?;
                if self.eat(&TokenKind::Fold) {
                    let acc_var = self.expect_ident()?;
                    self.expect(&TokenKind::Eq)?;
                    let init_expr = self.parse_expr_no_struct()?;
                    let all_stmts = self.parse_block()?;
                    let (body_stmts, result_expr) = match Self::stmts_to_block_expr(all_stmts) {
                        Expr::Block { stmts, expr } => (
                            stmts,
                            if matches!(expr.as_ref(), Expr::Nil) {
                                Box::new(Expr::Ident(acc_var.clone()))
                            } else {
                                expr
                            },
                        ),
                        Expr::Nil => (Vec::new(), Box::new(Expr::Ident(acc_var.clone()))),
                        other => (Vec::new(), Box::new(other)),
                    };
                    Ok(Expr::ForFold {
                        item_var,
                        list_expr: Box::new(list_expr),
                        acc_var,
                        init_expr: Box::new(init_expr),
                        body_stmts,
                        result_expr,
                    })
                } else {
                    let filter_cond = if self.eat(&TokenKind::If) {
                        Some(Box::new(self.parse_expr_no_struct()?))
                    } else {
                        None
                    };
                    let all_stmts = self.parse_block()?;
                    let (body_stmts, result_expr) = match Self::stmts_to_block_expr(all_stmts) {
                        Expr::Block { stmts, expr } => (stmts, expr),
                        other => (Vec::new(), Box::new(other)),
                    };
                    Ok(Expr::ForMap {
                        item_var,
                        list_expr: Box::new(list_expr),
                        filter_cond,
                        body_stmts,
                        result_expr,
                    })
                }
            }
            TokenKind::Fn => {
                let (params, prefix_stmts) = self.parse_params_with_destructuring()?;
                let ret_ty = if self.eat(&TokenKind::Arrow) {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                let body = if self.eat(&TokenKind::FatArrow) {
                    self.parse_expr(0)?
                } else {
                    self.parse_block_expr()?
                };
                let body = if prefix_stmts.is_empty() {
                    body
                } else {
                    Expr::Block {
                        stmts: prefix_stmts,
                        expr: Box::new(body),
                    }
                };
                Ok(Expr::Lambda {
                    params,
                    ret_ty,
                    body: Box::new(body),
                })
            }
            TokenKind::Verify if self.peek() == &TokenKind::LParen => {
                // Contextual disambiguation (CHIP-0068): top-level `verify name(...) { ... }`
                // is a 0-byte Z3 theorem (`Item::Verify`), whereas expression-level `verify(cost, index, ...)`
                // lowers directly to `clvm_verify(cost, index, ...)` (opcode 37 on `--target hf2`).
                self.advance(); // eat `(`
                let items = self.parse_call_arg_items()?;
                self.expect(&TokenKind::RParen)?;
                if items.iter().any(|i| matches!(i, ListItem::Spread(_))) {
                    return Err(format!(
                        "CHIP-0068 `verify(cost, index, ...)` does not support spread arguments at {}:{}",
                        tok.span.line, tok.span.col
                    ));
                }
                let args = items
                    .into_iter()
                    .map(|i| match i {
                        ListItem::Elem(e) | ListItem::Spread(e) => e,
                    })
                    .collect();
                Ok(Expr::Call {
                    callee: "clvm_verify".to_string(),
                    args,
                })
            }
            TokenKind::Ident(mut name) => {
                // Turbofish or module qualification `A::B` or `unchecked_cast::<T>(x)`
                while self.eat(&TokenKind::ColonColon) {
                    if self.eat(&TokenKind::Lt) {
                        let ty = self.parse_type()?;
                        self.expect_closing_gt()?;
                        if name == "unchecked_cast" {
                            self.expect(&TokenKind::LParen)?;
                            let inner = self.parse_expr(0)?;
                            let _ = self.eat(&TokenKind::Comma);
                            self.expect(&TokenKind::RParen)?;
                            return Ok(Expr::Cast {
                                expr: Box::new(inner),
                                ty,
                            });
                        }
                    } else {
                        name.push_str("::");
                        name.push_str(&self.expect_ident()?);
                    }
                }

                if name == "unchecked_cast" && self.eat(&TokenKind::LParen) {
                    let inner = self.parse_expr(0)?;
                    let _ = self.eat(&TokenKind::Comma);
                    self.expect(&TokenKind::RParen)?;
                    return Ok(Expr::Cast {
                        expr: Box::new(inner),
                        ty: TypeExpr::Named("Any".into()),
                    });
                }

                // Function or closure call `foo(a, b)` or `delegated_puzzle(...sol)`
                if self.eat(&TokenKind::LParen) {
                    let items = self.parse_call_arg_items()?;
                    self.expect(&TokenKind::RParen)?;
                    if items.iter().any(|i| matches!(i, ListItem::Spread(_))) {
                        return Ok(Expr::Invoke {
                            callee: Box::new(Expr::Ident(name)),
                            args: items,
                        });
                    }
                    let args = items
                        .into_iter()
                        .map(|i| match i {
                            ListItem::Elem(e) | ListItem::Spread(e) => e,
                        })
                        .collect();
                    return Ok(Expr::Call { callee: name, args });
                }

                // Struct literal `StructName { ...base, field: expr, shorthand }` (only for UpperCamelCase names when allowed)
                let starts_upper = name
                    .chars()
                    .next()
                    .map(|c| c.is_ascii_uppercase())
                    .unwrap_or(false);
                if allow_struct_lit && starts_upper && self.peek() == &TokenKind::LBrace {
                    // Distinguish `if Cond { ... }` vs `Struct { f: v, ... }` by peeking inside `{`
                    let looks_like_struct = matches!(
                        self.peek_n(1),
                        TokenKind::RBrace | TokenKind::DotDotDot | TokenKind::DotDot
                    ) || (matches!(self.peek_n(1), TokenKind::Ident(_))
                        && matches!(
                            self.peek_n(2),
                            TokenKind::Colon | TokenKind::Comma | TokenKind::RBrace
                        ));
                    if looks_like_struct {
                        self.advance(); // eat `{`
                        let mut fields = Vec::new();
                        while self.peek() != &TokenKind::RBrace && self.peek() != &TokenKind::Eof {
                            if self.eat(&TokenKind::DotDotDot) {
                                let base_expr = self.parse_expr(0)?;
                                fields.push(("__spread_base".to_string(), base_expr));
                            } else if self.eat(&TokenKind::DotDot) {
                                fields.push(("__wildcard_rest".to_string(), Expr::Nil));
                            } else {
                                let fname = self.expect_ident()?;
                                let fval = if self.eat(&TokenKind::Colon) {
                                    self.parse_expr(0)?
                                } else {
                                    Expr::Ident(fname.clone())
                                };
                                fields.push((fname, fval));
                            }
                            if !self.eat(&TokenKind::Comma) {
                                break;
                            }
                        }
                        self.expect(&TokenKind::RBrace)?;
                        return Ok(Expr::StructInit { name, fields });
                    }
                }

                Ok(Expr::Ident(name))
            }
            other => Err(format!(
                "unexpected expression token {other:?} at {}:{}",
                tok.span.line, tok.span.col
            )),
        }
    }
}

fn extract_fail_msg_from_expr(expr: &Expr) -> String {
    match expr {
        Expr::Str(s) | Expr::Ident(s) => s.clone(),
        Expr::ListLit(items) => {
            for item in items {
                let (ListItem::Elem(e) | ListItem::Spread(e)) = item;
                let s = extract_fail_msg_from_expr(e);
                if s != "AssertionFailed" {
                    return s;
                }
            }
            "AssertionFailed".into()
        }
        _ => "AssertionFailed".into(),
    }
}
