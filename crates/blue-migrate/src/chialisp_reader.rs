//! Span- & comment-preserving Chialisp S-expression reader (`.clsp`, `.clib`, `.clinc`).
//!
//! Supports classic Chialisp through `*standard-cl-26*`:
//! - Proper lists `(a b c)` and improper dotted lists `(a b . c)`
//! - Balanced binary tree reader macro `#(e0 e1 ... en)` (`mid = n / 2`)
//! - `;` / `;;` comments and `; Curried:` header extraction
//! - Double-quoted (`"..."`) and single-quoted (`'...'`) strings, `#q` quote atom,
//!   `` ` `` quasiquote / `,` unquote sugar, `0x...` hex bytes, `0b...` binary integers,
//!   signed `i128` integers, and arbitrary-precision 256-bit `BigInt` literals.

use blue_clvm::try_decode_clvm_int;
use blue_syntax::bigint::encode_int_literal;
use std::collections::BTreeSet;

const MAX_CLSP_READ_DEPTH: usize = 128;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ClspSpan {
    pub line: usize,
    pub col: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClspAtom {
    Nil,
    Int(i128),
    BigInt { bytes: Vec<u8>, text: String },
    Hex(Vec<u8>),
    Str(String),
    Sym(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClspNode {
    Atom(ClspAtom, ClspSpan),
    Pair(Box<ClspNode>, Box<ClspNode>, ClspSpan),
}

impl ClspNode {
    pub fn nil(span: ClspSpan) -> Self {
        Self::Atom(ClspAtom::Nil, span)
    }

    pub fn sym(name: impl Into<String>, span: ClspSpan) -> Self {
        Self::Atom(ClspAtom::Sym(name.into()), span)
    }

    pub fn int(v: i128, span: ClspSpan) -> Self {
        Self::Atom(ClspAtom::Int(v), span)
    }

    pub fn pair(first: Self, rest: Self, span: ClspSpan) -> Self {
        Self::Pair(Box::new(first), Box::new(rest), span)
    }

    pub fn list(items: Vec<Self>, span: ClspSpan) -> Self {
        Self::improper_list(items, Self::nil(span), span)
    }

    pub fn improper_list(items: Vec<Self>, tail: Self, span: ClspSpan) -> Self {
        items
            .into_iter()
            .rev()
            .fold(tail, |acc, item| Self::pair(item, acc, span))
    }

    pub fn span(&self) -> ClspSpan {
        match self {
            Self::Atom(_, sp) | Self::Pair(_, _, sp) => *sp,
        }
    }

    pub fn is_nil(&self) -> bool {
        matches!(self, Self::Atom(ClspAtom::Nil, _))
    }

    pub fn as_sym(&self) -> Option<&str> {
        match self {
            Self::Atom(ClspAtom::Sym(s), _) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_int(&self) -> Option<i128> {
        match self {
            Self::Atom(ClspAtom::Int(v), _) => Some(*v),
            _ => None,
        }
    }

    /// Unpack a proper `(e0 e1 ... en)` or improper `(e0 e1 . tail)` list.
    pub fn unpack_list(&self) -> (Vec<&ClspNode>, Option<&ClspNode>) {
        let mut items = Vec::new();
        let mut cur = self;
        while let Self::Pair(head, rest, _) = cur {
            items.push(head.as_ref());
            cur = rest.as_ref();
        }
        if cur.is_nil() {
            (items, None)
        } else {
            (items, Some(cur))
        }
    }

    pub fn into_proper_list(&self) -> Option<Vec<ClspNode>> {
        let (items, tail) = self.unpack_list();
        if tail.is_some() {
            None
        } else {
            Some(items.into_iter().cloned().collect())
        }
    }
}

/// Build Chialisp 24/26 `#(e0 e1 ... en)` balanced binary cons tree (`mid = n / 2`).
pub fn build_balanced_tree(elems: &[ClspNode], span: ClspSpan) -> ClspNode {
    match elems.len() {
        0 => ClspNode::nil(span),
        1 => elems[0].clone(),
        n => {
            let mid = n / 2;
            let left = build_balanced_tree(&elems[..mid], span);
            let right = build_balanced_tree(&elems[mid..], span);
            ClspNode::pair(left, right, span)
        }
    }
}

/// Extract curried parameter names from `; Curried:` or `// Curried:` header comments.
pub fn extract_chialisp_curried_doc_hints(src: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for line in src.lines() {
        let trimmed = line.trim().trim_start_matches(';').trim_start_matches('/').trim();
        if let Some(rest) = trimmed.strip_prefix("Curried:") {
            for tok in rest.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
                if is_all_caps_ident(tok) {
                    out.insert(tok.to_string());
                }
            }
        }
    }
    out
}

/// Returns `true` when `ident` follows Chialisp's `UPPER_SNAKE_CASE` curried parameter convention
/// (contains at least one ASCII uppercase letter and no lowercase letters, excluding `_`).
pub fn is_all_caps_ident(ident: &str) -> bool {
    !ident.is_empty()
        && ident != "_"
        && ident.chars().any(|c| c.is_ascii_uppercase())
        && ident
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

/// Detect whether `src` looks like Chialisp (`.clsp` / `.clib` / `.clinc`) rather than `.rue`.
pub fn looks_like_chialisp_source(src: &str) -> bool {
    for line in src.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with("//") {
            continue;
        }
        if t.starts_with(';') {
            return true;
        }
        return t.starts_with('(');
    }
    false
}

#[derive(Debug, Clone)]
enum Tok {
    LParen(ClspSpan),
    RParen(ClspSpan),
    HashLParen(ClspSpan),
    Dot(ClspSpan),
    Backtick(ClspSpan),
    Comma(ClspSpan),
    CommaAt(ClspSpan),
    Atom(ClspAtom, ClspSpan),
}

pub fn parse_chialisp_forms(src: &str) -> Result<Vec<ClspNode>, String> {
    let toks = tokenize_chialisp(src)?;
    let mut parser = ClspReader {
        toks,
        pos: 0,
        depth: 0,
    };
    let mut forms = Vec::new();
    while parser.pos < parser.toks.len() {
        forms.push(parser.parse_node()?);
    }
    Ok(forms)
}

pub fn parse_single_chialisp_form(src: &str) -> Result<ClspNode, String> {
    let mut forms = parse_chialisp_forms(src)?;
    if forms.len() != 1 {
        return Err(format!(
            "expected 1 top-level Chialisp form, found {}",
            forms.len()
        ));
    }
    Ok(forms.remove(0))
}

struct ClspReader {
    toks: Vec<Tok>,
    pos: usize,
    depth: usize,
}

impl ClspReader {
    fn parse_node(&mut self) -> Result<ClspNode, String> {
        if self.pos >= self.toks.len() {
            return Err("unexpected end of Chialisp input".to_string());
        }
        self.depth += 1;
        if self.depth > MAX_CLSP_READ_DEPTH {
            self.depth -= 1;
            return Err(format!(
                "Chialisp S-expression nesting depth exceeds limit ({MAX_CLSP_READ_DEPTH})"
            ));
        }
        let res = self.parse_node_inner();
        self.depth -= 1;
        res
    }

    fn parse_node_inner(&mut self) -> Result<ClspNode, String> {
        let tok = self.toks[self.pos].clone();
        self.pos += 1;
        match tok {
            Tok::Atom(atom, sp) => Ok(ClspNode::Atom(atom, sp)),
            Tok::RParen(sp) => Err(format!(
                "unexpected ')' at {}:{}",
                sp.line, sp.col
            )),
            Tok::Dot(sp) => Err(format!(
                "unexpected '.' outside dotted pair at {}:{}",
                sp.line, sp.col
            )),
            Tok::Backtick(sp) => {
                let inner = self.parse_node()?;
                Ok(ClspNode::list(vec![ClspNode::sym("qq", sp), inner], sp))
            }
            Tok::Comma(sp) => {
                let inner = self.parse_node()?;
                Ok(ClspNode::list(vec![ClspNode::sym("unquote", sp), inner], sp))
            }
            Tok::CommaAt(sp) => {
                let inner = self.parse_node()?;
                Ok(ClspNode::list(
                    vec![ClspNode::sym("unquote-splicing", sp), inner],
                    sp,
                ))
            }
            Tok::LParen(sp) => {
                if matches!(self.toks.get(self.pos), Some(Tok::RParen(_))) {
                    self.pos += 1;
                    return Ok(ClspNode::nil(sp));
                }
                let mut items = Vec::new();
                let mut tail = ClspNode::nil(sp);
                loop {
                    let Some(next) = self.toks.get(self.pos) else {
                        return Err(format!(
                            "unclosed '(' starting at {}:{}",
                            sp.line, sp.col
                        ));
                    };
                    match next {
                        Tok::RParen(_) => {
                            self.pos += 1;
                            break;
                        }
                        Tok::Dot(dsp) => {
                            let dsp = *dsp;
                            if items.is_empty() {
                                return Err(format!(
                                    "dotted pair missing head element at {}:{}",
                                    dsp.line, dsp.col
                                ));
                            }
                            self.pos += 1;
                            tail = self.parse_node()?;
                            match self.toks.get(self.pos) {
                                Some(Tok::RParen(_)) => {
                                    self.pos += 1;
                                    break;
                                }
                                _ => {
                                    return Err(format!(
                                        "expected ')' after dotted tail at {}:{}",
                                        dsp.line, dsp.col
                                    ));
                                }
                            }
                        }
                        _ => items.push(self.parse_node()?),
                    }
                }
                Ok(ClspNode::improper_list(items, tail, sp))
            }
            Tok::HashLParen(sp) => {
                let mut elems = Vec::new();
                loop {
                    let Some(next) = self.toks.get(self.pos) else {
                        return Err(format!(
                            "unclosed '#(' starting at {}:{}",
                            sp.line, sp.col
                        ));
                    };
                    if matches!(next, Tok::RParen(_)) {
                        self.pos += 1;
                        break;
                    }
                    elems.push(self.parse_node()?);
                }
                Ok(build_balanced_tree(&elems, sp))
            }
        }
    }
}

fn tokenize_chialisp(src: &str) -> Result<Vec<Tok>, String> {
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut out = Vec::new();

    while i < chars.len() {
        let ch = chars[i];
        let sp = ClspSpan { line, col };

        if ch.is_whitespace() {
            if ch == '\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
            i += 1;
            continue;
        }

        if ch == ';' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }

        if ch == '(' {
            out.push(Tok::LParen(sp));
            i += 1;
            col += 1;
            continue;
        }

        if ch == ')' {
            out.push(Tok::RParen(sp));
            i += 1;
            col += 1;
            continue;
        }

        if ch == '#' && chars.get(i + 1) == Some(&'(') {
            out.push(Tok::HashLParen(sp));
            i += 2;
            col += 2;
            continue;
        }

        if ch == '#' && chars.get(i + 1) == Some(&'q') && is_delim(chars.get(i + 2).copied()) {
            out.push(Tok::Atom(ClspAtom::Sym("q".to_string()), sp));
            i += 2;
            col += 2;
            continue;
        }

        if ch == '`' {
            out.push(Tok::Backtick(sp));
            i += 1;
            col += 1;
            continue;
        }

        if ch == ',' {
            if chars.get(i + 1) == Some(&'@') {
                out.push(Tok::CommaAt(sp));
                i += 2;
                col += 2;
            } else {
                out.push(Tok::Comma(sp));
                i += 1;
                col += 1;
            }
            continue;
        }

        if ch == '"' || ch == '\'' {
            let quote = ch;
            i += 1;
            col += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < chars.len() {
                let c = chars[i];
                if c == '\\' && i + 1 < chars.len() {
                    let esc = chars[i + 1];
                    let mapped = match esc {
                        'n' => '\n',
                        'r' => '\r',
                        't' => '\t',
                        '\\' => '\\',
                        '"' => '"',
                        '\'' => '\'',
                        '0' => '\0',
                        other => other,
                    };
                    s.push(mapped);
                    i += 2;
                    col += 2;
                    continue;
                }
                if c == quote {
                    closed = true;
                    i += 1;
                    col += 1;
                    break;
                }
                if c == '\n' {
                    line += 1;
                    col = 1;
                } else {
                    col += 1;
                }
                s.push(c);
                i += 1;
            }
            if !closed {
                return Err(format!(
                    "unterminated string literal at {}:{}",
                    sp.line, sp.col
                ));
            }
            out.push(Tok::Atom(ClspAtom::Str(s), sp));
            continue;
        }

        let start = i;
        while i < chars.len() && !is_delim(Some(chars[i])) {
            i += 1;
            col += 1;
        }
        let raw: String = chars[start..i].iter().collect();
        if raw == "." {
            out.push(Tok::Dot(sp));
            continue;
        }
        out.push(Tok::Atom(classify_raw_atom(&raw)?, sp));
    }

    Ok(out)
}

fn is_delim(ch: Option<char>) -> bool {
    match ch {
        None => true,
        Some(c) => c.is_whitespace() || matches!(c, '(' | ')' | ';' | '"' | '\'' | '`' | ','),
    }
}

fn classify_raw_atom(raw: &str) -> Result<ClspAtom, String> {
    if let Some(hex_body) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        let clean: String = hex_body.chars().filter(|&c| c != '_').collect();
        if clean.is_empty() {
            return Ok(ClspAtom::Hex(Vec::new()));
        }
        if clean.chars().all(|c| c.is_ascii_hexdigit()) {
            let padded = if clean.len() % 2 == 1 {
                format!("0{clean}")
            } else {
                clean
            };
            let bytes = hex::decode(&padded)
                .map_err(|e| format!("invalid hex literal '{raw}': {e}"))?;
            return Ok(ClspAtom::Hex(bytes));
        }
    }

    if let Some(bin_body) = raw.strip_prefix("0b").or_else(|| raw.strip_prefix("0B")) {
        let clean: String = bin_body.chars().filter(|&c| c != '_').collect();
        if !clean.is_empty() && clean.chars().all(|c| c == '0' || c == '1') {
            let bytes = encode_int_literal(&clean, 2, false)?;
            if let Some(v) = try_decode_clvm_int(&bytes) {
                return Ok(ClspAtom::Int(v));
            }
            return Ok(ClspAtom::BigInt {
                bytes,
                text: raw.to_string(),
            });
        }
    }

    let (neg, digits) = if let Some(d) = raw.strip_prefix('-') {
        (true, d)
    } else if let Some(d) = raw.strip_prefix('+') {
        (false, d)
    } else {
        (false, raw)
    };
    let clean_digits: String = digits.chars().filter(|&c| c != '_').collect();
    if !clean_digits.is_empty() && clean_digits.chars().all(|c| c.is_ascii_digit()) {
        let bytes = encode_int_literal(&clean_digits, 10, neg)?;
        if let Some(v) = try_decode_clvm_int(&bytes) {
            return Ok(ClspAtom::Int(v));
        }
        let text = if neg {
            format!("-{clean_digits}")
        } else {
            clean_digits
        };
        return Ok(ClspAtom::BigInt { bytes, text });
    }

    Ok(ClspAtom::Sym(raw.to_string()))
}
