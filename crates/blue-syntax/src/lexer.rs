//! Span-tracked Lexer for Blue (with lossless comment extraction for `blue fmt`).

use crate::ast::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Comment {
    pub text: String,
    pub is_block: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Keywords
    Import,
    Export,
    Inline,
    Const,
    Struct,
    Linear,
    Type,
    Fn,
    Needs,
    Fails,
    Verify,
    Assume,
    Test,
    Let,
    Emit,
    Consume,
    Assert,
    Fail,
    Raise,
    If,
    Else,
    For,
    In,
    Fold,
    Return,
    Is,
    As,
    Nil,
    True,
    False,

    // Identifiers & Literals
    Ident(String),
    IntLit(i128),
    /// Integer literal that overflows `i128`: minimal CLVM bytes plus the source text.
    BigIntLit { bytes: Vec<u8>, text: String },
    HexBytes(Vec<u8>),
    StrLit(String),

    // Punctuation & Operators
    HashBracket,     // #[
    HashBangBracket, // #![
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    ColonColon,
    Semi,
    Dot,
    DotDot,
    DotDotDot,
    Arrow,    // ->
    FatArrow, // =>
    Eq,       // =
    EqEq,     // ==
    BangEq,   // !=
    Gt,
    Ge,
    Lt,
    Le,
    LtLt,   // <<
    GtGt,   // >>
    GtGtGt, // >>>
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    AmpAmp,
    Pipe,
    PipePipe,
    Caret,
    Bang,
    Question,
    Eof,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, String> {
    Ok(tokenize_with_comments(src)?.0)
}

pub fn tokenize_with_comments(src: &str) -> Result<(Vec<Token>, Vec<Comment>), String> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::new();
    let mut comments = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            if b == b'\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
            i += 1;
            continue;
        }

        // Line comments `//`
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            let c_start = i;
            let c_line = line;
            let c_col = col;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
                col += 1;
            }
            comments.push(Comment {
                text: src[c_start..i].to_string(),
                is_block: false,
                span: Span {
                    start: c_start,
                    end: i,
                    line: c_line,
                    col: c_col,
                },
            });
            continue;
        }
        // Block comments `/* ... */`
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            let c_start = i;
            let c_line = line;
            let c_col = col;
            i += 2;
            col += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    line += 1;
                    col = 1;
                } else {
                    col += 1;
                }
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            col += 2;
            comments.push(Comment {
                text: src[c_start..i].to_string(),
                is_block: true,
                span: Span {
                    start: c_start,
                    end: i,
                    line: c_line,
                    col: c_col,
                },
            });
            continue;
        }

        let start = i;
        let start_col = col;
        let make_span = |end: usize| Span {
            start,
            end,
            line,
            col: start_col,
        };

        // `#![` inner module attribute opener
        if b == b'#' && i + 2 < bytes.len() && bytes[i + 1] == b'!' && bytes[i + 2] == b'[' {
            i += 3;
            col += 3;
            tokens.push(Token {
                kind: TokenKind::HashBangBracket,
                span: make_span(i),
            });
            continue;
        }

        // `#[` attribute opener
        if b == b'#' && i + 1 < bytes.len() && bytes[i + 1] == b'[' {
            i += 2;
            col += 2;
            tokens.push(Token {
                kind: TokenKind::HashBracket,
                span: make_span(i),
            });
            continue;
        }

        // String literal
        if b == b'"' {
            i += 1;
            col += 1;
            let mut s = String::new();
            while i < bytes.len() && bytes[i] != b'"' {
                let ch = bytes[i];
                if ch == b'\\' && i + 1 < bytes.len() {
                    i += 1;
                    col += 1;
                    match bytes[i] {
                        b'n' => s.push('\n'),
                        b't' => s.push('\t'),
                        b'"' => s.push('"'),
                        b'\\' => s.push('\\'),
                        other => s.push(other as char),
                    }
                } else {
                    s.push(ch as char);
                }
                i += 1;
                col += 1;
            }
            if i >= bytes.len() {
                return Err(format!("unterminated string literal at {line}:{start_col}"));
            }
            i += 1;
            col += 1;
            tokens.push(Token {
                kind: TokenKind::StrLit(s),
                span: make_span(i),
            });
            continue;
        }

        // Numbers & Hex Literals (`0x...`)
        if b.is_ascii_digit() {
            if b == b'0' && i + 1 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
                i += 2;
                col += 2;
                let hex_start = i;
                while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                    col += 1;
                }
                let raw: String = src[hex_start..i].chars().filter(|&c| c != '_').collect();
                if raw.is_empty() {
                    return Err(format!("empty hex literal at {line}:{start_col}"));
                }
                // Preserve exact big-endian bytes for hashes/pubkeys (`>= 16` hex digits) AND
                // explicit leading-zero byte buffers (`0x00`, `0x0000`, `0x00000000` in SHRINCS).
                if raw.len().is_multiple_of(2) && (raw.len() >= 16 || raw.starts_with("00")) {
                    let decoded = hex::decode(&raw)
                        .map_err(|e| format!("invalid hex literal at {line}:{start_col}: {e}"))?;
                    tokens.push(Token {
                        kind: TokenKind::HexBytes(decoded),
                        span: make_span(i),
                    });
                } else {
                    let kind = match i128::from_str_radix(&raw, 16) {
                        Ok(val) => TokenKind::IntLit(val),
                        Err(_) => TokenKind::BigIntLit {
                            bytes: crate::bigint::encode_int_literal(&raw, 16, false)
                                .map_err(|e| format!("invalid hex int at {line}:{start_col}: {e}"))?,
                            text: format!("0x{raw}"),
                        },
                    };
                    tokens.push(Token {
                        kind,
                        span: make_span(i),
                    });
                }
                continue;
            }

            if b == b'0' && i + 1 < bytes.len() && (bytes[i + 1] == b'b' || bytes[i + 1] == b'B') {
                i += 2;
                col += 2;
                let bin_start = i;
                while i < bytes.len() && (bytes[i] == b'0' || bytes[i] == b'1' || bytes[i] == b'_')
                {
                    i += 1;
                    col += 1;
                }
                let raw: String = src[bin_start..i].chars().filter(|&c| c != '_').collect();
                if raw.is_empty() {
                    return Err(format!("empty binary literal at {line}:{start_col}"));
                }
                let kind = match i128::from_str_radix(&raw, 2) {
                    Ok(val) => TokenKind::IntLit(val),
                    Err(_) => TokenKind::BigIntLit {
                        bytes: crate::bigint::encode_int_literal(&raw, 2, false)
                            .map_err(|e| format!("invalid binary int at {line}:{start_col}: {e}"))?,
                        text: format!("0b{raw}"),
                    },
                };
                tokens.push(Token {
                    kind,
                    span: make_span(i),
                });
                continue;
            }

            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
                col += 1;
            }
            let raw: String = src[start..i].chars().filter(|&c| c != '_').collect();
            let kind = match raw.parse::<i128>() {
                Ok(val) => TokenKind::IntLit(val),
                Err(_) => TokenKind::BigIntLit {
                    bytes: crate::bigint::encode_int_literal(&raw, 10, false)
                        .map_err(|e| format!("invalid integer '{raw}' at {line}:{start_col}: {e}"))?,
                    text: raw.clone(),
                },
            };
            tokens.push(Token {
                kind,
                span: make_span(i),
            });
            continue;
        }

        // Identifiers & Keywords
        if b.is_ascii_alphabetic() || b == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
                col += 1;
            }
            let word = &src[start..i];
            let kind = match word {
                "import" => TokenKind::Import,
                "export" => TokenKind::Export,
                "inline" => TokenKind::Inline,
                "const" => TokenKind::Const,
                "struct" => TokenKind::Struct,
                "linear" => TokenKind::Linear,
                "type" => TokenKind::Type,
                "fn" => TokenKind::Fn,
                "needs" => TokenKind::Needs,
                "fails" => TokenKind::Fails,
                "verify" => TokenKind::Verify,
                "assume" => TokenKind::Assume,
                "test" => TokenKind::Test,
                "let" => TokenKind::Let,
                "emit" => TokenKind::Emit,
                "consume" => TokenKind::Consume,
                "assert" => TokenKind::Assert,
                "fail" => TokenKind::Fail,
                "raise" => TokenKind::Raise,
                "if" => TokenKind::If,
                "else" => TokenKind::Else,
                "for" => TokenKind::For,
                "in" => TokenKind::In,
                "fold" => TokenKind::Fold,
                "return" => TokenKind::Return,
                "is" => TokenKind::Is,
                "as" => TokenKind::As,
                "nil" => TokenKind::Nil,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                _ => TokenKind::Ident(word.to_string()),
            };
            tokens.push(Token {
                kind,
                span: make_span(i),
            });
            continue;
        }

        // Multi-char operators
        if i + 2 < bytes.len() {
            let three = &bytes[i..i + 3];
            let matched3 = match three {
                b"..." => Some(TokenKind::DotDotDot),
                b">>>" => Some(TokenKind::GtGtGt),
                _ => None,
            };
            if let Some(kind) = matched3 {
                i += 3;
                col += 3;
                tokens.push(Token {
                    kind,
                    span: make_span(i),
                });
                continue;
            }
        }

        if i + 1 < bytes.len() {
            let two = &bytes[i..i + 2];
            let matched = match two {
                b".." => Some(TokenKind::DotDot),
                b"::" => Some(TokenKind::ColonColon),
                b"->" => Some(TokenKind::Arrow),
                b"=>" => Some(TokenKind::FatArrow),
                b"==" => Some(TokenKind::EqEq),
                b"!=" => Some(TokenKind::BangEq),
                b">=" => Some(TokenKind::Ge),
                b"<=" => Some(TokenKind::Le),
                b"<<" => Some(TokenKind::LtLt),
                b">>" => Some(TokenKind::GtGt),
                b"&&" => Some(TokenKind::AmpAmp),
                b"||" => Some(TokenKind::PipePipe),
                _ => None,
            };
            if let Some(kind) = matched {
                i += 2;
                col += 2;
                tokens.push(Token {
                    kind,
                    span: make_span(i),
                });
                continue;
            }
        }

        let single = match b {
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b'{' => TokenKind::LBrace,
            b'}' => TokenKind::RBrace,
            b'[' => TokenKind::LBracket,
            b']' => TokenKind::RBracket,
            b',' => TokenKind::Comma,
            b':' => TokenKind::Colon,
            b';' => TokenKind::Semi,
            b'.' => TokenKind::Dot,
            b'=' => TokenKind::Eq,
            b'>' => TokenKind::Gt,
            b'<' => TokenKind::Lt,
            b'+' => TokenKind::Plus,
            b'-' => TokenKind::Minus,
            b'*' => TokenKind::Star,
            b'/' => TokenKind::Slash,
            b'%' => TokenKind::Percent,
            b'&' => TokenKind::Amp,
            b'|' => TokenKind::Pipe,
            b'^' => TokenKind::Caret,
            b'!' => TokenKind::Bang,
            b'?' => TokenKind::Question,
            other => {
                return Err(format!(
                    "unexpected character '{}' at {line}:{start_col}",
                    other as char
                ));
            }
        };
        i += 1;
        col += 1;
        tokens.push(Token {
            kind: single,
            span: make_span(i),
        });
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span {
            start: bytes.len(),
            end: bytes.len(),
            line,
            col,
        },
    });
    Ok((tokens, comments))
}
