//! Single-pass lexer and token stream for JaquayScript specifications + raw Yarn node capture.

use thiserror::Error;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum ParseError {
    #[error("line {line}: {message}")]
    Syntax { line: usize, message: String },
    #[error("{file}:{line}: {message}")]
    FileSyntax {
        file: String,
        line: usize,
        message: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum TokKind {
    Ident(String),
    PrimedIdent(String),
    Int(i64),
    Str(String),
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comma,
    Semi,
    Colon,
    ColonColon,
    ColonEq,     // :=
    Dot,         // .
    DotDot,
    Arrow,       // ->
    BiArrow,     // <->
    FatArrow,    // =>
    Iff,         // <=>
    LeadsTo,     // ~>
    EqEq,        // ==
    Eq,          // =
    Ne,          // !=
    Le,          // <=
    Lt,          // <
    Ge,          // >=
    Gt,          // >
    AndAnd,      // &&
    OrOr,        // ||
    Caret,       // ^
    Bang,        // !
    Plus,        // +
    Minus,       // -
    Star,        // *
    Slash,       // /
    Percent,     // %
    SatPlus,     // +|
    SatMinus,    // -|
    PlusEq,      // +=
    MinusEq,     // -=
    SatPlusEq,   // +|=
    SatMinusEq,  // -|=
    NotIn,       // !in
    Eof,
}

#[derive(Debug, Clone)]
pub(super) struct Tok {
    pub(super) kind: TokKind,
    pub(super) line: usize,
}


/// Raw Yarn dialogue node slice captured directly during single-pass top-level scanning.
pub(super) struct RawYarnNode<'a> {
    pub(super) start_line: usize,
    pub(super) lines: Vec<&'a str>,
}

pub(super) fn lex(src: &str, start_line: usize) -> Result<Vec<Tok>, ParseError> {
    lex_inner(src, start_line, false).map(|(toks, _)| toks)
}

pub(super) fn lex_program(src: &str) -> Result<(Vec<Tok>, Vec<RawYarnNode<'_>>), ParseError> {
    lex_inner(src, 1, true)
}

fn lex_inner(
    src: &str,
    start_line: usize,
    capture_yarn: bool,
) -> Result<(Vec<Tok>, Vec<RawYarnNode<'_>>), ParseError> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = start_line;
    let mut brace_depth: i32 = 0;
    let mut at_line_start = true;
    let mut out = Vec::new();
    let mut yarn_nodes = Vec::new();

    while i < bytes.len() {
        let c = bytes[i] as char;
        if c == '\n' {
            line += 1;
            i += 1;
            at_line_start = true;
            continue;
        }
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment //
        if c == '/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            at_line_start = false;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment /* ... */
        if c == '/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            let start_comment_line = line;
            at_line_start = false;
            i += 2;
            let mut closed = false;
            while i + 1 < bytes.len() {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                if bytes[i] == b'\n' {
                    line += 1;
                }
                i += 1;
            }
            if !closed {
                return Err(ParseError::Syntax {
                    line: start_comment_line,
                    message: "unterminated block comment '/*'".into(),
                });
            }
            continue;
        }
        // Top-level Yarn node `title: ... --- ... ===`, `ambient title: ... --- ... ===`,
        // or companion interjection block `interject: Actor / at: Slot --- ... ===`.
        let is_yarn_start = capture_yarn
            && brace_depth == 0
            && at_line_start
            && (src[i..].starts_with("title:")
                || src[i..].starts_with("interject:")
                || src[i..]
                    .strip_prefix("ambient")
                    .is_some_and(|rest| {
                        let trimmed = rest.trim_start_matches([' ', '\t']);
                        trimmed.len() < rest.len() && trimmed.starts_with("title:")
                    }));
        if is_yarn_start {
            let node_start_line = line;
            let mut node_lines = Vec::new();
            while i < bytes.len() {
                let line_start = i;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                let raw_line = src[line_start..i].strip_suffix('\r').unwrap_or(&src[line_start..i]);
                node_lines.push(raw_line);
                if i < bytes.len() && bytes[i] == b'\n' {
                    i += 1;
                    line += 1;
                }
                if raw_line.trim() == "===" {
                    break;
                }
            }
            yarn_nodes.push(RawYarnNode {
                start_line: node_start_line,
                lines: node_lines,
            });
            at_line_start = true;
            continue;
        }

        at_line_start = false;

        // Multi-char operators (longest match first)
        let rem = &src[i..];
        let mut matched: Option<(TokKind, usize)> = None;
        for (pat, kind) in [
            ("<->", TokKind::BiArrow),
            ("<=>", TokKind::Iff),
            ("+|=", TokKind::SatPlusEq),
            ("-|=", TokKind::SatMinusEq),
            ("..", TokKind::DotDot),
            ("::", TokKind::ColonColon),
            (":=", TokKind::ColonEq),
            ("->", TokKind::Arrow),
            ("=>", TokKind::FatArrow),
            ("~>", TokKind::LeadsTo),
            ("==", TokKind::EqEq),
            ("!=", TokKind::Ne),
            ("<=", TokKind::Le),
            (">=", TokKind::Ge),
            ("&&", TokKind::AndAnd),
            ("||", TokKind::OrOr),
            ("+|", TokKind::SatPlus),
            ("-|", TokKind::SatMinus),
            ("+=", TokKind::PlusEq),
            ("-=", TokKind::MinusEq),
        ] {
            if rem.starts_with(pat) {
                matched = Some((kind, pat.len()));
                break;
            }
        }
        if let Some((kind, len)) = matched {
            out.push(Tok { kind, line });
            i += len;
            continue;
        }
        // `!in` operator when followed by non-ident char
        if rem.starts_with("!in")
            && (rem.len() == 3
                || !(rem.as_bytes()[3] as char).is_ascii_alphanumeric() && rem.as_bytes()[3] != b'_')
        {
            out.push(Tok {
                kind: TokKind::NotIn,
                line,
            });
            i += 3;
            continue;
        }
        // String literal `"..."` (UTF-8 safe, supports \", \\, \n, \t, \r)
        if c == '"' {
            let start_str_line = line;
            i += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < bytes.len() {
                let ch = src[i..].chars().next().unwrap();
                i += ch.len_utf8();
                match ch {
                    '"' => {
                        closed = true;
                        break;
                    }
                    '\n' => {
                        return Err(ParseError::Syntax {
                            line: start_str_line,
                            message: "unterminated string literal".into(),
                        });
                    }
                    '\\' => {
                        let Some(esc) = src[i..].chars().next() else {
                            return Err(ParseError::Syntax {
                                line: start_str_line,
                                message: "unterminated string escape".into(),
                            });
                        };
                        i += esc.len_utf8();
                        match esc {
                            '"' => s.push('"'),
                            '\\' => s.push('\\'),
                            'n' => s.push('\n'),
                            't' => s.push('\t'),
                            'r' => s.push('\r'),
                            other => {
                                return Err(ParseError::Syntax {
                                    line: start_str_line,
                                    message: format!("unknown string escape '\\{other}'"),
                                });
                            }
                        }
                    }
                    other => s.push(other),
                }
            }
            if !closed {
                return Err(ParseError::Syntax {
                    line: start_str_line,
                    message: "unterminated string literal".into(),
                });
            }
            out.push(Tok {
                kind: TokKind::Str(s),
                line: start_str_line,
            });
            continue;
        }
        // Single-char punctuation
        let single = match c {
            '{' => Some(TokKind::LBrace),
            '}' => Some(TokKind::RBrace),
            '(' => Some(TokKind::LParen),
            ')' => Some(TokKind::RParen),
            '[' => Some(TokKind::LBracket),
            ']' => Some(TokKind::RBracket),
            ',' => Some(TokKind::Comma),
            ';' => Some(TokKind::Semi),
            ':' => Some(TokKind::Colon),
            '.' => Some(TokKind::Dot),
            '=' => Some(TokKind::Eq),
            '<' => Some(TokKind::Lt),
            '>' => Some(TokKind::Gt),
            '^' => Some(TokKind::Caret),
            '!' => Some(TokKind::Bang),
            '+' => Some(TokKind::Plus),
            '-' => Some(TokKind::Minus),
            '*' => Some(TokKind::Star),
            '/' => Some(TokKind::Slash),
            '%' => Some(TokKind::Percent),
            _ => None,
        };
        if let Some(kind) = single {
            match kind {
                TokKind::LBrace => brace_depth += 1,
                TokKind::RBrace => brace_depth -= 1,
                _ => {}
            }
            out.push(Tok { kind, line });
            i += 1;
            continue;
        }
        // Integer literal
        if c.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i] as char).is_ascii_digit() {
                i += 1;
            }
            let num: i64 = src[start..i].parse().map_err(|_| ParseError::Syntax {
                line,
                message: format!("invalid integer literal '{}'", &src[start..i]),
            })?;
            out.push(Tok {
                kind: TokKind::Int(num),
                line,
            });
            continue;
        }
        // Identifier or primed identifier (`x'`)
        if c.is_ascii_alphabetic() || c == '_' {
            let start = i;
            while i < bytes.len()
                && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_')
            {
                i += 1;
            }
            let ident = src[start..i].to_string();
            if i < bytes.len() && bytes[i] == b'\'' {
                i += 1;
                out.push(Tok {
                    kind: TokKind::PrimedIdent(ident),
                    line,
                });
            } else {
                out.push(Tok {
                    kind: TokKind::Ident(ident),
                    line,
                });
            }
            continue;
        }

        return Err(ParseError::Syntax {
            line,
            message: format!("unexpected character '{c}'"),
        });
    }
    out.push(Tok {
        kind: TokKind::Eof,
        line,
    });
    Ok((out, yarn_nodes))
}

pub(super) struct TokStream {
    toks: Vec<Tok>,
    pos: usize,
    /// When true (parsing the RHS of `let x = <value> in <body>`), do not consume `in` as binary set membership.
    stop_at_in: bool,
}

impl TokStream {
    pub(super) fn new(toks: Vec<Tok>) -> Self {
        Self {
            toks,
            pos: 0,
            stop_at_in: false,
        }
    }

    pub(super) fn stop_at_in(&self) -> bool {
        self.stop_at_in
    }

    /// Runs `f` with `stop_at_in` temporarily set to `stop`, restoring the previous flag on both
    /// normal and error returns.
    pub(super) fn with_stop_at_in<T>(&mut self, stop: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = self.stop_at_in;
        self.stop_at_in = stop;
        let out = f(self);
        self.stop_at_in = prev;
        out
    }

    /// Runs a speculative parse `f`; if it returns `None`, rewinds the token cursor.
    pub(super) fn speculate<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let saved = self.pos;
        if let Some(val) = f(self) {
            Some(val)
        } else {
            self.pos = saved;
            None
        }
    }

    pub(super) fn peek(&self) -> &Tok {
        &self.toks[self.pos.min(self.toks.len() - 1)]
    }

    pub(super) fn peek_at(&self, offset: usize) -> &Tok {
        &self.toks[(self.pos + offset).min(self.toks.len() - 1)]
    }

    pub(super) fn line(&self) -> usize {
        self.peek().line
    }

    pub(super) fn bump(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    pub(super) fn at_eof(&self) -> bool {
        matches!(self.peek().kind, TokKind::Eof)
    }

    pub(super) fn eat(&mut self, expected: &TokKind) -> bool {
        if &self.peek().kind == expected {
            self.bump();
            true
        } else {
            false
        }
    }

    pub(super) fn eat_kw(&mut self, kw: &str) -> bool {
        if let TokKind::Ident(s) = &self.peek().kind
            && s == kw
        {
            self.bump();
            true
        } else {
            false
        }
    }

    pub(super) fn is_kw(&self, kw: &str) -> bool {
        matches!(&self.peek().kind, TokKind::Ident(s) if s == kw)
    }

    /// Consumes a closing `>` of a type argument list, splitting a lexed `>=` into `>` + `=`
    /// (so `map<K, bool>= {...}` parses even without whitespace).
    pub(super) fn expect_close_angle(&mut self) -> Result<(), ParseError> {
        if self.eat(&TokKind::Gt) {
            return Ok(());
        }
        if self.peek().kind == TokKind::Ge {
            let pos = self.pos.min(self.toks.len() - 1);
            self.toks[pos].kind = TokKind::Eq;
            return Ok(());
        }
        Err(ParseError::Syntax {
            line: self.line(),
            message: format!("expected '>', found {:?}", self.peek().kind),
        })
    }

    pub(super) fn expect(&mut self, expected: &TokKind) -> Result<(), ParseError> {
        if self.eat(expected) {
            Ok(())
        } else {
            Err(ParseError::Syntax {
                line: self.line(),
                message: format!("expected {:?}, found {:?}", expected, self.peek().kind),
            })
        }
    }

    pub(super) fn expect_kw(&mut self, kw: &str) -> Result<(), ParseError> {
        if self.eat_kw(kw) {
            Ok(())
        } else {
            Err(ParseError::Syntax {
                line: self.line(),
                message: format!("expected keyword '{kw}', found {:?}", self.peek().kind),
            })
        }
    }

    pub(super) fn expect_ident(&mut self) -> Result<String, ParseError> {
        match self.bump() {
            Tok {
                kind: TokKind::Ident(s),
                ..
            } => Ok(s),
            other => Err(ParseError::Syntax {
                line: other.line,
                message: format!("expected identifier, found {:?}", other.kind),
            }),
        }
    }

    pub(super) fn expect_int(&mut self) -> Result<i64, ParseError> {
        let neg = self.eat(&TokKind::Minus);
        match self.bump() {
            Tok {
                kind: TokKind::Int(n),
                ..
            } => Ok(if neg { -n } else { n }),
            other => Err(ParseError::Syntax {
                line: other.line,
                message: format!("expected integer, found {:?}", other.kind),
            }),
        }
    }

    pub(super) fn expect_str(&mut self) -> Result<String, ParseError> {
        match self.bump() {
            Tok {
                kind: TokKind::Str(s),
                ..
            } => Ok(s),
            other => Err(ParseError::Syntax {
                line: other.line,
                message: format!("expected string literal, found {:?}", other.kind),
            }),
        }
    }
}

