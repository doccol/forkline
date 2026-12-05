use forkline_base::{DiagBag, FileId, Span};

use crate::kind::SyntaxKind;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Token {
    pub kind: SyntaxKind,
    pub span: Span,
}

/// Lossless VHDL-2008 lexer. Every byte in `text` is covered contiguously by output tokens.
pub fn lex(file: FileId, text: &str, diags: &mut DiagBag) -> Vec<Token> {
    let mut lexer = Lexer {
        file,
        src: text,
        bytes: text.as_bytes(),
        pos: 0,
        last_sig: None,
        diags,
    };
    lexer.run()
}

struct Lexer<'a> {
    file: FileId,
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    last_sig: Option<SyntaxKind>,
    diags: &'a mut DiagBag,
}

impl<'a> Lexer<'a> {
    fn run(&mut self) -> Vec<Token> {
        let mut out = Vec::with_capacity(self.bytes.len() / 4 + 16);
        while self.pos < self.bytes.len() {
            let start = self.pos;
            let kind = self.next_token();
            let end = self.pos;
            debug_assert!(end > start, "lexer must always advance");
            if !kind.is_trivia() {
                self.last_sig = Some(kind);
            }
            out.push(Token {
                kind,
                span: Span::new(self.file, start as u32, end as u32),
            });
        }
        out
    }

    fn peek(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn next_token(&mut self) -> SyntaxKind {
        let b = self.bytes[self.pos];

        // 1. Whitespace
        if b.is_ascii_whitespace() {
            self.pos += 1;
            while let Some(c) = self.peek(0) {
                if c.is_ascii_whitespace() {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            return SyntaxKind::Whitespace;
        }

        // 2. Line comment (-- ...) and PSL comment (-- psl ...)
        if b == b'-' && self.peek(1) == Some(b'-') {
            let start = self.pos;
            self.pos += 2;
            while let Some(c) = self.peek(0) {
                if c == b'\n' {
                    break;
                }
                self.pos += 1;
            }
            let body = self.src[start + 2..self.pos].trim_start();
            if body.len() >= 3
                && body[..3].eq_ignore_ascii_case("psl")
                && body
                    .as_bytes()
                    .get(3)
                    .is_none_or(|c| c.is_ascii_whitespace() || *c == b':')
            {
                return SyntaxKind::PslComment;
            }
            return SyntaxKind::LineComment;
        }

        // 3. VHDL-2008 block comment (/* ... */)
        if b == b'/' && self.peek(1) == Some(b'*') {
            let start = self.pos;
            self.pos += 2;
            let mut closed = false;
            while self.pos + 1 < self.bytes.len() {
                if self.bytes[self.pos] == b'*' && self.bytes[self.pos + 1] == b'/' {
                    self.pos += 2;
                    closed = true;
                    break;
                }
                self.pos += 1;
            }
            if !closed {
                self.pos = self.bytes.len();
                self.diags.error(
                    "E_LEX_COMMENT",
                    Span::new(self.file, start as u32, self.pos as u32),
                    "unterminated block comment `/* ... */`",
                );
            }
            return SyntaxKind::BlockComment;
        }

        // 4. VHDL-2019 conditional analysis tool directive (`if / `elsif / `else / `end ...)
        if b == b'`' {
            let start = self.pos;
            self.pos += 1;
            while let Some(c) = self.peek(0) {
                if c == b'\n' {
                    break;
                }
                self.pos += 1;
            }
            self.diags.error(
                "E_UNSUPPORTED_DIRECTIVE",
                Span::new(self.file, start as u32, self.pos as u32),
                "VHDL-2019 conditional analysis tool directives (`if/`else/`end) are not supported yet",
            );
            return SyntaxKind::ToolDirective;
        }

        // 5. Extended identifier (\...\)
        if b == b'\\' {
            let start = self.pos;
            self.pos += 1;
            let mut closed = false;
            while let Some(c) = self.peek(0) {
                if c == b'\n' {
                    break;
                }
                self.pos += 1;
                if c == b'\\' {
                    if self.peek(0) == Some(b'\\') {
                        self.pos += 1; // escaped backslash
                    } else {
                        closed = true;
                        break;
                    }
                }
            }
            if !closed {
                self.diags.error(
                    "E_LEX_EXT_IDENT",
                    Span::new(self.file, start as u32, self.pos as u32),
                    "unterminated extended identifier",
                );
            }
            return SyntaxKind::ExtendedIdent;
        }

        // 6. String literal ("...")
        if b == b'"' {
            self.lex_string_body(b'"', "E_LEX_STRING", "unterminated string literal");
            return SyntaxKind::StringLit;
        }

        // 7. Character literal ('c') vs Tick (')
        if b == b'\'' {
            if self.can_start_char_literal()
                && let Some(len) = self.char_literal_len()
            {
                self.pos += len;
                return SyntaxKind::CharLit;
            }
            self.pos += 1;
            return SyntaxKind::Tick;
        }

        // 8. Bit-string literal without length prefix (b"...", x"...", ux"...", sx"...", d"...", o"...")
        if b.is_ascii_alphabetic() {
            if let Some(quote_off) = self.match_bit_string_base(0) {
                self.pos += quote_off;
                self.lex_string_body(b'"', "E_LEX_BITSTR", "unterminated bit-string literal");
                return SyntaxKind::BitStringLit;
            }
            let start = self.pos;
            self.pos += 1;
            while let Some(c) = self.peek(0) {
                if c.is_ascii_alphanumeric() || c == b'_' {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            return SyntaxKind::lookup_keyword(&self.src[start..self.pos]);
        }

        // 9. Numeric literal OR length-prefixed bit-string literal (e.g. 12x"A5")
        if b.is_ascii_digit() {
            return self.lex_number_or_sized_bit_string();
        }

        // 10. Multi-character & single-character operators/punctuation
        self.lex_punct()
    }

    /// IEEE 1076 rule: `'` starts a character literal only when it cannot be an attribute/qualification tick.
    fn can_start_char_literal(&self) -> bool {
        !matches!(
            self.last_sig,
            Some(
                SyntaxKind::Ident
                    | SyntaxKind::ExtendedIdent
                    | SyntaxKind::RParen
                    | SyntaxKind::RBracket
                    | SyntaxKind::KwAll
                    | SyntaxKind::CharLit
                    | SyntaxKind::KwDefault
                    | SyntaxKind::KwView
                    | SyntaxKind::KwPrivate
                    | SyntaxKind::KwProperty
                    | SyntaxKind::KwSequence
                    | SyntaxKind::KwCover
            )
        )
    }

    fn char_literal_len(&self) -> Option<usize> {
        if self.peek(0) != Some(b'\'') {
            return None;
        }
        let rest = self.src.get(self.pos + 1..)?;
        let ch = rest.chars().next()?;
        if ch == '\n' || ch == '\r' || (ch as u32) > 0xFF {
            return None;
        }
        let close_idx = self.pos + 1 + ch.len_utf8();
        if self.bytes.get(close_idx) == Some(&b'\'') {
            Some(1 + ch.len_utf8() + 1)
        } else {
            None
        }
    }

    /// Matches a VHDL-2008 base specifier immediately followed by `"` (or `%` in legacy 87).
    /// Returns offset of the opening quote from `self.pos + base_off`.
    fn match_bit_string_base(&self, base_off: usize) -> Option<usize> {
        let b0 = self.peek(base_off)?.to_ascii_lowercase();
        let b1 = self.peek(base_off + 1);
        let b2 = self.peek(base_off + 2);
        match b0 {
            b'b' | b'o' | b'x' | b'd' if b1 == Some(b'"') => Some(base_off + 1),
            b'u' | b's' => {
                let c1 = b1?.to_ascii_lowercase();
                if matches!(c1, b'b' | b'o' | b'x') && b2 == Some(b'"') {
                    Some(base_off + 2)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn lex_string_body(&mut self, quote: u8, code: &'static str, msg: &str) {
        let start = self.pos;
        self.pos += 1; // opening quote
        let mut closed = false;
        while let Some(c) = self.peek(0) {
            if c == b'\n' {
                break;
            }
            self.pos += 1;
            if c == quote {
                if self.peek(0) == Some(quote) {
                    self.pos += 1; // doubled quote escape
                } else {
                    closed = true;
                    break;
                }
            }
        }
        if !closed {
            self.diags.error(
                code,
                Span::new(self.file, start as u32, self.pos as u32),
                msg,
            );
        }
    }

    fn lex_number_or_sized_bit_string(&mut self) -> SyntaxKind {
        let start = self.pos;
        self.eat_digits_and_underscores();

        // Check for VHDL-2008 length-prefixed bit-string literal: e.g. `8x"FF"`, `12sb"101"`
        if let Some(quote_off) = self.match_bit_string_base(0) {
            self.pos += quote_off;
            self.lex_string_body(b'"', "E_LEX_BITSTR", "unterminated bit-string literal");
            return SyntaxKind::BitStringLit;
        }

        // Based literal: e.g. `16#DEAD_BEEF#`, `16#1.F#E+2`
        if self.peek(0) == Some(b'#') {
            self.pos += 1;
            let mut is_real = false;
            self.eat_based_digits();
            if self.peek(0) == Some(b'.') {
                is_real = true;
                self.pos += 1;
                self.eat_based_digits();
            }
            if self.peek(0) == Some(b'#') {
                self.pos += 1;
            } else {
                self.diags.error(
                    "E_LEX_BASED",
                    Span::new(self.file, start as u32, self.pos as u32),
                    "unterminated based literal (expected closing `#`)",
                );
            }
            self.eat_exponent();
            return if is_real {
                SyntaxKind::RealLit
            } else {
                SyntaxKind::IntLit
            };
        }

        // Decimal real: `123.456`
        let mut is_real = false;
        if self.peek(0) == Some(b'.') && self.peek(1).is_some_and(|c| c.is_ascii_digit()) {
            is_real = true;
            self.pos += 1;
            self.eat_digits_and_underscores();
        }

        self.eat_exponent();
        if is_real {
            SyntaxKind::RealLit
        } else {
            SyntaxKind::IntLit
        }
    }

    fn eat_digits_and_underscores(&mut self) {
        while let Some(c) = self.peek(0) {
            if c.is_ascii_digit() || c == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn eat_based_digits(&mut self) {
        while let Some(c) = self.peek(0) {
            if c.is_ascii_hexdigit() || c == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn eat_exponent(&mut self) {
        if matches!(self.peek(0), Some(b'e' | b'E')) {
            let mut look = 1;
            if matches!(self.peek(look), Some(b'+' | b'-')) {
                look += 1;
            }
            if self.peek(look).is_some_and(|c| c.is_ascii_digit()) {
                self.pos += look;
                self.eat_digits_and_underscores();
            }
        }
    }

    fn lex_punct(&mut self) -> SyntaxKind {
        let b0 = self.bytes[self.pos];
        let b1 = self.peek(1);
        let b2 = self.peek(2);

        // 3-char operators (VHDL-2008 matching relational)
        if b0 == b'?' {
            match (b1, b2) {
                (Some(b'/'), Some(b'=')) => {
                    self.pos += 3;
                    return SyntaxKind::QNeq;
                }
                (Some(b'<'), Some(b'=')) => {
                    self.pos += 3;
                    return SyntaxKind::QLe;
                }
                (Some(b'>'), Some(b'=')) => {
                    self.pos += 3;
                    return SyntaxKind::QGe;
                }
                (Some(b'?'), _) => {
                    self.pos += 2;
                    return SyntaxKind::QQ;
                }
                (Some(b'='), _) => {
                    self.pos += 2;
                    return SyntaxKind::QEq;
                }
                (Some(b'<'), _) => {
                    self.pos += 2;
                    return SyntaxKind::QLt;
                }
                (Some(b'>'), _) => {
                    self.pos += 2;
                    return SyntaxKind::QGt;
                }
                _ => {
                    self.pos += 1;
                    return SyntaxKind::QMark;
                }
            }
        }

        // 2-char operators
        let two = match (b0, b1) {
            (b'<', Some(b'=')) => Some(SyntaxKind::Le),
            (b'>', Some(b'=')) => Some(SyntaxKind::Ge),
            (b'/', Some(b'=')) => Some(SyntaxKind::Neq),
            (b':', Some(b'=')) => Some(SyntaxKind::Assign),
            (b'=', Some(b'>')) => Some(SyntaxKind::Arrow),
            (b'*', Some(b'*')) => Some(SyntaxKind::StarStar),
            (b'<', Some(b'>')) => Some(SyntaxKind::Box),
            (b'<', Some(b'<')) => Some(SyntaxKind::LtLt),
            (b'>', Some(b'>')) => Some(SyntaxKind::GtGt),
            _ => None,
        };
        if let Some(kind) = two {
            self.pos += 2;
            return kind;
        }

        // 1-char punctuation/operators
        self.pos += 1;
        match b0 {
            b'(' => SyntaxKind::LParen,
            b')' => SyntaxKind::RParen,
            b'[' => SyntaxKind::LBracket,
            b']' => SyntaxKind::RBracket,
            b'{' => SyntaxKind::LBrace,
            b'}' => SyntaxKind::RBrace,
            b',' => SyntaxKind::Comma,
            b';' => SyntaxKind::Semi,
            b':' => SyntaxKind::Colon,
            b'.' => SyntaxKind::Dot,
            b'|' => SyntaxKind::Bar,
            b'&' => SyntaxKind::Amp,
            b'+' => SyntaxKind::Plus,
            b'-' => SyntaxKind::Minus,
            b'*' => SyntaxKind::Star,
            b'/' => SyntaxKind::Slash,
            b'=' => SyntaxKind::Eq,
            b'<' => SyntaxKind::Lt,
            b'>' => SyntaxKind::Gt,
            b'@' => SyntaxKind::At,
            b'^' => SyntaxKind::Caret,
            _ => {
                // Consume full UTF-8 char if multi-byte so we stay on UTF-8 char boundaries.
                while self.pos < self.bytes.len() && !self.src.is_char_boundary(self.pos) {
                    self.pos += 1;
                }
                SyntaxKind::UnknownToken
            }
        }
    }
}
