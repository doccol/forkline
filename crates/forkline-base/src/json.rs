use std::fmt::Write;

/// Lightweight zero-dependency JSON value & serializer.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i64),
    UInt(u64),
    Float(f64),
    Str(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl Json {
    pub fn obj(entries: Vec<(&str, Json)>) -> Self {
        Json::Object(
            entries
                .into_iter()
                .map(|(k, v)| (k.to_owned(), v))
                .collect(),
        )
    }

    pub fn to_string_compact(&self) -> String {
        let mut out = String::new();
        self.write_compact(&mut out, 0);
        out
    }

    pub fn to_string_pretty(&self) -> String {
        let mut out = String::new();
        self.write_pretty(&mut out, 0, 0);
        out
    }

    fn write_compact(&self, out: &mut String, depth: usize) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(n) => {
                let _ = write!(out, "{n}");
            }
            Json::UInt(n) => {
                let _ = write!(out, "{n}");
            }
            Json::Float(n) => {
                if n.is_finite() {
                    let _ = write!(out, "{n}");
                } else {
                    out.push_str("null");
                }
            }
            Json::Str(s) => write_escaped(out, s),
            Json::Array(items) => {
                if depth >= MAX_JSON_DEPTH {
                    out.push_str("null");
                    return;
                }
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_compact(out, depth + 1);
                }
                out.push(']');
            }
            Json::Object(entries) => {
                if depth >= MAX_JSON_DEPTH {
                    out.push_str("null");
                    return;
                }
                out.push('{');
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_escaped(out, k);
                    out.push(':');
                    v.write_compact(out, depth + 1);
                }
                out.push('}');
            }
        }
    }

    fn write_pretty(&self, out: &mut String, indent: usize, depth: usize) {
        match self {
            Json::Array(items) if !items.is_empty() => {
                if depth >= MAX_JSON_DEPTH {
                    out.push_str("null");
                    return;
                }
                out.push_str("[\n");
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push_str(",\n");
                    }
                    push_indent(out, indent + 2);
                    item.write_pretty(out, indent + 2, depth + 1);
                }
                out.push('\n');
                push_indent(out, indent);
                out.push(']');
            }
            Json::Object(entries) if !entries.is_empty() => {
                if depth >= MAX_JSON_DEPTH {
                    out.push_str("null");
                    return;
                }
                out.push_str("{\n");
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        out.push_str(",\n");
                    }
                    push_indent(out, indent + 2);
                    write_escaped(out, k);
                    out.push_str(": ");
                    v.write_pretty(out, indent + 2, depth + 1);
                }
                out.push('\n');
                push_indent(out, indent);
                out.push('}');
            }
            _ => self.write_compact(out, depth),
        }
    }
}

fn push_indent(out: &mut String, n: usize) {
    for _ in 0..n {
        out.push(' ');
    }
}

fn write_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

impl From<&str> for Json {
    fn from(s: &str) -> Self {
        Json::Str(s.to_owned())
    }
}

impl From<String> for Json {
    fn from(s: String) -> Self {
        Json::Str(s)
    }
}

impl From<bool> for Json {
    fn from(b: bool) -> Self {
        Json::Bool(b)
    }
}

impl From<i64> for Json {
    fn from(n: i64) -> Self {
        Json::Int(n)
    }
}

impl From<u32> for Json {
    fn from(n: u32) -> Self {
        Json::UInt(n as u64)
    }
}

impl From<usize> for Json {
    fn from(n: usize) -> Self {
        Json::UInt(n as u64)
    }
}

/// Failure from [`Json::parse`], with a byte offset into the input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JsonParseError {
    pub message: String,
    pub offset: usize,
}

impl std::fmt::Display for JsonParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "json parse error at {}: {}", self.offset, self.message)
    }
}

impl std::error::Error for JsonParseError {}

impl Json {
    /// Parse one JSON value. Trailing whitespace is allowed; trailing junk is not.
    pub fn parse(input: &str) -> Result<Json, JsonParseError> {
        let mut p = Parser {
            input,
            i: 0,
            depth: 0,
        };
        p.skip_ws();
        if p.eof() {
            return Err(p.err("unexpected end of input"));
        }
        let value = p.parse_value()?;
        p.skip_ws();
        if !p.eof() {
            return Err(p.err("trailing junk"));
        }
        Ok(value)
    }

    /// Look up an object key. Duplicate keys keep the last value, so one match.
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Object(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    /// `Int` as-is, `UInt` when it fits in `i64`. Floats are never coerced.
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Int(n) => Some(*n),
            Json::UInt(n) => i64::try_from(*n).ok(),
            _ => None,
        }
    }

    /// `UInt` as-is, non-negative `Int`. Floats are never coerced.
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Json::UInt(n) => Some(*n),
            Json::Int(n) if *n >= 0 => Some(*n as u64),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[Json]> {
        match self {
            Json::Array(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&[(String, Json)]> {
        match self {
            Json::Object(entries) => Some(entries.as_slice()),
            _ => None,
        }
    }
}

const MAX_JSON_DEPTH: usize = 128;

struct Parser<'a> {
    input: &'a str,
    i: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn err(&self, message: &str) -> JsonParseError {
        JsonParseError {
            message: message.to_owned(),
            offset: self.i,
        }
    }

    fn eof(&self) -> bool {
        self.i >= self.input.len()
    }

    fn peek(&self) -> Option<char> {
        self.input[self.i..].chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.i += ch.len_utf8();
        Some(ch)
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t' | '\n' | '\r')) {
            self.bump();
        }
    }

    fn parse_value(&mut self) -> Result<Json, JsonParseError> {
        match self.peek() {
            None => Err(self.err("unexpected end of input")),
            Some('n') => self.consume_lit("null", Json::Null),
            Some('t') => self.consume_lit("true", Json::Bool(true)),
            Some('f') => self.consume_lit("false", Json::Bool(false)),
            Some('"') => Ok(Json::Str(self.parse_string()?)),
            Some('[') => self.parse_array(),
            Some('{') => self.parse_object(),
            Some('-') | Some('0'..='9') => self.parse_number(),
            Some(_) => Err(self.err("unexpected character")),
        }
    }

    fn consume_lit(&mut self, lit: &str, value: Json) -> Result<Json, JsonParseError> {
        if self.input[self.i..].starts_with(lit) {
            self.i += lit.len();
            Ok(value)
        } else {
            Err(self.err("invalid literal"))
        }
    }

    fn parse_array(&mut self) -> Result<Json, JsonParseError> {
        if self.depth >= MAX_JSON_DEPTH {
            return Err(self.err("json nesting depth exceeded"));
        }
        self.depth += 1;
        self.bump(); // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(']') {
            self.bump();
            self.depth -= 1;
            return Ok(Json::Array(items));
        }
        loop {
            if self.eof() {
                return Err(self.err("unexpected end of input"));
            }
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(',') => {
                    self.bump();
                    self.skip_ws();
                    if self.peek() == Some(']') {
                        return Err(self.err("trailing comma"));
                    }
                }
                Some(']') => {
                    self.bump();
                    break;
                }
                Some(_) => return Err(self.err("expected ',' or ']'")),
                None => return Err(self.err("unexpected end of input")),
            }
        }
        self.depth -= 1;
        Ok(Json::Array(items))
    }

    fn parse_object(&mut self) -> Result<Json, JsonParseError> {
        if self.depth >= MAX_JSON_DEPTH {
            return Err(self.err("json nesting depth exceeded"));
        }
        self.depth += 1;
        self.bump(); // '{'
        self.skip_ws();
        let mut entries: Vec<(String, Json)> = Vec::new();
        if self.peek() == Some('}') {
            self.bump();
            self.depth -= 1;
            return Ok(Json::Object(entries));
        }
        loop {
            if self.eof() {
                return Err(self.err("unexpected end of input"));
            }
            if self.peek() != Some('"') {
                return Err(self.err("object key must be a string"));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(':') {
                return Err(self.err("expected ':'"));
            }
            self.bump();
            self.skip_ws();
            let value = self.parse_value()?;
            if let Some(pos) = entries.iter().position(|(k, _)| k == &key) {
                entries[pos].1 = value;
            } else {
                entries.push((key, value));
            }
            self.skip_ws();
            match self.peek() {
                Some(',') => {
                    self.bump();
                    self.skip_ws();
                    if self.peek() == Some('}') {
                        return Err(self.err("trailing comma"));
                    }
                }
                Some('}') => {
                    self.bump();
                    break;
                }
                Some(_) => return Err(self.err("expected ',' or '}'")),
                None => return Err(self.err("unexpected end of input")),
            }
        }
        self.depth -= 1;
        Ok(Json::Object(entries))
    }

    fn parse_string(&mut self) -> Result<String, JsonParseError> {
        self.bump(); // '"'
        let mut out = String::new();
        loop {
            match self.bump() {
                None => return Err(self.err("unterminated string")),
                Some('"') => return Ok(out),
                Some('\\') => {
                    let esc = self.bump().ok_or_else(|| self.err("unterminated string"))?;
                    match esc {
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        '/' => out.push('/'),
                        'b' => out.push('\u{0008}'),
                        'f' => out.push('\u{000c}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => {
                            let cp = self.parse_unicode_escape()?;
                            out.push(cp);
                        }
                        _ => return Err(self.err("bad escape")),
                    }
                }
                Some(c) if (c as u32) < 0x20 => return Err(self.err("unescaped control character")),
                Some(c) => out.push(c),
            }
        }
    }

    fn parse_unicode_escape(&mut self) -> Result<char, JsonParseError> {
        let unit = self.hex4()?;
        let cp = if (0xD800..=0xDBFF).contains(&unit) {
            if self.bump() != Some('\\') || self.bump() != Some('u') {
                return Err(self.err("expected low surrogate"));
            }
            let low = self.hex4()?;
            if !(0xDC00..=0xDFFF).contains(&low) {
                return Err(self.err("invalid low surrogate"));
            }
            let u = 0x10000 + (((unit - 0xD800) << 10) | (low - 0xDC00));
            char::from_u32(u).ok_or_else(|| self.err("invalid unicode scalar"))?
        } else if (0xDC00..=0xDFFF).contains(&unit) {
            return Err(self.err("lone low surrogate"));
        } else {
            char::from_u32(unit).ok_or_else(|| self.err("invalid unicode scalar"))?
        };
        Ok(cp)
    }

    fn hex4(&mut self) -> Result<u32, JsonParseError> {
        let mut v = 0u32;
        for _ in 0..4 {
            let c = self.bump().ok_or_else(|| self.err("truncated unicode escape"))?;
            let d = match c {
                '0'..='9' => c as u32 - '0' as u32,
                'a'..='f' => c as u32 - 'a' as u32 + 10,
                'A'..='F' => c as u32 - 'A' as u32 + 10,
                _ => return Err(self.err("bad unicode escape")),
            };
            v = (v << 4) | d;
        }
        Ok(v)
    }

    fn parse_number(&mut self) -> Result<Json, JsonParseError> {
        let start = self.i;
        if self.peek() == Some('-') {
            self.bump();
        }
        match self.peek() {
            Some('0') => {
                self.bump();
                if matches!(self.peek(), Some('0'..='9')) {
                    return Err(self.err("leading zero"));
                }
            }
            Some('1'..='9') => {
                self.bump();
                while matches!(self.peek(), Some('0'..='9')) {
                    self.bump();
                }
            }
            _ => return Err(self.err("invalid number")),
        }
        let mut is_float = false;
        if self.peek() == Some('.') {
            is_float = true;
            self.bump();
            if !matches!(self.peek(), Some('0'..='9')) {
                return Err(self.err("invalid number"));
            }
            while matches!(self.peek(), Some('0'..='9')) {
                self.bump();
            }
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            is_float = true;
            self.bump();
            if matches!(self.peek(), Some('+' | '-')) {
                self.bump();
            }
            if !matches!(self.peek(), Some('0'..='9')) {
                return Err(self.err("invalid number"));
            }
            while matches!(self.peek(), Some('0'..='9')) {
                self.bump();
            }
        }
        let lit = &self.input[start..self.i];
        if is_float {
            let n: f64 = lit.parse().map_err(|_| self.err("invalid number"))?;
            if !n.is_finite() {
                return Err(self.err("number out of range"));
            }
            Ok(Json::Float(n))
        } else if lit.starts_with('-') {
            let n: i64 = lit.parse().map_err(|_| self.err("integer out of range"))?;
            Ok(Json::Int(n))
        } else if let Ok(n) = lit.parse::<i64>() {
            Ok(Json::Int(n))
        } else if let Ok(n) = lit.parse::<u64>() {
            Ok(Json::UInt(n))
        } else {
            Err(self.err("integer out of range"))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_roundtrip_object_array_string_escapes() {
        let src = r#"{"s":"say \"hi\\n\"\n\u0041","n":-7,"arr":[true,null,false],"z":null}"#;
        let first = Json::parse(src).expect("parse");
        let again = Json::parse(&first.to_string_compact()).expect("reparse");
        assert_eq!(first, again);

        assert_eq!(first.get("n").and_then(|v| v.as_i64()), Some(-7));
        assert_eq!(first.get("n").and_then(|v| v.as_u64()), None);
        assert_eq!(first.get("z").map(|v| matches!(v, Json::Null)), Some(true));
        let arr = first.get("arr").and_then(|v| v.as_array()).expect("arr");
        assert_eq!(arr.len(), 3);
        assert_eq!(arr[0].as_bool(), Some(true));
        assert!(matches!(arr[1], Json::Null));
        assert_eq!(arr[2].as_bool(), Some(false));
        assert_eq!(
            first.get("s").and_then(|v| v.as_str()),
            Some("say \"hi\\n\"\nA")
        );
        assert!(first.as_object().is_some());
        assert!(first.as_array().is_none());
        assert!(first.as_str().is_none());
    }

    #[test]
    fn parse_numbers_int_uint_float() {
        let zero = Json::parse("0").unwrap();
        assert_eq!(zero, Json::Int(0));
        assert_eq!(zero.as_i64(), Some(0));
        assert_eq!(zero.as_u64(), Some(0));

        let neg = Json::parse("-7").unwrap();
        assert_eq!(neg, Json::Int(-7));
        assert_eq!(neg.as_i64(), Some(-7));
        assert_eq!(neg.as_u64(), None);

        let big = Json::parse("9223372036854775808").unwrap();
        assert_eq!(big, Json::UInt(9223372036854775808));
        assert_eq!(big.as_i64(), None);
        assert_eq!(big.as_u64(), Some(9223372036854775808));

        let frac = Json::parse("1.5").unwrap();
        assert_eq!(frac, Json::Float(1.5));
        assert_eq!(frac.as_i64(), None);
        assert_eq!(frac.as_u64(), None);

        let exp = Json::parse("2e3").unwrap();
        assert_eq!(exp, Json::Float(2000.0));
        assert_eq!(exp.as_i64(), None);
        assert_eq!(exp.as_u64(), None);
    }

    #[test]
    fn parse_rejects_trailing_junk_and_bad_input() {
        let cases = ["true trailing", "", "{", "[1,]", "'x'"];
        for src in cases {
            let err = Json::parse(src).expect_err(src);
            assert!(!err.message.is_empty(), "{src}");
            // Empty input is offset 0; every other rejection is past the start
            // or still reports a concrete offset (including 0 for a bad first byte).
            if !src.is_empty() {
                assert!(err.offset <= src.len(), "{src} offset {}", err.offset);
            }
        }
        let junk = Json::parse("true trailing").unwrap_err();
        assert!(junk.offset > 0);
        assert!(junk.message.contains("trailing"));
    }

    #[test]
    fn write_bounds_deep_recursion_without_stack_overflow() {
        let mut deep = Json::Int(42);
        for _ in 0..(MAX_JSON_DEPTH + 10) {
            deep = Json::Array(vec![deep]);
        }
        let compact = deep.to_string_compact();
        assert!(compact.contains("null"));
        let pretty = deep.to_string_pretty();
        assert!(pretty.contains("null"));
    }
}
