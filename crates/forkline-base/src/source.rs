use std::path::{Path, PathBuf};

use crate::span::{FileId, LineCol, LineIndex, Span};

#[derive(Clone, Debug)]
pub struct SourceFile {
    pub id: FileId,
    pub path: PathBuf,
    pub text: String,
    pub lines: LineIndex,
}

impl SourceFile {
    pub fn new(id: FileId, path: PathBuf, text: String) -> Self {
        let lines = LineIndex::new(&text);
        Self {
            id,
            path,
            text,
            lines,
        }
    }

    pub fn line_col(&self, offset: u32) -> LineCol {
        self.lines.line_col(offset)
    }

    pub fn slice(&self, span: Span) -> &str {
        if span.file.is_synthetic() {
            return "";
        }
        let mut start = (span.start as usize).min(self.text.len());
        while start > 0 && !self.text.is_char_boundary(start) {
            start -= 1;
        }
        let mut end = (span.end as usize).min(self.text.len()).max(start);
        while end < self.text.len() && !self.text.is_char_boundary(end) {
            end += 1;
        }
        &self.text[start..end]
    }
}

#[derive(Clone, Debug, Default)]
pub struct SourceDb {
    files: Vec<SourceFile>,
}

impl SourceDb {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_file(&mut self, path: impl Into<PathBuf>, text: String) -> FileId {
        let id = FileId(self.files.len() as u32);
        self.files.push(SourceFile::new(id, path.into(), text));
        id
    }

    /// NVC-style source snippet for a runtime diagnostic:
    /// `    > file:16`, `    |`, ` 16 | <line>`, `    | <spaces>^^^^` (span clipped to its first line).
    pub fn snippet_lines(&self, span: Span) -> Vec<String> {
        let Some(f) = self.get(span.file) else {
            return Vec::new();
        };
        if span.file.is_synthetic() || span.start as usize > f.text.len() {
            return Vec::new();
        }
        let lc = f.line_col(span.start);
        let line_start = span.start as usize - (lc.col as usize - 1);
        let line_end = f.text[line_start..]
            .find('\n')
            .map_or(f.text.len(), |i| line_start + i);
        let line = f.text[line_start..line_end].trim_end_matches('\r');
        let start = (span.start as usize - line_start).min(line.len());
        let end = (span.end as usize).clamp(span.start as usize, line_end) - line_start;
        let end = end.min(line.len()).max(start + 1);
        let num = lc.line.to_string();
        let w = (num.len() + 1).max(2);
        let pad: String = line[..start]
            .chars()
            .map(|c| if c == '\t' { '\t' } else { ' ' })
            .collect();
        let carets = "^".repeat(line[start..end].chars().count().max(1));
        vec![
            format!("{:w$} > {}:{}", "", f.path.display(), lc.line, w = w),
            format!("{:w$} |", "", w = w),
            format!("{num:>w$} | {line}", w = w),
            format!("{:w$} | {pad}{carets}", "", w = w),
        ]
    }

    /// If `ident` appears on the span's source line, shrink the span to that
    /// identifier (NVC points `for variable R` / `for signal I` at the name).
    pub fn tighten_span_to_ident(&self, span: Span, ident: &str) -> Span {
        let Some(f) = self.get(span.file) else {
            return span;
        };
        if ident.is_empty() || span.file.is_synthetic() || span.start as usize > f.text.len() {
            return span;
        }
        let lc = f.line_col(span.start);
        let line_start = span.start as usize - (lc.col as usize - 1);
        let line_end = f.text[line_start..]
            .find('\n')
            .map_or(f.text.len(), |i| line_start + i);
        let line = &f.text[line_start..line_end];
        let want = ident.to_ascii_lowercase();
        let lower = line.to_ascii_lowercase();
        let mut search = 0;
        while let Some(rel) = lower[search..].find(&want) {
            let at = search + rel;
            let before_ok = at == 0
                || !lower.as_bytes()[at - 1].is_ascii_alphanumeric()
                    && lower.as_bytes()[at - 1] != b'_';
            let after = at + want.len();
            let after_ok = after >= lower.len()
                || !lower.as_bytes()[after].is_ascii_alphanumeric()
                    && lower.as_bytes()[after] != b'_';
            if before_ok && after_ok {
                let start = (line_start + at) as u32;
                let end = start + ident.len() as u32;
                return Span::new(span.file, start, end);
            }
            search = at + 1;
        }
        span
    }

    pub fn load_file(&mut self, path: impl AsRef<Path>) -> std::io::Result<FileId> {
        let path = path.as_ref();
        let bytes = std::fs::read(path)?;
        // Handle UTF-8 or Latin-1/Windows-1252 VHDL comments cleanly without failing on legacy files.
        let text = match String::from_utf8(bytes) {
            Ok(s) => s,
            Err(e) => e.into_bytes().into_iter().map(|b| b as char).collect(),
        };
        Ok(self.add_file(path.to_path_buf(), text))
    }

    pub fn get(&self, id: FileId) -> Option<&SourceFile> {
        if id.is_synthetic() {
            return None;
        }
        self.files.get(id.0 as usize)
    }

    pub fn files(&self) -> &[SourceFile] {
        &self.files
    }

    pub fn location(&self, span: Span) -> Option<(&Path, LineCol)> {
        let file = self.get(span.file)?;
        Some((file.path.as_path(), file.line_col(span.start)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slice_handles_mid_char_and_synthetic_spans_safely() {
        let sf = SourceFile::new(FileId(0), PathBuf::from("t.vhd"), "aµb".to_owned());
        // 'µ' is 2 bytes at 1..3; byte 2 is mid-character.
        assert_eq!(sf.slice(Span::DUMMY), "");
        assert_eq!(sf.slice(Span::new(FileId(0), 2, 2)), "µ");
        assert_eq!(sf.slice(Span::new(FileId(0), 0, 999)), "aµb");
        assert_eq!(sf.slice(Span::new(FileId(0), 10, 5)), "");
    }

    #[test]
    fn snippet_lines_match_nvc_layout() {
        let mut db = SourceDb::new();
        let mut text = String::new();
        for i in 1..16 {
            text.push_str(&format!("-- line {i}\n"));
        }
        text.push_str("        (i1, i0) := x(4 downto i1);                -- Error\n");
        let off = text.find("x(4").unwrap() as u32;
        let id = db.add_file("bounds35.vhd", text);
        let got = db.snippet_lines(Span::new(id, off, off + 14));
        assert_eq!(
            got,
            vec![
                "    > bounds35.vhd:16".to_owned(),
                "    |".to_owned(),
                " 16 |         (i1, i0) := x(4 downto i1);                -- Error".to_owned(),
                "    |                     ^^^^^^^^^^^^^^".to_owned(),
            ]
        );
        // One-digit line uses NVC's two-column number (` 2 |`) and three-space gutter.
        let id2 = db.add_file("t.vhd", "a\n\tb := c;\n".to_owned());
        let got = db.snippet_lines(Span::new(id2, 8, 9));
        assert_eq!(got[2], " 2 | \tb := c;");
        assert_eq!(got[3], "   | \t     ^");
        // Line 123: gutter grows to four columns.
        let id3 = db.add_file("u.vhd", "\n".repeat(122) + "xyz\n");
        let got = db.snippet_lines(Span::new(id3, 122, 125));
        assert_eq!(got[1], "     |");
        assert_eq!(got[2], " 123 | xyz");
        assert_eq!(got[3], "     | ^^^");
        assert!(db.snippet_lines(Span::DUMMY).is_empty());
    }
}
