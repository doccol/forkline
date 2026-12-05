use std::fmt;

/// Unique identifier for a source file in a [`crate::SourceDb`].
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Default)]
pub struct FileId(pub u32);

impl FileId {
    pub const SYNTHETIC: FileId = FileId(u32::MAX);

    pub fn is_synthetic(self) -> bool {
        self == Self::SYNTHETIC
    }
}

impl fmt::Debug for FileId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_synthetic() {
            write!(f, "FileId(SYNTHETIC)")
        } else {
            write!(f, "FileId({})", self.0)
        }
    }
}

/// Half-open byte range `[start, end)` within a source file.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Default)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub const DUMMY: Span = Span {
        file: FileId::SYNTHETIC,
        start: 0,
        end: 0,
    };

    pub const fn new(file: FileId, start: u32, end: u32) -> Self {
        Self { file, start, end }
    }

    pub const fn merge(self, other: Span) -> Span {
        if self.file.0 == FileId::SYNTHETIC.0 && self.start == 0 && self.end == 0 {
            return other;
        }
        if other.file.0 == FileId::SYNTHETIC.0 && other.start == 0 && other.end == 0 {
            return self;
        }
        if self.file.0 != other.file.0 {
            return self;
        }
        let start = if self.start < other.start {
            self.start
        } else {
            other.start
        };
        let end = if self.end > other.end {
            self.end
        } else {
            other.end
        };
        Span {
            file: self.file,
            start,
            end,
        }
    }

    pub const fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }
}

impl fmt::Debug for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}:{}..{}", self.file, self.start, self.end)
    }
}

/// 1-based line and column coordinate.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct LineCol {
    pub line: u32,
    pub col: u32,
}

/// Precomputed line-start byte offsets for O(log N) byte-offset -> line/col mapping.
#[derive(Clone, Debug)]
pub struct LineIndex {
    starts: Vec<u32>,
}

impl Default for LineIndex {
    fn default() -> Self {
        Self { starts: vec![0] }
    }
}

impl LineIndex {
    pub fn new(text: &str) -> Self {
        let mut starts = vec![0u32];
        for (idx, b) in text.bytes().enumerate() {
            if b == b'\n' {
                starts.push((idx + 1) as u32);
            }
        }
        Self { starts }
    }

    pub fn line_col(&self, offset: u32) -> LineCol {
        let line_idx = match self.starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.starts.get(line_idx).copied().unwrap_or(0);
        LineCol {
            line: (line_idx as u32) + 1,
            col: offset.saturating_sub(line_start) + 1,
        }
    }

    pub fn line_count(&self) -> usize {
        self.starts.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_index_maps_offsets() {
        let idx = LineIndex::new("abc\ndef\nghi");
        assert_eq!(idx.line_col(0), LineCol { line: 1, col: 1 });
        assert_eq!(idx.line_col(2), LineCol { line: 1, col: 3 });
        assert_eq!(idx.line_col(4), LineCol { line: 2, col: 1 });
        assert_eq!(idx.line_col(9), LineCol { line: 3, col: 2 });
    }

    #[test]
    fn default_line_index_and_dummy_span_merge_are_safe() {
        let idx = LineIndex::default();
        assert_eq!(idx.line_count(), 1);
        assert_eq!(idx.line_col(0), LineCol { line: 1, col: 1 });
        assert_eq!(idx.line_col(5), LineCol { line: 1, col: 6 });

        let real = Span::new(FileId(0), 10, 20);
        assert_eq!(Span::DUMMY.merge(real), real);
        assert_eq!(real.merge(Span::DUMMY), real);
        assert_eq!(Span::DUMMY.merge(Span::DUMMY), Span::DUMMY);
    }
}
