use crate::source::SourceDb;
use crate::span::Span;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: &'static str,
    pub span: Span,
    pub message: String,
    pub fix_hint: Option<String>,
}

impl Diagnostic {
    pub fn error(code: &'static str, span: Span, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Error,
            code,
            span,
            message: message.into(),
            fix_hint: None,
        }
    }

    pub fn warning(code: &'static str, span: Span, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Warning,
            code,
            span,
            message: message.into(),
            fix_hint: None,
        }
    }

    pub fn with_fix(mut self, hint: impl Into<String>) -> Self {
        self.fix_hint = Some(hint.into());
        self
    }

    pub fn format(&self, db: &SourceDb) -> String {
        let loc = match db.location(self.span) {
            Some((path, lc)) => format!("{}:{}:{}", path.display(), lc.line, lc.col),
            None => "<synthetic>".to_owned(),
        };
        let mut out = format!(
            "{}: {}[{}]: {}",
            loc,
            self.severity.as_str(),
            self.code,
            self.message
        );
        if let Some(fix) = &self.fix_hint {
            out.push_str("\n  FIX: ");
            out.push_str(fix);
        }
        out
    }
}

#[derive(Clone, Debug, Default)]
pub struct DiagBag {
    items: Vec<Diagnostic>,
}

impl DiagBag {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, diag: Diagnostic) {
        self.items.push(diag);
    }

    pub fn extend(&mut self, other: DiagBag) {
        self.items.extend(other.items);
    }

    pub fn error(&mut self, code: &'static str, span: Span, msg: impl Into<String>) {
        self.items.push(Diagnostic::error(code, span, msg));
    }

    pub fn warning(&mut self, code: &'static str, span: Span, msg: impl Into<String>) {
        self.items.push(Diagnostic::warning(code, span, msg));
    }

    pub fn has_errors(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Error)
    }

    pub fn error_count(&self) -> usize {
        self.items
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count()
    }

    pub fn items(&self) -> &[Diagnostic] {
        &self.items
    }
}
