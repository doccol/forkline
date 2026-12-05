pub mod diag;
pub mod fast_hash;
pub mod json;
pub mod sha256;
pub mod source;
pub mod span;
pub mod symbol;

pub use diag::{DiagBag, Diagnostic, Severity};
pub use fast_hash::{FastBuildHasher, FastHashMap, FastHashSet, FxHasher};
pub use json::Json;
pub use sha256::{Sha256, sha256_bytes, sha256_file, sha256_hex};
pub use source::{SourceDb, SourceFile};
pub use span::{FileId, LineCol, LineIndex, Span};
pub use symbol::{Symbol, SymbolInterner, canonicalize_vhdl};

/// VHDL language standard mode (2008 primary, 2019 forward-compatible hook).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Default)]
pub enum VhdlStd {
    #[default]
    Vhdl2008,
    Vhdl2019,
}
