use std::collections::HashMap;
use std::fmt;

/// Compact interned identifier handle.
///
/// Regular VHDL identifiers are canonicalized to lowercase ASCII (`r_Count` == `r_count`),
/// while VHDL extended identifiers (`\r_Count\`) retain exact case sensitivity per IEEE 1076.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct Symbol(pub u32);

impl fmt::Debug for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Sym({})", self.0)
    }
}

#[derive(Clone, Debug, Default)]
pub struct SymbolInterner {
    map: HashMap<String, Symbol>,
    canonical: Vec<String>,
    display: Vec<String>,
}

impl SymbolInterner {
    pub fn new() -> Self {
        Self::default()
    }

    /// Intern a VHDL identifier following IEEE 1076 case rules.
    /// Extended identifiers (`\...\`) are case-sensitive; regular identifiers are ASCII case-folded.
    pub fn intern_vhdl(&mut self, raw: &str) -> Symbol {
        let key = canonicalize_vhdl(raw);
        if let Some(&sym) = self.map.get(&key) {
            return sym;
        }
        let sym = Symbol(self.canonical.len() as u32);
        self.canonical.push(key.clone());
        self.display.push(raw.to_owned());
        self.map.insert(key, sym);
        sym
    }

    /// Intern an exact string (already canonicalized or case-sensitive).
    pub fn intern_exact(&mut self, exact: &str) -> Symbol {
        if let Some(&sym) = self.map.get(exact) {
            return sym;
        }
        let sym = Symbol(self.canonical.len() as u32);
        let owned = exact.to_owned();
        self.canonical.push(owned.clone());
        self.display.push(owned.clone());
        self.map.insert(owned, sym);
        sym
    }

    /// Canonical lowercase name (or exact `\...\`).
    pub fn resolve(&self, sym: Symbol) -> &str {
        &self.canonical[sym.0 as usize]
    }

    /// First-seen original casing for human diagnostics and enum display.
    pub fn display(&self, sym: Symbol) -> &str {
        &self.display[sym.0 as usize]
    }

    pub fn lookup_vhdl(&self, raw: &str) -> Option<Symbol> {
        let key = canonicalize_vhdl(raw);
        self.map.get(&key).copied()
    }
}

pub fn canonicalize_vhdl(raw: &str) -> String {
    if raw.starts_with('\\') && raw.ends_with('\\') && raw.len() >= 2 {
        raw.to_owned()
    } else {
        raw.to_ascii_lowercase()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn case_folding_respects_extended_identifiers() {
        let mut interner = SymbolInterner::new();
        let a = interner.intern_vhdl("r_Rx_State");
        let b = interner.intern_vhdl("R_RX_STATE");
        assert_eq!(a, b);
        assert_eq!(interner.resolve(a), "r_rx_state");
        assert_eq!(interner.display(a), "r_Rx_State");

        let e1 = interner.intern_vhdl(r"\Clk_A\");
        let e2 = interner.intern_vhdl(r"\clk_a\");
        assert_ne!(e1, e2);
    }
}
