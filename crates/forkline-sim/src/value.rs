use std::ops::{Deref, DerefMut};

use forkline_elab::{SignalInfo, ValueLayout};
use forkline_hir::Dir;

/// IEEE 1164 9-state logic value packed in 1 byte.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
#[repr(u8)]
pub enum Logic9 {
    U = 0,
    X = 1,
    Zero = 2,
    One = 3,
    Z = 4,
    W = 5,
    L = 6,
    H = 7,
    Dash = 8,
}

impl Logic9 {
    #[inline(always)]
    pub fn from_byte(b: u8) -> Self {
        match b {
            0 => Logic9::U,
            1 => Logic9::X,
            2 => Logic9::Zero,
            3 => Logic9::One,
            4 => Logic9::Z,
            5 => Logic9::W,
            6 => Logic9::L,
            7 => Logic9::H,
            8 => Logic9::Dash,
            _ => Logic9::U,
        }
    }

    #[inline(always)]
    pub fn from_char(c: char) -> Option<Self> {
        match c.to_ascii_uppercase() {
            'U' => Some(Logic9::U),
            'X' => Some(Logic9::X),
            '0' => Some(Logic9::Zero),
            '1' => Some(Logic9::One),
            'Z' => Some(Logic9::Z),
            'W' => Some(Logic9::W),
            'L' => Some(Logic9::L),
            'H' => Some(Logic9::H),
            '-' => Some(Logic9::Dash),
            _ => None,
        }
    }

    #[inline(always)]
    pub fn to_char(self) -> char {
        match self {
            Logic9::U => 'U',
            Logic9::X => 'X',
            Logic9::Zero => '0',
            Logic9::One => '1',
            Logic9::Z => 'Z',
            Logic9::W => 'W',
            Logic9::L => 'L',
            Logic9::H => 'H',
            Logic9::Dash => '-',
        }
    }

    #[inline(always)]
    pub fn to_x01(self) -> Self {
        match self {
            Logic9::Zero | Logic9::L => Logic9::Zero,
            Logic9::One | Logic9::H => Logic9::One,
            _ => Logic9::X,
        }
    }

    #[inline(always)]
    pub fn to_01(self) -> Self {
        match self {
            Logic9::One | Logic9::H => Logic9::One,
            _ => Logic9::Zero,
        }
    }

    #[inline(always)]
    pub fn is_x(self) -> bool {
        !matches!(self, Logic9::Zero | Logic9::One | Logic9::L | Logic9::H)
    }

    #[inline(always)]
    #[allow(clippy::should_implement_trait)]
    pub fn not(self) -> Self {
        match self {
            Logic9::U => Logic9::U,
            Logic9::Zero | Logic9::L => Logic9::One,
            Logic9::One | Logic9::H => Logic9::Zero,
            _ => Logic9::X,
        }
    }

    #[inline(always)]
    pub fn and(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Logic9::Zero | Logic9::L, _) | (_, Logic9::Zero | Logic9::L) => Logic9::Zero,
            (Logic9::One | Logic9::H, Logic9::One | Logic9::H) => Logic9::One,
            (Logic9::U, _) | (_, Logic9::U) => Logic9::U,
            _ => Logic9::X,
        }
    }

    #[inline(always)]
    pub fn or(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Logic9::One | Logic9::H, _) | (_, Logic9::One | Logic9::H) => Logic9::One,
            (Logic9::Zero | Logic9::L, Logic9::Zero | Logic9::L) => Logic9::Zero,
            (Logic9::U, _) | (_, Logic9::U) => Logic9::U,
            _ => Logic9::X,
        }
    }

    #[inline(always)]
    pub fn xor(self, rhs: Self) -> Self {
        match (self.to_x01(), rhs.to_x01()) {
            (Logic9::Zero, Logic9::Zero) | (Logic9::One, Logic9::One) => Logic9::Zero,
            (Logic9::Zero, Logic9::One) | (Logic9::One, Logic9::Zero) => Logic9::One,
            _ => {
                if self == Logic9::U || rhs == Logic9::U {
                    Logic9::U
                } else {
                    Logic9::X
                }
            }
        }
    }

    #[inline(always)]
    pub fn flip_01(self) -> Self {
        match self {
            Logic9::Zero | Logic9::L => Logic9::One,
            Logic9::One | Logic9::H => Logic9::Zero,
            other => other,
        }
    }

    /// Exact IEEE Std 1164 `resolution_table(a, b)` for multi-driver `std_logic` nets.
    #[inline(always)]
    pub const fn resolve(self, rhs: Self) -> Self {
        use Logic9::*;
        // Order: U(0), X(1), 0(2), 1(3), Z(4), W(5), L(6), H(7), -(8)
        const TABLE: [[Logic9; 9]; 9] = [
            //   U    X    0    1    Z    W    L    H    -
            [U, U, U, U, U, U, U, U, U], // U
            [U, X, X, X, X, X, X, X, X], // X
            [U, X, Zero, X, Zero, Zero, Zero, Zero, X], // 0
            [U, X, X, One, One, One, One, One, X], // 1
            [U, X, Zero, One, Z, W, L, H, X], // Z
            [U, X, Zero, One, W, W, W, W, X], // W
            [U, X, Zero, One, L, W, L, W, X], // L
            [U, X, Zero, One, H, W, W, H, X], // H
            [U, X, X, X, X, X, X, X, X], // -
        ];
        TABLE[self as usize][rhs as usize]
    }
}

/// Sentinel byte in a per-process driver buffer indicating that this process does not drive
/// that particular sub-element of a composite vector signal (IEEE 1076-2008 §14.7.2).
pub const UNDRIVEN_DRV_BYTE: u8 = 0xFF;

/// Fold multiple active IEEE 1164 logic drivers byte-by-byte into one resolved value.
pub fn resolve_logic_drivers(drivers: &[(u32, SmallBytes)], width: usize) -> SmallBytes {
    resolve_logic_drivers_with_fallback(drivers, &[], width)
}

/// Resolve multiple IEEE 1164 drivers byte-by-byte, ignoring `UNDRIVEN_DRV_BYTE` slots from
/// sub-element drivers and preserving `fallback[i]` for elements with no active driver.
pub fn resolve_logic_drivers_with_fallback(
    drivers: &[(u32, SmallBytes)],
    fallback: &[u8],
    width: usize,
) -> SmallBytes {
    let mut out = SmallBytes::from_slice(&vec![Logic9::Z as u8; width]);
    let mut driven = [false; 64];
    let mut driven_heap: Vec<bool> = if width > 64 {
        vec![false; width]
    } else {
        Vec::new()
    };
    for (_, drv) in drivers {
        let n = width.min(drv.len());
        for i in 0..n {
            let raw = drv[i];
            if raw == UNDRIVEN_DRV_BYTE {
                continue;
            }
            let b = Logic9::from_byte(raw);
            let was_driven = if width <= 64 {
                let d = driven[i];
                driven[i] = true;
                d
            } else {
                let d = driven_heap[i];
                driven_heap[i] = true;
                d
            };
            out[i] = if was_driven {
                Logic9::from_byte(out[i]).resolve(b) as u8
            } else {
                b as u8
            };
        }
    }
    for i in 0..width {
        let is_drv = if width <= 64 {
            driven[i]
        } else {
            driven_heap[i]
        };
        if !is_drv && i < fallback.len() {
            out[i] = fallback[i];
        }
    }
    out
}

/// Zero-allocation inline bit vector for all ≤64-bit VHDL vectors (spills to `Vec` only above 64 bits).
#[derive(Clone, Debug)]
pub enum SmallBits {
    Inline { buf: [Logic9; 64], len: u8 },
    Heap(Vec<Logic9>),
}

impl SmallBits {
    #[inline]
    pub fn new() -> Self {
        Self::Inline {
            buf: [Logic9::Zero; 64],
            len: 0,
        }
    }

    #[inline]
    pub fn filled(val: Logic9, len: usize) -> Self {
        if len <= 64 {
            Self::Inline {
                buf: [val; 64],
                len: len as u8,
            }
        } else {
            Self::Heap(vec![val; len])
        }
    }

    #[inline]
    pub fn from_slice(s: &[Logic9]) -> Self {
        if s.len() <= 64 {
            let mut buf = [Logic9::Zero; 64];
            buf[..s.len()].copy_from_slice(s);
            Self::Inline {
                buf,
                len: s.len() as u8,
            }
        } else {
            Self::Heap(s.to_vec())
        }
    }

    #[inline]
    pub fn from_bytes(s: &[u8]) -> Self {
        if s.len() <= 64 {
            let mut buf = [Logic9::Zero; 64];
            for (d, &b) in buf.iter_mut().zip(s.iter()) {
                *d = Logic9::from_byte(b);
            }
            Self::Inline {
                buf,
                len: s.len() as u8,
            }
        } else {
            Self::Heap(s.iter().map(|&b| Logic9::from_byte(b)).collect())
        }
    }

    #[inline]
    pub fn push(&mut self, v: Logic9) {
        match self {
            SmallBits::Inline { buf, len } if (*len as usize) < 64 => {
                buf[*len as usize] = v;
                *len += 1;
            }
            SmallBits::Inline { buf, len } => {
                let mut vec = Vec::with_capacity(65);
                vec.extend_from_slice(&buf[..*len as usize]);
                vec.push(v);
                *self = SmallBits::Heap(vec);
            }
            SmallBits::Heap(vec) => vec.push(v),
        }
    }

    #[inline]
    pub fn extend_from_slice(&mut self, extra: &[Logic9]) {
        match self {
            SmallBits::Inline { buf, len } if (*len as usize) + extra.len() <= 64 => {
                let l = *len as usize;
                buf[l..l + extra.len()].copy_from_slice(extra);
                *len = (l + extra.len()) as u8;
            }
            SmallBits::Inline { buf, len } => {
                let mut vec = Vec::with_capacity((*len as usize) + extra.len());
                vec.extend_from_slice(&buf[..*len as usize]);
                vec.extend_from_slice(extra);
                *self = SmallBits::Heap(vec);
            }
            SmallBits::Heap(vec) => vec.extend_from_slice(extra),
        }
    }
}

impl Default for SmallBits {
    fn default() -> Self {
        Self::new()
    }
}

impl Deref for SmallBits {
    type Target = [Logic9];
    #[inline(always)]
    fn deref(&self) -> &[Logic9] {
        match self {
            SmallBits::Inline { buf, len } => &buf[..*len as usize],
            SmallBits::Heap(v) => v.as_slice(),
        }
    }
}

impl DerefMut for SmallBits {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [Logic9] {
        match self {
            SmallBits::Inline { buf, len } => &mut buf[..*len as usize],
            SmallBits::Heap(v) => v.as_mut_slice(),
        }
    }
}

impl PartialEq for SmallBits {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.deref() == other.deref()
    }
}

impl Eq for SmallBits {}

/// Zero-allocation inline byte buffer for ≤64-byte signal delta updates (spills to `Vec` only for >64 B).
#[derive(Clone, Debug)]
pub enum SmallBytes {
    Inline { buf: [u8; 64], len: u8 },
    Heap(Vec<u8>),
}

impl SmallBytes {
    #[inline]
    pub fn zeroed(len: usize) -> Self {
        if len <= 64 {
            Self::Inline {
                buf: [0u8; 64],
                len: len as u8,
            }
        } else {
            Self::Heap(vec![0u8; len])
        }
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[u8] {
        self
    }

    #[inline]
    pub fn from_slice(s: &[u8]) -> Self {
        if s.len() <= 64 {
            let mut buf = [0u8; 64];
            buf[..s.len()].copy_from_slice(s);
            Self::Inline {
                buf,
                len: s.len() as u8,
            }
        } else {
            Self::Heap(s.to_vec())
        }
    }
}

impl Deref for SmallBytes {
    type Target = [u8];
    #[inline(always)]
    fn deref(&self) -> &[u8] {
        match self {
            SmallBytes::Inline { buf, len } => &buf[..*len as usize],
            SmallBytes::Heap(v) => v.as_slice(),
        }
    }
}

impl DerefMut for SmallBytes {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [u8] {
        match self {
            SmallBytes::Inline { buf, len } => &mut buf[..*len as usize],
            SmallBytes::Heap(v) => v.as_mut_slice(),
        }
    }
}

impl PartialEq for SmallBytes {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.deref() == other.deref()
    }
}

impl Eq for SmallBytes {}

#[derive(Clone, Debug, PartialEq)]
pub enum SimVal {
    Logic(Logic9),
    LogicVec {
        /// Stored left-to-right (index 0 = `left` = MSB for `downto`).
        bits: SmallBits,
        left: i64,
        dir: Dir,
        right: i64,
        signed: bool,
    },
    Int(i64),
    Real(f64),
    Bool(bool),
    TimeFs(i64),
    Enum(usize, String),
    Str(String),
    Line(String),
    Array {
        elems: Vec<SimVal>,
        left: i64,
        dir: Dir,
        right: i64,
    },
    /// Pointer-free access handle (`0` = `null`, `>= 1` indexes `SimState::heap`).
    Access(u32),
    /// Protected object instance handle (indexes `SimState::protected`).
    Protected(u32),
    /// Pass-by-reference VHDL `signal` formal parameter handle.
    SignalRef(forkline_elab::SigId),
    /// Pass-by-reference indexed element of a VHDL `signal` formal parameter (e.g. `w_M_Cs(0)`).
    SignalElemRef(forkline_elab::SigId, i64),
    /// Pass-by-reference selected/sliced subelement of a signal formal (`drive(r.y, 123)`).
    SignalSubRef(forkline_elab::SigId, usize, Box<ValueLayout>),
    /// Local or generic-mapped subprogram alias (`alias test_ok is test [character]`, `cmp_fn => "="`).
    SubprogSigAlias(
        forkline_base::Symbol,
        Option<Box<forkline_hir::AliasSignatureHir>>,
    ),
    /// Record value (field symbol -> field value).
    Record(Vec<(forkline_base::Symbol, SimVal)>),
    OthersLogic(Logic9),
    OthersVal(Box<SimVal>),
    Null,
}

impl SimVal {
    /// Visit every non-null access handle stored in this value (records/arrays included).
    pub fn for_each_access_id(&self, f: &mut impl FnMut(u32)) {
        match self {
            SimVal::Access(id) if *id != 0 => f(*id),
            SimVal::Array { elems, .. } => {
                for e in elems {
                    e.for_each_access_id(f);
                }
            }
            SimVal::Record(fields) => {
                for (_, e) in fields {
                    e.for_each_access_id(f);
                }
            }
            SimVal::OthersVal(inner) => inner.for_each_access_id(f),
            _ => {}
        }
    }

    /// Recursive 9-state unknown check (`'U'`, `'X'`, `'W'`, `'-'`) across scalars, vectors,
    /// arrays, and records — never inspects enum identifier strings or numeric digits.
    pub fn has_unknown_logic(&self) -> bool {
        match self {
            SimVal::Logic(l) | SimVal::OthersLogic(l) => {
                matches!(l, Logic9::U | Logic9::X | Logic9::W | Logic9::Dash)
            }
            SimVal::LogicVec { bits, .. } => bits
                .iter()
                .any(|l| matches!(l, Logic9::U | Logic9::X | Logic9::W | Logic9::Dash)),
            SimVal::Array { elems, .. } => elems.iter().any(SimVal::has_unknown_logic),
            SimVal::Record(fields) => fields.iter().any(|(_, v)| v.has_unknown_logic()),
            SimVal::OthersVal(inner) => inner.has_unknown_logic(),
            _ => false,
        }
    }

    #[inline]
    pub fn logic_vec(bits: SmallBits, signed: bool) -> Self {
        let len = bits.len() as i64;
        SimVal::LogicVec {
            bits,
            left: (len - 1).max(0),
            dir: Dir::Downto,
            right: 0,
            signed,
        }
    }

    #[inline]
    pub fn from_unsigned_int(val: u64, width: usize) -> Self {
        let mut bits = SmallBits::filled(Logic9::Zero, width);
        for i in 0..width {
            let bit_idx = width - 1 - i;
            if bit_idx < 64 && ((val >> bit_idx) & 1) != 0 {
                bits[i] = Logic9::One;
            }
        }
        Self::logic_vec(bits, false)
    }

    #[inline]
    pub fn from_signed_int(val: i64, width: usize) -> Self {
        let u = val as u64;
        let mut bits = SmallBits::filled(Logic9::Zero, width);
        for i in 0..width {
            let bit_idx = width - 1 - i;
            let bit = if bit_idx < 64 {
                ((u >> bit_idx) & 1) != 0
            } else {
                val < 0
            };
            if bit {
                bits[i] = Logic9::One;
            }
        }
        Self::logic_vec(bits, true)
    }

    pub fn from_bin_str(s: &str, signed: bool) -> Option<Self> {
        let mut bits = SmallBits::new();
        for c in s.chars() {
            if c == '_' {
                continue;
            }
            bits.push(Logic9::from_char(c)?);
        }
        Some(Self::logic_vec(bits, signed))
    }

    #[inline]
    pub fn to_int(&self) -> Option<i64> {
        match self {
            SimVal::Int(n) => Some(*n),
            SimVal::Bool(b) => Some(if *b { 1 } else { 0 }),
            SimVal::Logic(l) => match l.to_x01() {
                Logic9::Zero => Some(0),
                Logic9::One => Some(1),
                _ => None,
            },
            SimVal::LogicVec { bits, signed, .. } => bits_to_int(bits, *signed),
            SimVal::Enum(idx, _) => Some(*idx as i64),
            SimVal::TimeFs(t) => Some(*t),
            // A CHARACTER value (character literal / object): its position (code point).
            SimVal::Str(s) => {
                let mut it = s.chars();
                match (it.next(), it.next()) {
                    (Some(c), None) => Some(c as i64),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    #[inline]
    pub fn to_bool(&self) -> bool {
        match self {
            SimVal::Bool(b) => *b,
            SimVal::Logic(l) => matches!(l, Logic9::One | Logic9::H),
            SimVal::Int(n) => *n != 0,
            _ => false,
        }
    }

    pub fn to_bit_string(&self) -> String {
        match self {
            SimVal::Logic(l) => l.to_char().to_string(),
            SimVal::LogicVec { bits, .. } => bits.iter().map(|b| b.to_char()).collect(),
            SimVal::Bool(b) => if *b { "true" } else { "false" }.to_owned(),
            SimVal::Int(n) => n.to_string(),
            SimVal::Enum(_, name) => name.clone(),
            SimVal::Str(s) | SimVal::Line(s) => s.clone(),
            SimVal::TimeFs(t) => format!("{t} fs"),
            SimVal::Real(r) => r.to_string(),
            SimVal::OthersLogic(l) => l.to_char().to_string(),
            SimVal::OthersVal(v) => v.to_bit_string(),
            SimVal::Array { elems, .. } => {
                char_array_text(elems).unwrap_or_else(|| format!("[{} elems]", elems.len()))
            }
            SimVal::Access(0) | SimVal::Null => "null".to_owned(),
            SimVal::Access(id) => format!("access#{id}"),
            SimVal::Protected(id) => format!("protected#{id}"),
            SimVal::SignalRef(sid) => format!("sig#{}", sid.0),
            SimVal::SignalElemRef(sid, idx) => format!("sig#{}({idx})", sid.0),
            SimVal::SignalSubRef(sid, off, _) => format!("sig#{}+{off}", sid.0),
            SimVal::SubprogSigAlias(sym, _) => format!("subprog#{}", sym.0),
            SimVal::Record(fields) => format!("record({})", fields.len()),
        }
    }

    pub fn resize_vec(&self, new_width: usize) -> SimVal {
        match self {
            SimVal::LogicVec { bits, signed, .. } => {
                let sign_bit = bits.first().copied().unwrap_or(Logic9::Zero);
                let fill = if *signed { sign_bit } else { Logic9::Zero };
                let mut out = SmallBits::filled(fill, new_width);
                if *signed && new_width > 0 && new_width < bits.len() {
                    // IEEE 1076 numeric_std.resize(SIGNED, NEW_SIZE): preserve sign bit at MSB
                    // and copy the (new_width - 1) LSBs!
                    out[0] = sign_bit;
                    for i in 0..(new_width - 1) {
                        out[new_width - 1 - i] = bits[bits.len() - 1 - i];
                    }
                } else {
                    let take = bits.len().min(new_width);
                    for i in 0..take {
                        out[new_width - 1 - i] = bits[bits.len() - 1 - i];
                    }
                }
                SimVal::logic_vec(out, *signed)
            }
            SimVal::Int(n) => SimVal::from_unsigned_int(*n as u64, new_width),
            _ => self.clone(),
        }
    }
}

#[inline]
pub fn bits_to_int(bits: &[Logic9], signed: bool) -> Option<i64> {
    if bits.is_empty() {
        return Some(0);
    }
    let mut acc: u64 = 0;
    for &b in bits {
        acc = acc.wrapping_shl(1);
        match b.to_x01() {
            Logic9::Zero => {}
            Logic9::One => acc |= 1,
            _ => return None,
        }
    }
    if signed && bits.len() < 64 && matches!(bits[0].to_x01(), Logic9::One) {
        let mask = !((1u64 << bits.len()) - 1);
        Some((acc | mask) as i64)
    } else {
        Some(acc as i64)
    }
}


pub fn is_boolean_enum(variants: &[String]) -> bool {
    variants.len() == 2
        && variants[0].eq_ignore_ascii_case("false")
        && variants[1].eq_ignore_ascii_case("true")
}

/// Position of a CHARACTER control-literal name (`nul`..`usp`, `del`, `c128`..`c159`).
pub fn control_char_code(name: &str) -> Option<u32> {
    const CTRL: [&str; 32] = [
        "nul", "soh", "stx", "etx", "eot", "enq", "ack", "bel", "bs", "ht", "lf", "vt", "ff", "cr", "so", "si",
        "dle", "dc1", "dc2", "dc3", "dc4", "nak", "syn", "etb", "can", "em", "sub", "esc", "fsp", "gsp", "rsp",
        "usp",
    ];
    if !(2..=4).contains(&name.len()) {
        return None;
    }
    if let Some(i) = CTRL.iter().position(|c| c.eq_ignore_ascii_case(name)) {
        return Some(i as u32);
    }
    if name.eq_ignore_ascii_case("del") {
        return Some(127);
    }
    let b = name.as_bytes();
    if b.len() == 4 && (b[0] == b'c' || b[0] == b'C') {
        return name[1..].parse::<u32>().ok().filter(|n| (128..160).contains(n));
    }
    None
}

/// Text of an array whose elements are all character values (`Str` of one char or a
/// quoted character enumeration literal); `None` otherwise or when empty.
pub fn char_array_text(elems: &[SimVal]) -> Option<String> {
    if elems.is_empty() {
        return None;
    }
    let mut out = String::with_capacity(elems.len());
    for e in elems {
        let c = match e {
            SimVal::Str(s) if s.chars().count() == 1 => s.chars().next()?,
            SimVal::Enum(pos, name) => {
                let mut it = name.chars();
                match (it.next(), it.next(), it.next(), it.next()) {
                    (Some('\''), Some(c), Some('\''), None) => c,
                    // CHARACTER control literals (nul, soh, ..., del, c128..c159).
                    _ if (*pos < 32 || (127..160).contains(pos))
                        && (2..=4).contains(&name.len())
                        && name.chars().all(|c| c.is_ascii_alphanumeric()) =>
                    {
                        char::from(*pos as u8)
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        out.push(c);
    }
    Some(out)
}

/// Text of a string-typed array: all CHARACTER elements, or a concatenation of
/// character and string elements (a return aggregate such as
/// `('[', integer'image(n), ']')`).
pub fn string_array_text(elems: &[SimVal]) -> Option<String> {
    if elems.is_empty() {
        return Some(String::new());
    }
    if let Some(t) = char_array_text(elems) {
        return Some(t);
    }
    let mut out = String::new();
    for e in elems {
        match e {
            SimVal::Str(s) | SimVal::Line(s) => out.push_str(s),
            SimVal::Enum(..) => out.push_str(&char_array_text(std::slice::from_ref(e))?),
            SimVal::Array { elems: inner, .. } => out.push_str(&string_array_text(inner)?),
            _ => return None,
        }
    }
    Some(out)
}

/// Match a character / string literal such as `"1"`, `"'1'"`, or `"NOTE"` to an
/// enum variant (`"'0'"`, `"'1'"`, `"'@'"`, `"NOTE"`, …).
pub fn enum_index_from_literal(variants: &[String], s: &str) -> Option<usize> {
    // Do not `trim()` a one-character literal: space is a valid CHARACTER value
    // (`"16 characters OK"` was encoded as NULs at the spaces).
    // A single Latin-1 character is one Rust char but may be two UTF-8 bytes
    // (`character'val(233)` is U+00E9). Do not trim that, or space (`s.len()==1`
    // was the old ASCII-only test).
    let raw = if s.chars().count() == 1 { s } else { s.trim() };
    if raw.is_empty() {
        return None;
    }
    // A raw control character (e.g. from `esc & "ab"`, or C128..C159) maps to
    // its CHARACTER literal name.
    let mut it = raw.chars();
    if let (Some(c), None) = (it.next(), it.next())
        && ((c as u32) < 32 || (127..160).contains(&(c as u32)))
    {
        let code = c as u32;
        if let Some(i) = variants.iter().position(|v| control_char_code(v) == Some(code)) {
            return Some(i);
        }
    }
    let unquoted = raw.trim_matches('\'').trim_matches('"');
    let quoted = format!("'{unquoted}'");
    // Exact matches first: character literals are case-sensitive ('a' /= 'A'). The
    // character form wins over a same-spelled identifier (tc213: `(foo, a, 'a')`,
    // where 'a' is position 3, not the identifier `a`).
    if let Some(i) = variants.iter().position(|v| v == &quoted) {
        return Some(i);
    }
    if let Some(i) = variants.iter().position(|v| v == raw || v == unquoted) {
        return Some(i);
    }
    // Identifier enumeration literals are case-insensitive; never fold a character
    // literal (quoted, or a single non-identifier-forming character variant).
    if raw.starts_with('\'') {
        return None;
    }
    let is_char_variant = |v: &str| v.starts_with('\'') || v.chars().count() == 1;
    variants
        .iter()
        .position(|v| !is_char_variant(v) && (v.eq_ignore_ascii_case(raw) || v.eq_ignore_ascii_case(unquoted)))
}

/// Convert a character array to a canonical `SimVal::Str` payload when it is
/// empty or a 1-to-n ASCII string. Latin-1 and other contents stay as Array.
/// Cold: ordinary `string` formals already arrive as `SimVal::Str`.
#[cold]
#[inline(never)]
pub fn array_to_canonical_string(elems: &[SimVal]) -> Option<String> {
    if elems.is_empty() {
        return Some(String::new());
    }
    let t = char_array_text(elems)?;
    if t.chars().all(|c| (c as u32) < 128) {
        Some(t)
    } else {
        None
    }
}

/// Default initial bytes for a signal at t=0 before explicit initializers run.
pub fn write_default_bytes(sig: &SignalInfo, dst: &mut [u8]) {
    write_default_layout(&sig.layout, dst);
    if matches!(sig.layout, ValueLayout::Scalar { bytes: 8, .. }) && dst.len() >= 8
        && let Some((lo, hi)) = sig.scalar_range
            && (0 < lo || 0 > hi) {
                dst[..8].copy_from_slice(&lo.to_le_bytes());
            }
}

fn write_default_layout(layout: &ValueLayout, dst: &mut [u8]) {
    match layout {
        ValueLayout::Logic9 => {
            if !dst.is_empty() {
                dst[0] = Logic9::U as u8;
            }
        }
        ValueLayout::Enum { .. } => {
            dst.fill(0);
        }
        ValueLayout::Scalar {
            bytes, default_val, ..
        } => {
            dst.fill(0);
            if *bytes == 8 && dst.len() >= 8 && *default_val != 0 {
                dst[..8].copy_from_slice(&default_val.to_le_bytes());
            }
        }
        ValueLayout::Array {
            elem_bytes, elem, ..
        } => {
            if *elem_bytes > 0 {
                for chunk in dst.chunks_mut(*elem_bytes) {
                    write_default_layout(elem, chunk);
                }
            }
        }
        ValueLayout::Record { fields } => {
            for (_, off, fl) in fields {
                let end = (*off + fl.byte_size()).min(dst.len());
                if *off < end {
                    write_default_layout(fl, &mut dst[*off..end]);
                }
            }
        }
    }
}

/// Decode a signal's current value directly from its slice in `SimState::effective`.
#[inline]
pub fn decode_signal(sig: &SignalInfo, bytes: &[u8]) -> SimVal {
    decode_layout(&sig.layout, sig.is_boolean, sig.is_signed, bytes, None)
}

/// Decode a signal including `ValueLayout::Record` field symbols using `interner`.
#[inline]
pub fn decode_signal_with_interner(
    sig: &SignalInfo,
    bytes: &[u8],
    interner: &forkline_base::SymbolInterner,
) -> SimVal {
    decode_layout(&sig.layout, sig.is_boolean, sig.is_signed, bytes, Some(interner))
}

#[inline]
pub fn is_bit_enum(variants: &[String]) -> bool {
    variants.len() == 2 && variants[0] == "'0'" && variants[1] == "'1'"
}

fn is_character_enum(variants: &[String]) -> bool {
    // STANDARD.CHARACTER: control names `nul`..`usp`, graphic `' '`..`'~'`, `del`
    // (128 or 256 literals). The first literal is the identifier `nul`, not `'\0'`.
    variants.first().map(|v| v.as_str()) == Some("nul") && variants.iter().any(|v| v == "'A'")
}

fn char_from_enum_index(idx: u8) -> char {
    char::from_u32(idx as u32).unwrap_or('\0')
}

pub(crate) fn decode_layout(
    layout: &ValueLayout,
    is_boolean: bool,
    is_signed: bool,
    bytes: &[u8],
    interner: Option<&forkline_base::SymbolInterner>,
) -> SimVal {
    match layout {
        ValueLayout::Logic9 => SimVal::Logic(Logic9::from_byte(bytes.first().copied().unwrap_or(0))),
        ValueLayout::Enum { variants } => {
            let idx = bytes.first().copied().unwrap_or(0) as usize;
            if is_boolean {
                SimVal::Bool(idx != 0)
            } else if is_bit_enum(variants) {
                SimVal::Logic(if idx != 0 { Logic9::One } else { Logic9::Zero })
            } else {
                let name = variants.get(idx).cloned().unwrap_or_default();
                SimVal::Enum(idx, name)
            }
        }
        ValueLayout::Scalar { bits: 53, .. } => {
            let mut arr = [0u8; 8];
            let n = bytes.len().min(8);
            arr[..n].copy_from_slice(&bytes[..n]);
            SimVal::Real(f64::from_bits(u64::from_le_bytes(arr)))
        }
        // Physical types (IEEE time, etc.) use a 64-bit scalar layout in femtoseconds.
        // Decoding them as `Int` breaks `time` formals/actuals and conversion functions.
        ValueLayout::Scalar { bits: 64, .. } => {
            let mut arr = [0u8; 8];
            let n = bytes.len().min(8);
            arr[..n].copy_from_slice(&bytes[..n]);
            SimVal::TimeFs(i64::from_le_bytes(arr))
        }
        ValueLayout::Scalar { .. } => {
            let mut arr = [0u8; 8];
            let n = bytes.len().min(8);
            arr[..n].copy_from_slice(&bytes[..n]);
            SimVal::Int(i64::from_le_bytes(arr))
        }
        ValueLayout::Array {
            left,
            dir,
            right,
            elem,
            ..
        } if matches!(**elem, ValueLayout::Logic9) => {
            let n: i128 = match dir {
                Dir::To => (*right as i128) - (*left as i128) + 1,
                Dir::Downto => (*left as i128) - (*right as i128) + 1,
            };
            let len = (n.max(0) as usize).min(bytes.len());
            SimVal::LogicVec {
                bits: SmallBits::from_bytes(&bytes[..len]),
                left: *left,
                dir: *dir,
                right: *right,
                signed: is_signed,
            }
        }
        ValueLayout::Array {
            left,
            dir,
            right,
            elem,
            ..
        } if matches!(elem.as_ref(), ValueLayout::Enum { variants } if is_bit_enum(variants)) => {
            let n: i128 = match dir {
                Dir::To => (*right as i128) - (*left as i128) + 1,
                Dir::Downto => (*left as i128) - (*right as i128) + 1,
            };
            let len = (n.max(0) as usize).min(bytes.len());
            let mut bits = SmallBits::filled(Logic9::Zero, len);
            for (d, &b) in bits.iter_mut().zip(bytes[..len].iter()) {
                *d = if b != 0 { Logic9::One } else { Logic9::Zero };
            }
            SimVal::LogicVec {
                bits,
                left: *left,
                dir: *dir,
                right: *right,
                signed: is_signed,
            }
        }
        ValueLayout::Record { fields } => {
            if let Some(int) = interner {
                let mut out = Vec::with_capacity(fields.len());
                for (fname, off, fl) in fields {
                    let Some(sym) = int.lookup_vhdl(fname) else {
                        continue;
                    };
                    let sz = fl.byte_size();
                    let end = (*off + sz).min(bytes.len());
                    let slice = if *off < end { &bytes[*off..end] } else { &[] };
                    let f_is_bool = matches!(
                        fl,
                        ValueLayout::Enum { variants } if is_boolean_enum(variants)
                    );
                    out.push((sym, decode_layout(fl, f_is_bool, false, slice, Some(int))));
                }
                SimVal::Record(out)
            } else {
                SimVal::logic_vec(SmallBits::from_bytes(bytes), is_signed)
            }
        }
        ValueLayout::Array {
            left,
            dir,
            right,
            elem,
            elem_bytes,
            ..
        } if matches!(elem.as_ref(), ValueLayout::Enum { variants } if is_character_enum(variants)) =>
        {
            let n_layout: i128 = match dir {
                Dir::To => (*right as i128) - (*left as i128) + 1,
                Dir::Downto => (*left as i128) - (*right as i128) + 1,
            };
            let step = (*elem_bytes).max(1);
            let n = (n_layout.max(0) as usize).min(bytes.len() / step);
            // Same rule as the formal-convert path: only a 1-to-n ASCII value
            // can be a Str ('left = 1, 'length = byte length). Latin-1 and
            // other bounds stay an Array of CHARACTER.
            if *dir == Dir::To && *left == 1 && *right == n as i64 {
                let mut s = String::with_capacity(n);
                let mut ascii = true;
                for i in 0..n {
                    let b = bytes.get(i * step).copied().unwrap_or(0);
                    let c = char_from_enum_index(b);
                    if (c as u32) >= 128 {
                        ascii = false;
                        break;
                    }
                    s.push(c);
                }
                if ascii {
                    return SimVal::Str(s);
                }
            }
            let mut elems = Vec::with_capacity(n);
            for i in 0..n {
                let off = i * step;
                let slice = if off < bytes.len() { &bytes[off..off + step.min(bytes.len() - off)] } else { &[] };
                elems.push(decode_layout(elem, false, is_signed, slice, interner));
            }
            SimVal::Array {
                elems,
                left: *left,
                dir: *dir,
                right: *right,
            }
        }
        ValueLayout::Array {
            left,
            dir,
            right,
            elem_bytes,
            elem,
            ..
        } if *elem_bytes > 0 => {
            // Honour the layout bounds; do not invent extra elements from padding bytes.
            let n_layout: i128 = match dir {
                Dir::To => (*right as i128) - (*left as i128) + 1,
                Dir::Downto => (*left as i128) - (*right as i128) + 1,
            };
            let n = (n_layout.max(0) as usize).min(bytes.len() / *elem_bytes);
            let mut elems = Vec::with_capacity(n);
            for i in 0..n {
                let off = i * (*elem_bytes);
                let slice = &bytes[off..off + *elem_bytes];
                let e_is_bool = matches!(
                    elem.as_ref(),
                    ValueLayout::Enum { variants } if is_boolean_enum(variants)
                );
                elems.push(decode_layout(elem, e_is_bool, is_signed, slice, interner));
            }
            SimVal::Array {
                elems,
                left: *left,
                dir: *dir,
                right: *right,
            }
        }
        _ => SimVal::logic_vec(SmallBits::from_bytes(bytes), is_signed),
    }
}

pub(crate) fn encode_layout_bytes(
    layout: &ValueLayout,
    val: &SimVal,
    interner: Option<&forkline_base::SymbolInterner>,
) -> SmallBytes {
    let len = layout.byte_size().max(1);
    let mut out = SmallBytes::zeroed(len);
    match (layout, val) {
        (ValueLayout::Scalar { bits: 53, .. }, SimVal::Real(r)) => {
            let b = r.to_bits().to_le_bytes();
            let n = len.min(8);
            out[..n].copy_from_slice(&b[..n]);
        }
        (ValueLayout::Scalar { .. }, SimVal::Int(n)) => {
            let b = n.to_le_bytes();
            let k = len.min(8);
            out[..k].copy_from_slice(&b[..k]);
        }
        (ValueLayout::Scalar { .. }, SimVal::TimeFs(t)) => {
            let b = t.to_le_bytes();
            let k = len.min(8);
            out[..k].copy_from_slice(&b[..k]);
        }
        (ValueLayout::Enum { .. }, SimVal::Bool(b)) => out[0] = if *b { 1 } else { 0 },
        (ValueLayout::Enum { .. }, SimVal::Enum(idx, _)) => out[0] = *idx as u8,
        (ValueLayout::Enum { .. }, SimVal::Int(n)) => out[0] = *n as u8,
        (ValueLayout::Logic9, SimVal::Logic(l) | SimVal::OthersLogic(l)) => out[0] = *l as u8,
        (ValueLayout::Logic9, SimVal::Bool(b)) => {
            out[0] = if *b { Logic9::One } else { Logic9::Zero } as u8;
        }
        // Latin-1 characters are one Rust char / one CHARACTER index, but may
        // be two UTF-8 bytes. Walk `chars()` and store the enum index.
        (
            ValueLayout::Array {
                elem,
                elem_bytes,
                ..
            },
            SimVal::Str(s),
        ) if *elem_bytes > 0
            && matches!(
                elem.as_ref(),
                ValueLayout::Enum { variants } if !is_bit_enum(variants)
            ) =>
        {
            let ValueLayout::Enum { variants } = elem.as_ref() else {
                unreachable!()
            };
            out.fill(0);
            for (i, ch) in s.chars().enumerate() {
                let off = i * *elem_bytes;
                if off >= out.len() {
                    break;
                }
                if let Some(idx) = enum_index_from_literal(variants, &ch.to_string()) {
                    out[off] = idx as u8;
                }
            }
        }
        (ValueLayout::Record { fields }, SimVal::Record(vals)) => {
            for (fname, off, fl) in fields {
                let fv = if let Some(int) = interner {
                    int.lookup_vhdl(fname).and_then(|s| {
                        vals.iter().find(|(n, _)| *n == s).map(|(_, v)| v)
                    })
                } else {
                    None
                };
                if let Some(fv) = fv {
                    let eb = encode_layout_bytes(fl, fv, interner);
                    let end = (*off + eb.len()).min(out.len());
                    if *off < end {
                        out[*off..end].copy_from_slice(&eb[..end - *off]);
                    }
                }
            }
        }
        _ => {}
    }
    out
}

/// Encode a `SimVal` into flat-arena bytes matching `sig.layout` (zero-alloc for ≤64 B).
#[inline]
pub fn encode_signal(sig: &SignalInfo, val: &SimVal) -> SmallBytes {
    encode_signal_inner(sig, val, None)
}

/// Encode a `SimVal` including `ValueLayout::Record` named field matching via `interner`.
#[inline]
pub fn encode_signal_with_interner(
    sig: &SignalInfo,
    val: &SimVal,
    interner: &forkline_base::SymbolInterner,
) -> SmallBytes {
    encode_signal_inner(sig, val, Some(interner))
}

fn encode_signal_inner(
    sig: &SignalInfo,
    val: &SimVal,
    interner: Option<&forkline_base::SymbolInterner>,
) -> SmallBytes {
    let len = sig.state_bytes.max(1);
    let mut out = SmallBytes::zeroed(len);
    match (&sig.layout, val) {
        (ValueLayout::Logic9, SimVal::Logic(l)) => out[0] = *l as u8,
        (ValueLayout::Logic9, SimVal::OthersLogic(l)) => out[0] = *l as u8,
        (ValueLayout::Logic9, SimVal::Bool(b)) => {
            out[0] = if *b { Logic9::One } else { Logic9::Zero } as u8;
        }
        (ValueLayout::Logic9, SimVal::Int(n)) => {
            out[0] = if *n != 0 { Logic9::One } else { Logic9::Zero } as u8;
        }
        (ValueLayout::Logic9, SimVal::Str(s)) => {
            out[0] = s
                .chars()
                .next()
                .and_then(Logic9::from_char)
                .unwrap_or(Logic9::X) as u8;
        }
        (ValueLayout::Enum { .. }, SimVal::Bool(b)) => out[0] = if *b { 1 } else { 0 },
        (ValueLayout::Enum { variants }, SimVal::Logic(l) | SimVal::OthersLogic(l))
            if is_bit_enum(variants) =>
        {
            out[0] = if matches!(l, Logic9::One | Logic9::H) {
                1
            } else {
                0
            };
        }
        (ValueLayout::Enum { variants }, SimVal::Logic(l) | SimVal::OthersLogic(l)) => {
            // Use the (base) enum layout: `subtype binary is four_value range '0' to '1'`
            // still encodes `'0'` as four_value's index, not as BIT 0/1.
            let lit = l.to_char().to_string();
            if let Some(idx) = enum_index_from_literal(variants, &lit) {
                out[0] = idx as u8;
            }
        }
        (ValueLayout::Enum { .. }, SimVal::Enum(idx, _)) => out[0] = *idx as u8,
        (ValueLayout::Enum { .. }, SimVal::Int(n)) => out[0] = *n as u8,
        (ValueLayout::Enum { variants }, SimVal::Str(s)) => {
            if let Some(idx) = enum_index_from_literal(variants, s) {
                out[0] = idx as u8;
            }
        }
        (ValueLayout::Scalar { bits: 53, .. }, SimVal::Real(r)) => {
            let b = r.to_bits().to_le_bytes();
            let k = len.min(8);
            out[..k].copy_from_slice(&b[..k]);
        }
        (ValueLayout::Scalar { bits: 53, .. }, SimVal::Int(n)) => {
            let b = (*n as f64).to_bits().to_le_bytes();
            let k = len.min(8);
            out[..k].copy_from_slice(&b[..k]);
        }
        (ValueLayout::Scalar { .. }, SimVal::Int(n)) => {
            let b = n.to_le_bytes();
            let k = len.min(8);
            out[..k].copy_from_slice(&b[..k]);
        }
        (ValueLayout::Scalar { .. }, SimVal::TimeFs(t)) => {
            let b = t.to_le_bytes();
            let k = len.min(8);
            out[..k].copy_from_slice(&b[..k]);
        }
        (ValueLayout::Array { elem, .. }, SimVal::OthersLogic(l))
            if matches!(**elem, ValueLayout::Logic9) =>
        {
            out.fill(*l as u8);
        }
        (
            ValueLayout::Array {
                elem_bytes, elem, ..
            },
            SimVal::OthersVal(inner),
        ) => {
            let mut tmp_sig = sig.clone();
            tmp_sig.layout = (**elem).clone();
            tmp_sig.state_bytes = *elem_bytes;
            let elem_enc = encode_signal_inner(&tmp_sig, inner, interner);
            if *elem_bytes > 0 {
                for chunk in out.chunks_mut(*elem_bytes) {
                    let n = chunk.len().min(elem_enc.len());
                    chunk[..n].copy_from_slice(&elem_enc[..n]);
                }
            }
        }
        (ValueLayout::Array { elem, .. }, SimVal::OthersLogic(l))
            if matches!(elem.as_ref(), ValueLayout::Enum { variants } if is_bit_enum(variants)) =>
        {
            out.fill(if matches!(l, Logic9::One | Logic9::H) {
                1
            } else {
                0
            });
        }
        (ValueLayout::Array { elem, .. }, SimVal::LogicVec { bits, .. })
            if matches!(elem.as_ref(), ValueLayout::Enum { variants } if is_bit_enum(variants)) =>
        {
            out.fill(0);
            let take = bits.len().min(len);
            for i in 0..take {
                out[len - 1 - i] = if matches!(bits[bits.len() - 1 - i], Logic9::One | Logic9::H) {
                    1
                } else {
                    0
                };
            }
        }
        (ValueLayout::Array { elem, .. }, SimVal::Str(s))
            if matches!(elem.as_ref(), ValueLayout::Enum { variants } if is_bit_enum(variants)) =>
        {
            if let Some(SimVal::LogicVec { bits, .. }) = SimVal::from_bin_str(s, false) {
                out.fill(0);
                let take = bits.len().min(len);
                for i in 0..take {
                    out[len - 1 - i] =
                        if matches!(bits[bits.len() - 1 - i], Logic9::One | Logic9::H) {
                            1
                        } else {
                            0
                        };
                }
            }
        }
        (
            ValueLayout::Array {
                elem,
                elem_bytes,
                ..
            },
            SimVal::Str(s),
        ) if *elem_bytes > 0
            && matches!(
                elem.as_ref(),
                ValueLayout::Enum { variants } if !is_bit_enum(variants)
            ) =>
        {
            let ValueLayout::Enum { variants } = elem.as_ref() else {
                unreachable!()
            };
            for (i, ch) in s.chars().enumerate() {
                let off = i * *elem_bytes;
                if off >= out.len() {
                    break;
                }
                let lit = ch.to_string();
                if let Some(idx) = enum_index_from_literal(variants, &lit) {
                    out[off] = idx as u8;
                }
            }
        }
        (
            ValueLayout::Array {
                elem_bytes, elem, ..
            },
            SimVal::OthersLogic(l),
        ) if !matches!(**elem, ValueLayout::Logic9) && *elem_bytes > 0 => {
            let mut tmp_sig = sig.clone();
            tmp_sig.layout = (**elem).clone();
            tmp_sig.state_bytes = *elem_bytes;
            let elem_enc = encode_signal_inner(&tmp_sig, &SimVal::OthersLogic(*l), interner);
            for chunk in out.chunks_mut(*elem_bytes) {
                let n = chunk.len().min(elem_enc.len());
                chunk[..n].copy_from_slice(&elem_enc[..n]);
            }
        }
        (ValueLayout::Array { elem, .. }, SimVal::LogicVec { bits, .. })
            if matches!(**elem, ValueLayout::Logic9) =>
        {
            out.fill(Logic9::Zero as u8);
            let take = bits.len().min(len);
            for i in 0..take {
                out[len - 1 - i] = bits[bits.len() - 1 - i] as u8;
            }
        }
        (ValueLayout::Array { elem, .. }, SimVal::LogicVec { bits, .. })
            if matches!(
                elem.as_ref(),
                ValueLayout::Enum { variants } if !is_bit_enum(variants)
            ) =>
        {
            // `('1','0','1','0')` of a custom enum must use that enum's
            // variant index (`four_value` '1' is 2), not the Logic9 ordinal (3 = 'X').
            let ValueLayout::Enum { variants } = elem.as_ref() else {
                unreachable!()
            };
            let take = bits.len().min(len);
            for i in 0..take {
                let lit = bits[i].to_char().to_string();
                if let Some(idx) = enum_index_from_literal(variants, &lit) {
                    out[i] = idx as u8;
                }
            }
        }
        (ValueLayout::Array { elem, .. }, SimVal::LogicVec { bits, .. })
            if !matches!(**elem, ValueLayout::Logic9)
                && !matches!(elem.as_ref(), ValueLayout::Enum { .. })
                && bits.len() == len =>
        {
            for (dst, &b) in out.iter_mut().zip(bits.iter()) {
                *dst = b as u8;
            }
        }
        (
            ValueLayout::Array {
                elem_bytes, elem, ..
            },
            SimVal::Array { elems, .. },
        ) if *elem_bytes > 0 => {
            let mut tmp_sig = sig.clone();
            tmp_sig.layout = (**elem).clone();
            tmp_sig.state_bytes = *elem_bytes;
            for (idx, el_val) in elems.iter().enumerate() {
                let off = idx * (*elem_bytes);
                if off + *elem_bytes > out.len() {
                    break;
                }
                let enc = encode_signal_inner(&tmp_sig, el_val, interner);
                let n = (*elem_bytes).min(enc.len());
                out[off..off + n].copy_from_slice(&enc[..n]);
            }
        }
        (ValueLayout::Array { elem, .. }, SimVal::Int(n))
            if matches!(**elem, ValueLayout::Logic9) =>
        {
            let v = if sig.is_signed {
                SimVal::from_signed_int(*n, len)
            } else {
                SimVal::from_unsigned_int(*n as u64, len)
            };
            if let SimVal::LogicVec { bits, .. } = v {
                for (dst, &b) in out.iter_mut().zip(bits.iter()) {
                    *dst = b as u8;
                }
            }
        }
        (ValueLayout::Array { elem, .. }, SimVal::Str(s))
            if matches!(**elem, ValueLayout::Logic9) =>
        {
            if let Some(SimVal::LogicVec { bits, .. }) = SimVal::from_bin_str(s, sig.is_signed) {
                out.fill(Logic9::Zero as u8);
                let take = bits.len().min(len);
                for i in 0..take {
                    out[len - 1 - i] = bits[bits.len() - 1 - i] as u8;
                }
            } else if let Ok(n) = s.trim().parse::<i64>() {
                return encode_signal(sig, &SimVal::Int(n));
            }
        }
        (ValueLayout::Record { fields }, SimVal::Record(vals)) => {
            write_default_layout(&sig.layout, &mut out);
            for (idx, (fname, off, fl)) in fields.iter().enumerate() {
                let fval = interner
                    .and_then(|int| {
                        vals.iter()
                            .find(|(k, _)| int.resolve(*k).eq_ignore_ascii_case(fname))
                            .map(|(_, v)| v)
                    })
                    .or_else(|| vals.get(idx).map(|(_, v)| v));
                if let Some(fv) = fval {
                    let fsz = fl.byte_size().max(1);
                    let mut tmp_sig = sig.clone();
                    tmp_sig.layout = fl.clone();
                    tmp_sig.state_bytes = fsz;
                    let enc = encode_signal_inner(&tmp_sig, fv, interner);
                    let end = (*off + fsz).min(out.len());
                    if *off < end {
                        let copy_n = (end - *off).min(enc.len());
                        out[*off..*off + copy_n].copy_from_slice(&enc[..copy_n]);
                    }
                }
            }
        }
        (ValueLayout::Record { fields }, SimVal::Array { elems, .. }) => {
            write_default_layout(&sig.layout, &mut out);
            for ((_, off, fl), fv) in fields.iter().zip(elems.iter()) {
                let fsz = fl.byte_size().max(1);
                let mut tmp_sig = sig.clone();
                tmp_sig.layout = fl.clone();
                tmp_sig.state_bytes = fsz;
                let enc = encode_signal_inner(&tmp_sig, fv, interner);
                let end = (*off + fsz).min(out.len());
                if *off < end {
                    let copy_n = (end - *off).min(enc.len());
                    out[*off..*off + copy_n].copy_from_slice(&enc[..copy_n]);
                }
            }
        }
        (ValueLayout::Record { fields }, SimVal::LogicVec { bits, .. })
            if fields.len() == bits.len() =>
        {
            write_default_layout(&sig.layout, &mut out);
            for ((_, off, fl), &b) in fields.iter().zip(bits.iter()) {
                let fsz = fl.byte_size().max(1);
                let mut tmp_sig = sig.clone();
                tmp_sig.layout = fl.clone();
                tmp_sig.state_bytes = fsz;
                let enc = encode_signal_inner(&tmp_sig, &SimVal::Logic(b), interner);
                let end = (*off + fsz).min(out.len());
                if *off < end {
                    let copy_n = (end - *off).min(enc.len());
                    out[*off..*off + copy_n].copy_from_slice(&enc[..copy_n]);
                }
            }
        }
        (ValueLayout::Record { fields }, SimVal::OthersVal(inner)) => {
            write_default_layout(&sig.layout, &mut out);
            for (_, off, fl) in fields {
                let fsz = fl.byte_size().max(1);
                let mut tmp_sig = sig.clone();
                tmp_sig.layout = fl.clone();
                tmp_sig.state_bytes = fsz;
                let enc = encode_signal_inner(&tmp_sig, inner, interner);
                let end = (*off + fsz).min(out.len());
                if *off < end {
                    let copy_n = (end - *off).min(enc.len());
                    out[*off..*off + copy_n].copy_from_slice(&enc[..copy_n]);
                }
            }
        }
        (ValueLayout::Record { fields }, SimVal::OthersLogic(l)) => {
            write_default_layout(&sig.layout, &mut out);
            for (_, off, fl) in fields {
                let fsz = fl.byte_size().max(1);
                let mut tmp_sig = sig.clone();
                tmp_sig.layout = fl.clone();
                tmp_sig.state_bytes = fsz;
                let enc = encode_signal_inner(&tmp_sig, &SimVal::OthersLogic(*l), interner);
                let end = (*off + fsz).min(out.len());
                if *off < end {
                    let copy_n = (end - *off).min(enc.len());
                    out[*off..*off + copy_n].copy_from_slice(&enc[..copy_n]);
                }
            }
        }
        _ => {}
    }
    out
}

pub fn parse_bit_string_literal(raw: &str) -> SimVal {
    let Some(q) = raw.find('"') else {
        return SimVal::logic_vec(SmallBits::new(), false);
    };
    let prefix = raw[..q].to_ascii_lowercase();
    let digits = raw[q + 1..].trim_end_matches('"');

    let (width_prefix, base_str): (Option<usize>, &str) = {
        let split = prefix
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(prefix.len());
        let w = if split > 0 {
            prefix[..split].parse().ok()
        } else {
            None
        };
        (w, &prefix[split..])
    };
    let signed = base_str.starts_with('s');
    let radix_ch = base_str.chars().last().unwrap_or('b');

    let mut bits = SmallBits::new();
    match radix_ch {
        'b' => {
            for c in digits.chars().filter(|&c| c != '_') {
                bits.push(Logic9::from_char(c).unwrap_or(Logic9::X));
            }
        }
        'o' => {
            for c in digits.chars().filter(|&c| c != '_') {
                if let Some(d) = c.to_digit(8) {
                    for sh in (0..3).rev() {
                        bits.push(if ((d >> sh) & 1) != 0 {
                            Logic9::One
                        } else {
                            Logic9::Zero
                        });
                    }
                } else {
                    let l = Logic9::from_char(c).unwrap_or(Logic9::X);
                    bits.extend_from_slice(&[l, l, l]);
                }
            }
        }
        'x' => {
            for c in digits.chars().filter(|&c| c != '_') {
                if let Some(d) = c.to_digit(16) {
                    for sh in (0..4).rev() {
                        bits.push(if ((d >> sh) & 1) != 0 {
                            Logic9::One
                        } else {
                            Logic9::Zero
                        });
                    }
                } else {
                    let l = Logic9::from_char(c).unwrap_or(Logic9::X);
                    bits.extend_from_slice(&[l, l, l, l]);
                }
            }
        }
        'd' => {
            let clean: String = digits.chars().filter(|&c| c != '_').collect();
            let val: u64 = clean.parse().unwrap_or(0);
            let w = width_prefix.unwrap_or_else(|| {
                if val == 0 {
                    1
                } else {
                    (64 - val.leading_zeros()) as usize
                }
            });
            return SimVal::from_unsigned_int(val, w);
        }
        _ => {}
    }

    let v = SimVal::logic_vec(bits, signed);
    if let Some(w) = width_prefix {
        v.resize_vec(w)
    } else {
        v
    }
}
