use std::collections::{HashMap, HashSet};

use forkline_base::{Span, Symbol};
use forkline_elab::{
    ElabProcKind, ElabSensitivity, ElaboratedDesign, InstId, ProcId, SigId, ValueLayout,
};
use forkline_hir::*;
use forkline_sema::ConstVal;
use forkline_sema::const_eval::time_unit_fs;

use crate::state::{EventKind, PackedKind, SimState, WaitCond, WaitSense, classify_packed_kind};
use crate::value::{Logic9, SmallBytes, parse_bit_string_literal};

/// Compact 24-byte `Copy` VM value (zero `Drop`, zero heap pointers, L1-resident!).
///
/// For any ≤64-bit logic vector:
/// - `val` bit `k` (0 = LSB / rightmost bit) holds 1 for `'1'`/`'H'`, 0 otherwise.
/// - `xmask` bit `k` holds 1 for any non-0/1 state (`'U'`, `'X'`, `'Z'`, `'W'`, `'-'`).
///
/// When `xmask == 0` (99.99% of post-reset RTL), arithmetic, bitwise, shift, slice, concat,
/// equality, and Gray-code ops execute in 1–3 native 64-bit CPU instructions.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum VmVal {
    Null,
    Bool(bool),
    Int(i64),
    Logic(Logic9),
    Enum(u32),
    OthersLogic(Logic9),
    Vec64 {
        val: u64,
        xmask: u64,
        len: u8,
        left: i16,
        dir_to: bool,
        signed: bool,
        /// 9-state side-buffer handle (wave 6). 0: every weird (`xmask`) lane is 'X'.
        w9: u16,
    },
    /// Handle into `SimState::vm_arrs` (native integer array of a compiled subprogram frame).
    Arr(u32),
    /// IEEE double stored as raw bits (keeps `VmVal: Eq`); compiled subprograms only.
    Real(u64),
    /// Handle into `SimState::vm_ext` (opaque by-reference formal).
    Ext(u32),
}

#[inline(always)]
fn logic9_from_vhdl_char_lit(c: char) -> Option<Logic9> {
    match c {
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
fn mask_bits(len: u8) -> u64 {
    if len >= 64 {
        u64::MAX
    } else if len == 0 {
        0
    } else {
        (1u64 << len) - 1
    }
}

impl VmVal {
    #[inline(always)]
    pub fn vec_from_u64(val: u64, len: u8, signed: bool) -> Self {
        let m = mask_bits(len);
        VmVal::Vec64 { w9: 0,
            val: val & m,
            xmask: 0,
            len,
            left: (len as i16 - 1).max(0),
            dir_to: false,
            signed,
        }
    }

    #[inline(always)]
    pub fn to_bool(self) -> bool {
        match self {
            VmVal::Bool(b) => b,
            VmVal::Logic(l) => matches!(l, Logic9::One | Logic9::H),
            VmVal::Int(n) => n != 0,
            _ => false,
        }
    }

    #[inline(always)]
    pub fn to_int(self) -> Option<i64> {
        match self {
            VmVal::Int(n) => Some(n),
            VmVal::Bool(b) => Some(if b { 1 } else { 0 }),
            VmVal::Enum(e) => Some(e as i64),
            VmVal::Logic(l) => match l.to_x01() {
                Logic9::Zero => Some(0),
                Logic9::One => Some(1),
                _ => None,
            },
            VmVal::Vec64 {
                val,
                xmask,
                len,
                signed,
                ..
            } => {
                let m = mask_bits(len);
                if (xmask & m) != 0 {
                    return None;
                }
                let masked = val & m;
                if signed && len > 0 && len < 64 && ((masked >> (len - 1)) & 1) != 0 {
                    Some((masked | !m) as i64)
                } else {
                    Some(masked as i64)
                }
            }
            _ => None,
        }
    }

    #[inline(always)]
    fn from_bin_str(s: &str) -> Option<Self> {
        let len = s.len();
        if len > 64 {
            return None;
        }
        let mut val = 0u64;
        let mut xmask = 0u64;
        for c in s.chars() {
            val <<= 1;
            xmask <<= 1;
            // Preserve exact IEEE 1164 9-state fidelity: reject vectors containing
            // 'U', 'Z', 'W', 'L', 'H', '-', or lowercase characters so those run in EvalCtx.
            match logic9_from_vhdl_char_lit(c)? {
                Logic9::Zero => {}
                Logic9::One => val |= 1,
                Logic9::X => xmask |= 1,
                _ => return None,
            }
        }
        Some(VmVal::Vec64 { w9: 0,
            val,
            xmask,
            len: len as u8,
            left: (len as i16 - 1).max(0),
            dir_to: false,
            signed: false,
        })
    }
}

const fn build_enc_logic9_lut() -> [u64; 256] {
    let mut lut = [0u64; 256];
    let mut b = 0usize;
    while b < 256 {
        let mut w = 0u64;
        let mut i = 0usize;
        while i < 8 {
            let bit = (b >> (7 - i)) & 1;
            let l9 = if bit != 0 { 3u64 } else { 2u64 };
            w = (w << 8) | l9;
            i += 1;
        }
        lut[b] = w;
        b += 1;
    }
    lut
}

static ENC_LOGIC9_LUT: [u64; 256] = build_enc_logic9_lut();

/// SWAR 8-byte-at-a-time decoder for `Logic9` byte slices (<=64 bits).
#[inline(always)]
fn decode_logic9_bytes(bytes: &[u8]) -> (u64, u64) {
    let mut val = 0u64;
    let mut xmask = 0u64;
    let mut i = 0usize;
    let len = bytes.len();
    while i + 8 <= len {
        let chunk: [u8; 8] = [
            bytes[i],
            bytes[i + 1],
            bytes[i + 2],
            bytes[i + 3],
            bytes[i + 4],
            bytes[i + 5],
            bytes[i + 6],
            bytes[i + 7],
        ];
        let w = u64::from_be_bytes(chunk);
        if (w & 0xFEFE_FEFE_FEFE_FEFE) == 0x0202_0202_0202_0202 {
            let packed = ((w & 0x0101_0101_0101_0101).wrapping_mul(0x0102_0408_1020_4080)) >> 56;
            val = (val << 8) | packed;
            xmask <<= 8;
        } else {
            for &b in &chunk {
                val <<= 1;
                xmask <<= 1;
                match b {
                    2 | 6 => {}
                    3 | 7 => val |= 1,
                    _ => xmask |= 1,
                }
            }
        }
        i += 8;
    }
    while i < len {
        val <<= 1;
        xmask <<= 1;
        match bytes[i] {
            2 | 6 => {}
            3 | 7 => val |= 1,
            _ => xmask |= 1,
        }
        i += 1;
    }
    (val, xmask)
}

/// LUT-accelerated 8-bit-at-a-time encoder for `Logic9` byte slices (<=64 bits).
#[inline(always)]
fn encode_logic9_bytes(out: &mut [u8], val: u64, xmask: u64) {
    let len = out.len();
    if xmask == 0 && len <= 64 {
        let mut i = 0usize;
        while i + 8 <= len {
            let shift = len - 8 - i;
            let byte = ((val >> shift) & 0xFF) as usize;
            out[i..i + 8].copy_from_slice(&ENC_LOGIC9_LUT[byte].to_be_bytes());
            i += 8;
        }
        while i < len {
            let shift = len - 1 - i;
            out[i] = 2u8 + (((val >> shift) & 1) as u8);
            i += 1;
        }
        return;
    }
    for (i, slot) in out.iter_mut().enumerate() {
        let shift = len - 1 - i;
        *slot = if shift < 64 {
            if ((xmask >> shift) & 1) != 0 {
                Logic9::X as u8
            } else if ((val >> shift) & 1) != 0 {
                Logic9::One as u8
            } else {
                Logic9::Zero as u8
            }
        } else {
            Logic9::Zero as u8
        };
    }
}

/// Decode a ≤64-byte signal straight into a 24-byte `Copy` `VmVal` (zero allocations!).
#[inline(always)]
fn decode_vm_sig(sig: &forkline_elab::SignalInfo, bytes: &[u8]) -> VmVal {
    match &sig.layout {
        ValueLayout::Logic9 => VmVal::Logic(Logic9::from_byte(bytes[0])),
        ValueLayout::Enum { variants } => {
            let idx = bytes[0] as u32;
            if sig.is_boolean {
                VmVal::Bool(idx != 0)
            } else if crate::value::is_bit_enum(variants) {
                VmVal::Logic(if idx != 0 { Logic9::One } else { Logic9::Zero })
            } else {
                VmVal::Enum(idx)
            }
        }
        ValueLayout::Scalar { .. } => {
            let mut arr = [0u8; 8];
            let n = bytes.len().min(8);
            arr[..n].copy_from_slice(&bytes[..n]);
            VmVal::Int(i64::from_le_bytes(arr))
        }
        ValueLayout::Array {
            left,
            dir,
            elem,
            ..
        } if matches!(**elem, ValueLayout::Logic9) && bytes.len() <= 64 => {
            let (val, xmask) = decode_logic9_bytes(bytes);
            VmVal::Vec64 { w9: 0,
                val,
                xmask,
                len: bytes.len() as u8,
                left: *left as i16,
                dir_to: *dir == Dir::To,
                signed: sig.is_signed,
            }
        }
        _ => VmVal::Null,
    }
}

/// Encode a 24-byte `VmVal` straight into `SmallBytes` (zero allocations!).
#[inline(always)]
fn encode_vm_sig(sig: &forkline_elab::SignalInfo, val: VmVal) -> SmallBytes {
    let len = sig.state_bytes.max(1);
    let mut out = SmallBytes::zeroed(len);
    match (&sig.layout, val) {
        (ValueLayout::Logic9, VmVal::Logic(l)) => out[0] = l as u8,
        (ValueLayout::Logic9, VmVal::OthersLogic(l)) => out[0] = l as u8,
        (ValueLayout::Logic9, VmVal::Bool(b)) => {
            out[0] = if b { Logic9::One } else { Logic9::Zero } as u8;
        }
        (ValueLayout::Enum { .. }, VmVal::Bool(b)) => out[0] = if b { 1 } else { 0 },
        (ValueLayout::Enum { variants }, VmVal::Logic(l) | VmVal::OthersLogic(l))
            if crate::value::is_bit_enum(variants) =>
        {
            out[0] = if matches!(l, Logic9::One | Logic9::H) {
                1
            } else {
                0
            };
        }
        (ValueLayout::Enum { .. }, VmVal::Enum(idx)) => out[0] = idx as u8,
        (ValueLayout::Enum { .. }, VmVal::Int(n)) => out[0] = n as u8,
        (ValueLayout::Scalar { .. }, VmVal::Int(n)) => {
            let b = n.to_le_bytes();
            let k = len.min(8);
            out[..k].copy_from_slice(&b[..k]);
        }
        (ValueLayout::Array { elem, .. }, VmVal::OthersLogic(l))
            if matches!(**elem, ValueLayout::Logic9) =>
        {
            out.fill(l as u8);
        }
        (ValueLayout::Array { elem, .. }, VmVal::Vec64 { val, xmask, .. })
            if matches!(**elem, ValueLayout::Logic9) =>
        {
            encode_logic9_bytes(&mut out[..len], val, xmask);
        }
        (ValueLayout::Array { elem, .. }, VmVal::Int(n))
            if matches!(**elem, ValueLayout::Logic9) =>
        {
            encode_logic9_bytes(&mut out[..len], n as u64, 0);
        }
        _ => {}
    }
    out
}

/// Compact 8-byte per-signal VM load metadata (eliminates `SignalInfo` + `ValueLayout` chasing).
#[derive(Copy, Clone, Debug)]
pub struct SigVmMeta {
    pub kind: PackedKind,
    pub len: u8,
    pub dir_to: bool,
    pub signed: bool,
    pub left: i16,
}

impl SigVmMeta {
    pub fn from_signal(sig: &forkline_elab::SignalInfo) -> Self {
        let kind = classify_packed_kind(sig);
        let (len, left, dir_to) = match &sig.layout {
            ValueLayout::Array {
                left, dir, right, elem, ..
            } if matches!(**elem, ValueLayout::Logic9) && sig.state_bytes <= 64 => {
                let n: i128 = match dir {
                    Dir::To => (*right as i128) - (*left as i128) + 1,
                    Dir::Downto => (*left as i128) - (*right as i128) + 1,
                };
                // Null ranges (`0 downto 1`) must be `len == 0` even if state_bytes was padded.
                let len = if n <= 0 { 0 } else { sig.state_bytes as u8 };
                (len, *left as i16, *dir == Dir::To)
            }
            _ => (0, 0, false),
        };
        Self {
            kind,
            len,
            dir_to,
            signed: sig.is_signed,
            left,
        }
    }
}

/// Pre-resolved signal store descriptor (kept out-of-line so `Instr` stays <=12 bytes).
#[derive(Copy, Clone, Debug)]
pub struct StoreSigDesc {
    pub sig: SigId,
    pub delay_fs: u64,
    pub assign: u32,
    pub kind: PackedKind,
    pub expected_vec_len: u8,
    pub is_multi_driver: bool,
    pub scalar_range: Option<(i64, i64)>,
    pub span: forkline_base::Span,
}

/// Pre-resolved RAM/array element load descriptor (kept out-of-line from `Instr`).
#[derive(Copy, Clone, Debug)]
pub struct RamLoadDesc {
    pub sig: SigId,
    pub left: i64,
    pub dir_to: bool,
    pub elem_bytes: u16,
    pub elem_left: i16,
    pub elem_dir_to: bool,
    pub elem_is_scalar_logic: bool,
    pub elem_signed: bool,
    /// `Compiler::idx_hint` of the index expression.
    pub ity: u16,
}

/// Pre-resolved RAM/array element store descriptor (kept out-of-line from `Instr`).
#[derive(Copy, Clone, Debug)]
pub struct RamStoreDesc {
    pub sig: SigId,
    pub left: i64,
    pub dir_to: bool,
    pub elem_bytes: u16,
    pub elem_is_logic9: bool,
    pub assign: u32,
    /// `Compiler::idx_hint` of the index expression.
    pub ity: u16,
}

/// Convert a `VmVal` into canonical packed `(val, xmask)` for `PackedKind != None`.
/// Returns `None` if the write carries a non-`0/1/X` 9-state value (`U/Z/W/L/H/-`) for a vector
/// or an unexpected variant that should take the byte-based path.
#[inline(always)]
fn vmval_to_packed(kind: PackedKind, expected_vec_len: u8, val: VmVal) -> Option<(u64, u64)> {
    match (kind, val) {
        (PackedKind::Logic9, VmVal::Logic(l) | VmVal::OthersLogic(l)) => Some((l as u8 as u64, 0)),
        (PackedKind::Logic9, VmVal::Bool(b)) => {
            Some((if b { Logic9::One } else { Logic9::Zero } as u8 as u64, 0))
        }
        (PackedKind::Bool, VmVal::Bool(b)) => Some((u64::from(b), 0)),
        (PackedKind::BitEnum, VmVal::Logic(l) | VmVal::OthersLogic(l)) => {
            Some((u64::from(matches!(l, Logic9::One | Logic9::H)), 0))
        }
        (PackedKind::Enum, VmVal::Enum(idx)) => Some(((idx as u8) as u64, 0)),
        (PackedKind::Enum, VmVal::Int(n)) => Some(((n as u8) as u64, 0)),
        (PackedKind::Int, VmVal::Int(n)) => Some((n as u64, 0)),
        (PackedKind::LogicVec64, VmVal::Vec64 { val, xmask, .. }) => {
            let m = mask_bits(expected_vec_len);
            let xm = xmask & m;
            // Canonicalize: bits where `xmask == 1` always have `val == 0` so packed equality is exact.
            Some(((val & !xm) & m, xm))
        }
        (PackedKind::LogicVec64, VmVal::OthersLogic(l)) => {
            let m = mask_bits(expected_vec_len);
            match l {
                Logic9::Zero => Some((0, 0)),
                Logic9::One => Some((m, 0)),
                Logic9::X => Some((0, m)),
                // Preserve exact 9-state U/Z/W/L/H/- via byte path!
                _ => None,
            }
        }
        (PackedKind::LogicVec64, VmVal::Int(n)) => {
            let m = mask_bits(expected_vec_len);
            Some(((n as u64) & m, 0))
        }
        _ => None,
    }
}

/// Compact 12-byte pre-resolved bytecode instruction (zero `HashMap`, zero `Symbol` lookup,
/// zero heap allocs; wide payloads live in side pools on `CompiledProgram` for 2.67x L1 density).
#[derive(Copy, Clone, Debug)]
pub enum Instr {
    PushConst(u32),
    LoadSig(SigId),
    LoadLocal(u16),
    StoreLocal(u16),
    StoreLocalIdx { slot: u16, ity: u16 },
    /// Pop an index; push `state.procs[pid].locals[arr_syms[idx]](index)` in place.
    LoadIntArrElem { arr: u16, ity: u16 },
    /// Pop a value, pop an index; store into the integer-array local in place.
    StoreIntArrElem { arr: u16, ity: u16 },
    /// Pop a value; write it into every element of the integer-array local.
    FillIntArr(u16),
    LoadRamElem(u32),
    RisingEdge(SigId),
    FallingEdge(SigId),
    SigEvent(SigId),
    Unary(UnaryOp),
    /// `ieee.std_logic_1164.to_x01` on a scalar logic value.
    ToX01,
    Binary(BinaryOp),
    /// Fused `LoadLocal(slot); PushConst(cidx); Binary(op)`. The three original
    /// instructions stay at `pc+1..pc+2`, so jumps into them and AOT are unaffected.
    BinLC {
        slot: u16,
        cidx: u32,
        op: BinaryOp,
    },
    /// Fused `LoadLocal(slot); PushConst(cidx); Binary(op); StoreLocal(dst)`.
    BinLCS {
        slot: u16,
        dst: u16,
        cidx: u32,
        op: BinaryOp,
    },
    /// `StoreLocal(slot)` of an integer into a subprogram local with a declared range
    /// (`range_checks[idx]`): one dispatch, the check is one predictable branch.
    StoreLocalChecked {
        slot: u16,
        idx: u32,
    },
    /// Fused `LoadField(field); PushConst(cidx); Binary(op)` (protected field).
    BinFC {
        field: u16,
        cidx: u32,
        op: BinaryOp,
    },
    /// Fused `LoadLocal(a); LoadLocal(b); Binary(op)` (same layout rule as `BinLC`).
    BinLL {
        a: u16,
        b: u16,
        op: BinaryOp,
    },
    SliceConst {
        left: i16,
        dir_to: bool,
        right: i16,
    },
    /// Pops `value` then `base` (both `Vec64`) and pushes `base` with the static slice
    /// `left dir right` replaced by `value` (slice-target assignment to a vector local).
    InsertSliceConst {
        left: i16,
        dir_to: bool,
        right: i16,
    },
    /// Native integer arrays in compiled subprograms (`SimState::vm_arrs`, always `to`).
    /// Pops index, pushes element. `name` indexes `arr_syms` (error messages).
    ArrLoad { slot: u16, name: u16, ity: u16 },
    /// Pops value then index.
    ArrStore { slot: u16, name: u16, ity: u16 },
    /// 0 left, 1 right, 2 low, 3 high, 4 length.
    ArrAttr { slot: u16, kind: u8 },
    /// Pops right then left; allocates `left to right` filled with 0 (interpreter default).
    ArrNew(u16),
    /// Pops a value and fills every element.
    ArrFill(u16),
    /// Pops `n` ints; pushes a new `0 to n-1` array handle (positional aggregate actual).
    ArrFromStack(u8),
    /// Copies a process integer-array local (`arr_syms[idx]`) into a new array handle.
    ArrFromProcLocal(u16),
    /// Records the arena height before a call that allocates arrays.
    ArrMark,
    /// Frees every array allocated since the matching `ArrMark`.
    ArrRelease,
    /// Interpreted procedure call that may suspend (`interp_stmts` index). A compiled
    /// wait-driven process re-executes it on wake until the interpreter reports `Done`.
    InterpCallWait(u32),
    /// Cold statement of a compiled package subprogram run by the interpreter.
    SubInterpStmt(u32),
    /// Push one field of a record signal (`sig_fields` index).
    LoadSigField(u32),
    /// W6-5b: pop a value and write it to one field of a record signal (zero delay,
    /// `sig_fields` index; same sub-offset driver write as the interpreter).
    StoreSigField(u32),
    /// Pop integer or real, push real (`real(x)`).
    ToReal,
    /// Pop real (rounded) or integer, push integer (`integer(x)` on a real).
    RealToInt,
    /// `ieee.math_real` one-argument function (see `real_fn_code`).
    RealFn(u8),
    IndexDyn,
    CastSigned(bool),
    ToInt,
    ToUnsigned,
    ToSigned,
    ShiftRight,
    ShiftLeft,
    RotateLeft,
    RotateRight,
    Resize,
    AttrHigh,
    AttrLow,
    AttrLength,
    InitVecFromRange {
        slot: u16,
        ref_slot: u16,
        signed: bool,
    },
    CaseEqConst(u32),
    Pop,
    Jump(u32),
    JumpIfFalse(u32),
    JumpIfTrue(u32),
    /// IEEE 1076-2008 §9.2.2 short-circuit for predefined BOOLEAN `and`/`or`/`nand`/`nor`.
    ShortCircuit { op: BinaryOp, target: u32 },
    StoreSig(u32),
    StoreRamElem(u32),
    CallFn {
        fn_idx: u16,
        n_args: u8,
    },
    CovStmt(u32),
    CovBranch(u32),
    ReturnVal,
    /// Procedure `return;` — leave `exec_code` with no value.
    ReturnVoid,
    /// Compiled procedure call. `idx` indexes `CompiledProgram::proc_calls`.
    CallProc(u32),
    /// Load a scalar field of the current protected object (`prot_fields[idx]`).
    LoadField(u16),
    /// Pop a value into a scalar field of the current protected object.
    StoreField(u16),
    /// Compiled protected-type method call. `idx` indexes `CompiledProgram::method_calls`.
    CallMethod(u32),
    ForInitCheck {
        slot: u16,
        end_slot: u16,
        step_up: bool,
        exit_pc: u32,
    },
    ForStepOrJump {
        slot: u16,
        end_slot: u16,
        step_up: bool,
        exit_pc: u32,
    },
    /// Super-instruction: fuse `rising_edge(sig)` + `JumpIfFalse(target)` with zero stack ops.
    RisingEdgeJumpIfFalse {
        sig: SigId,
        target: u32,
    },
    /// Super-instruction: fuse `falling_edge(sig)` + `JumpIfFalse(target)` with zero stack ops.
    FallingEdgeJumpIfFalse {
        sig: SigId,
        target: u32,
    },
    /// O(1) dense `case` jump table dispatch (index into `CompiledProgram::jump_tables`).
    JumpTable(u16),
    /// Suspend wait-driven process forever (`wait;`).
    WaitForever,
    /// Suspend wait-driven process for `prog.wait_durs[idx]` femtoseconds (`wait for T;`).
    WaitFor(u32),
    /// `wait for <time local>`: pops an `Int` duration in fs.
    WaitForDyn,
    /// Suspend wait-driven process until rising/falling edge of `sig`.
    WaitOnEdge {
        sig: SigId,
        rising: bool,
    },
    /// `wait on s1, s2;` over whole signals: suspend until an event on any of `prog.wait_sets[idx]`.
    WaitOnSigs(u32),
    /// Pop boolean condition; on `false`, increment `state.errors` and log `prog.strings[msg_idx]`.
    AssertMsg {
        msg_idx: u16,
        /// 0 note, 1 warning, 2 error, 3 failure (matches the interpreter's `handle_report`).
        sev: u8,
    },
    /// Cold-path `report <expr> [severity <expr>];` indexed into `prog.reports`.
    ReportEval(u32),
    /// Cold-path non-waiting procedure call (`ExprId`) delegated to `EvalCtx` without disqualifying the process from the VM.
    CallInterpProc(ExprId),
    /// Cold-path non-waiting statement executed by `EvalCtx` against the process's interpreter locals (hybrid composite-local mode).
    InterpStmt(u32),
    /// W6-6a: hybrid process expression that reads an interpreter-held local (`v_Job.kind`,
    /// `tbf_alive(v_Job)`): `EvalCtx` evaluates `interp_stmts[idx].expr` and the result is pushed.
    InterpExpr(u32),
    /// Stop simulation (`std.env.stop` / `finish`).
    StopSim(i32),
    /// Pop a character code and write one byte to `file_syms[idx]` when that file is open.
    FileWriteChar(u16),
    /// Read one byte from `file_syms[file]` into a character local, or leave it unchanged.
    FileReadChar { file: u16, slot: u16 },
    /// Push `endfile` on `file_syms[idx]`.
    FileEndfile(u16),
    /// Pop `n`; push `character'val(n)` (strict range error, otherwise clamped).
    CharVal,
}

/// One non-waiting statement the VM could not compile, plus the scalar VM slots
/// to sync into the interpreter local map before `EvalCtx` runs it.
#[derive(Clone, Debug)]
pub struct InterpStmtDesc {
    pub stmt: SeqStmt,
    pub slots: Vec<(u16, Symbol)>,
    /// Cold statement of a compiled package subprogram: `(file_idx, inst)` to evaluate in.
    pub sub_ctx: Option<(usize, InstId)>,
    /// W6-6a: `InterpExpr` only; the expression the interpreter evaluates (`stmt` is a dummy).
    pub expr: Option<ExprId>,
}

#[derive(Clone, Debug)]
pub struct JumpTable {
    pub min_val: i64,
    pub targets: Vec<u32>,
    pub default_pc: u32,
}

#[derive(Clone, Debug)]
pub struct CompiledProc {
    pub code: Vec<Instr>,
    pub n_locals: usize,
    pub is_wait_driven: bool,
    pub has_persistent_locals: bool,
    pub body_start_pc: u32,
    /// Vector (`Array { elem: Logic9 }`) signals read by this compiled process.
    /// Checked before executing stateless VM procs so non-`0/1/X` 9-state values
    /// (`'U'`, `'Z'`, `'W'`, `'L'`, `'H'`, `'-'`) transparently fall back to exact 9-state `EvalCtx`.
    pub vec_read_sigs: Vec<SigId>,
    /// Slot-to-symbol mapping (only populated when `ReportEval` is emitted).
    pub local_names: Vec<(u16, Symbol)>,
    /// Declared `(lo, hi)` scalar range per process-level local slot (for `strict_runtime`).
    pub local_ranges: Vec<Option<(i64, i64)>>,
    /// Declared constrained 1D logic vector length per process-level local slot (for `strict_runtime`).
    pub local_vec_lens: Vec<Option<u8>>,
    /// `(type, name, is_time)` per ranged process-level slot, for NVC-worded range errors.
    pub local_range_names: Vec<Option<(Symbol, Symbol, bool)>>,
    /// `(first pc, value span)` of compiled variable assignments, ascending (diagnostics only).
    pub span_marks: Vec<(u32, forkline_base::Span)>,
    /// `(pc of Instr::Binary, expression span)`, built at compile time and read only on
    /// overflow so the VM can emit the snippet without re-running the process.
    pub op_spans: Vec<(u32, forkline_base::Span)>,
    pub has_concat: bool,
    /// Wave 6: a sensitivity-list process whose every instruction is 9-state exact
    /// (loads, stores, delegated operators, control flow). It keeps running in the VM
    /// while its inputs hold U/Z/W/L/H/- instead of taking the whole-process fallback.
    pub nine_state_exact: bool,
}

/// Instructions that handle `Vec64.w9` exactly (or never see a vector).
fn instr_is_l9_exact(i: &Instr) -> bool {
    matches!(
        i,
        Instr::PushConst(_)
            | Instr::LoadSigField(_)
            | Instr::StoreSigField(_)
            | Instr::LoadSig(_)
            | Instr::LoadLocal(_)
            | Instr::StoreLocal(_)
            | Instr::StoreLocalChecked { .. }
            | Instr::RisingEdge(_)
            | Instr::FallingEdge(_)
            | Instr::SigEvent(_)
            | Instr::Unary(_)
            | Instr::Binary(_)
            | Instr::BinLC { .. }
            | Instr::BinLCS { .. }
            | Instr::BinLL { .. }
            | Instr::Pop
            | Instr::Jump(_)
            | Instr::JumpIfFalse(_)
            | Instr::JumpIfTrue(_)
            | Instr::StoreSig(_)
            | Instr::CovStmt(_)
            | Instr::CovBranch { .. }
            | Instr::RisingEdgeJumpIfFalse { .. }
            | Instr::FallingEdgeJumpIfFalse { .. }
            | Instr::ForInitCheck { .. }
            | Instr::ForStepOrJump { .. }
            | Instr::ShortCircuit { .. }
            | Instr::SliceConst { .. }
            | Instr::IndexDyn
            | Instr::CastSigned(_)
            | Instr::CaseEqConst(_)
            | Instr::ShiftRight
            | Instr::ShiftLeft
            | Instr::RotateLeft
            | Instr::RotateRight
            | Instr::AttrHigh
            | Instr::AttrLow
            | Instr::AttrLength
            | Instr::ToX01
            | Instr::ToUnsigned
            | Instr::ToSigned
            | Instr::JumpTable(_)
    )
}

/// W6-4: instructions allowed in a wait-driven process whose logic-vector locals
/// were lifted out of the interpreter. Wait-driven processes cannot hand an activation
/// back to the interpreter, so every reachable instruction must be 9-state exact:
/// the exact set above plus waits and interpreter hand-offs (whose local sync is exact
/// since W6-2) and integer-only instructions. Calls into compiled subprograms are
/// excluded until their bodies are 9-state aware.
fn instr_is_l9_exact_wait(i: &Instr) -> bool {
    instr_is_l9_exact(i)
        || matches!(
            i,
            Instr::WaitForever
                | Instr::WaitFor { .. }
                | Instr::WaitForDyn
                | Instr::WaitOnEdge { .. }
                | Instr::WaitOnSigs(_)
                | Instr::InterpStmt { .. }
                | Instr::InterpExpr { .. }
                | Instr::InterpCallWait { .. }
                | Instr::CallInterpProc { .. }
                | Instr::ReportEval { .. }
                | Instr::AssertMsg { .. }
                | Instr::StopSim { .. }
                | Instr::ToReal
                | Instr::RealToInt
                | Instr::RealFn { .. }
                | Instr::LoadIntArrElem { .. }
                | Instr::StoreIntArrElem { .. }
                | Instr::FillIntArr { .. }
                | Instr::ArrLoad { .. }
                | Instr::ArrStore { .. }
                | Instr::ArrAttr { .. }
                | Instr::ArrNew { .. }
                | Instr::ArrFill { .. }
                | Instr::ArrFromStack { .. }
                | Instr::ArrFromProcLocal { .. }
                | Instr::ArrMark
                | Instr::ArrRelease
        )
}

thread_local! {
    /// W6-4: compile wait-driven hybrid processes with logic-vector locals in VM slots.
    static L9_LIFT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Set by `compile_seq_proc` when the lift actually moved a vector local into the VM.
    static L9_LIFTED_ANY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Set for the whole compile: the characters (code < 256) that are literals of a user
    /// character enum type (not bit / std_ulogic) of some signal. Such values decode as
    /// `VmVal::Enum(pos)`, so a literal with one of these characters has no single VM
    /// encoding: it is compiled only where its type is known (`compile_expr_char_ctx`).
    static USER_CHAR_SET: std::cell::Cell<[u64; 4]> = const { std::cell::Cell::new([0; 4]) };
}

fn collect_user_chars(l: &ValueLayout, set: &mut [u64; 4]) {
    match l {
        ValueLayout::Enum { variants } if !crate::value::is_bit_enum(variants) => {
            for v in variants {
                let mut it = v.chars();
                if it.next() == Some('\'')
                    && let Some(c) = it.next()
                    && it.next() == Some('\'')
                    && it.next().is_none()
                    && (c as u32) < 256
                {
                    set[(c as u32 / 64) as usize] |= 1u64 << (c as u32 % 64);
                }
            }
        }
        ValueLayout::Array { elem, .. } => collect_user_chars(elem, set),
        ValueLayout::Record { fields } => {
            for (_, _, f) in fields {
                collect_user_chars(f, set);
            }
        }
        _ => {}
    }
}

/// A character literal that may belong to a user character enum of the design.
fn char_is_ambiguous(c: char) -> bool {
    let set = USER_CHAR_SET.with(|f| f.get());
    (c as u32) < 256 && set[(c as u32 / 64) as usize] & (1u64 << (c as u32 % 64)) != 0
}

/// `logic9_from_vhdl_char_lit` for VM compilation when the literal's type is not known;
/// `None` (do not compile) when the character is also a user character enum literal.
fn vm_char_lit(c: char) -> Option<Logic9> {
    if char_is_ambiguous(c) {
        return None;
    }
    logic9_from_vhdl_char_lit(c)
}

/// The VM encoding a character literal takes from the type it is compared with or
/// assigned to: `Logic` for bit / std_ulogic, `Enum(pos)` for a user character enum.
#[derive(Clone, Copy)]
enum CharCtx<'a> {
    Logic,
    Enum(&'a [String]),
}

fn char_ctx_of_layout(l: &ValueLayout) -> Option<CharCtx<'_>> {
    match l {
        ValueLayout::Logic9 => Some(CharCtx::Logic),
        ValueLayout::Enum { variants } if crate::value::is_bit_enum(variants) => Some(CharCtx::Logic),
        ValueLayout::Enum { variants } if variants.iter().any(|v| v.starts_with('\'')) => {
            Some(CharCtx::Enum(variants))
        }
        _ => None,
    }
}

impl CompiledProc {
    fn from_parts(
        design: &ElaboratedDesign,
        code: Vec<Instr>,
        n_locals: usize,
        is_wait_driven: bool,
        has_persistent_locals: bool,
        body_start_pc: u32,
        local_names: Vec<(u16, Symbol)>,
    ) -> Self {
        let mut code = code;
        fuse_superinstrs(&mut code);
        let has_concat = code
            .iter()
            .any(|ins| matches!(ins, Instr::Binary(BinaryOp::Concat)));
        let mut vec_read_sigs = Vec::new();
        for instr in &code {
            if let Instr::LoadSig(sig) = *instr {
                let layout = &design.signal(sig).layout;
                let is_logic_vec = matches!(
                    layout,
                    ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9)
                );
                let is_concat_logic = has_concat && matches!(layout, ValueLayout::Logic9);
                if (is_logic_vec || is_concat_logic) && !vec_read_sigs.contains(&sig) {
                    vec_read_sigs.push(sig);
                }
            }
        }
        let nine_state_exact = !is_wait_driven && code.iter().all(instr_is_l9_exact);
        Self {
            code,
            n_locals,
            is_wait_driven,
            has_persistent_locals,
            body_start_pc,
            vec_read_sigs,
            local_names,
            local_ranges: Vec::new(),
            local_vec_lens: Vec::new(),
            local_range_names: Vec::new(),
            span_marks: Vec::new(),
            op_spans: Vec::new(),
            has_concat,
            nine_state_exact,
        }
    }

    fn with_local_bounds(
        mut self,
        local_ranges: Vec<Option<(i64, i64)>>,
        local_vec_lens: Vec<Option<u8>>,
    ) -> Self {
        self.local_ranges = local_ranges;
        self.local_vec_lens = local_vec_lens;
        self
    }

    fn with_diag(
        mut self,
        local_range_names: Vec<Option<(Symbol, Symbol, bool)>>,
        span_marks: Vec<(u32, forkline_base::Span)>,
    ) -> Self {
        self.local_range_names = local_range_names;
        self.span_marks = span_marks;
        self
    }

    fn with_op_spans(mut self, op_spans: Vec<(u32, forkline_base::Span)>) -> Self {
        self.op_spans = op_spans;
        self
    }

    /// Value span of the variable assignment containing `pc`, if known.
    fn span_at(&self, pc: usize) -> forkline_base::Span {
        let i = self.span_marks.partition_point(|(p, _)| *p as usize <= pc);
        if i == 0 { forkline_base::Span::DUMMY } else { self.span_marks[i - 1].1 }
    }

    /// Returns `true` if executing this stateless compiled process would lose IEEE 1164
    /// 9-state fidelity (`U/Z/W/L/H/-`) on any vector signal it reads.
    /// O(1) fast path: when `state.non_01x_vec_count == 0` (99.99% of post-reset simulation),
    /// returns `false` in a single integer compare with zero byte scans!
    #[inline(always)]
    pub fn needs_9state_fallback(&self, _design: &ElaboratedDesign, state: &SimState) -> bool {
        if state.non_01x_vec_count == 0
            || self.is_wait_driven
            || self.nine_state_exact
            || self.vec_read_sigs.is_empty()
        {
            return false;
        }
        for &sig in &self.vec_read_sigs {
            if state.sig_has_non_01x[sig.0 as usize] {
                return true;
            }
        }
        false
    }
}

/// Sync live persistent VM local variables back to `EvalCtx` locals before a 9-state fallback.
pub(crate) fn sync_vm_locals_to_eval(compiled: &CompiledProc, state: &mut SimState, pid: ProcId) {
    let pstate = &mut state.procs[pid.0 as usize];
    if pstate.vm_locals.is_empty() {
        return;
    }
    let vm_locals = std::mem::take(&mut pstate.vm_locals);
    for &(slot, sym) in &compiled.local_names {
        if let Some(&v) = vm_locals.get(slot as usize)
            && !matches!(v, VmVal::Null)
        {
            if let (
                VmVal::Enum(idx),
                Some(crate::value::SimVal::Enum(prev_idx, sym_nm)),
            ) = (v, pstate.locals.get(&sym).cloned())
                && idx as usize == prev_idx
            {
                pstate.locals.insert(sym, crate::value::SimVal::Enum(prev_idx, sym_nm));
            } else {
                pstate.locals.insert(sym, vmval_to_simval_st(&state.l9_pool, v));
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct CompiledFn {
    pub code: Vec<Instr>,
    pub n_params: usize,
    pub n_locals: usize,
    pub param_ranges: Vec<Option<(i16, bool, i16)>>,
    /// NVC call-trace label (`Function F [T return R]`), built at compile time; only read
    /// when unwinding from a runtime error.
    pub label: String,
    /// `(pc of Instr::Binary, expression span)`, same role as `CompiledProc::op_spans`.
    pub op_spans: Vec<(u32, forkline_base::Span)>,
}

/// Scalar family a compiled subprogram parameter or local can hold.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum VmFamily {
    Int,
    Bool,
    Logic,
    /// Character code stored as `VmVal::Int`.
    Char,
    /// File formal. The slot holds `VmVal::Null` and is never read.
    File,
    /// `in` integer-array formal or local (`VmVal::Arr` handle, `to` direction).
    IntArr,
    /// `real` scalar (`VmVal::Real`), compiled subprograms only.
    Real,
    /// `in` formal of any other type, held by reference (`VmVal::Ext`); only
    /// interpreted cold statements read it.
    Opaque,
}

#[derive(Clone, Debug)]
struct ParamInfo {
    /// `out` or `inout` (and `buffer`): copy the slot back to the caller.
    mode_out: bool,
    family: VmFamily,
    has_default: bool,
    /// Static integer or boolean literal, when `has_default`.
    default_val: Option<VmVal>,
    /// Formal name when `family` is `File` (the key used by `state.files`).
    file_name: Option<Symbol>,
}

/// Compile-time signature of one cached subprogram body.
#[derive(Clone, Debug)]
struct SubSig {
    is_proc: bool,
    params: Vec<ParamInfo>,
    /// Allocates native arrays (array formals or locals): calls are wrapped in ArrMark/ArrRelease.
    uses_arrs: bool,
}

/// One formal of a bridged subprogram, in declaration order (one entry per name).
#[derive(Clone, Debug)]
pub struct BridgeParam {
    pub name: Symbol,
    /// 0 Int, 1 Bool, 2 Logic, 3 Char, 4 File.
    pub family: u8,
    pub mode_out: bool,
}

/// A compiled package subprogram the interpreter may run through the VM.
#[derive(Clone, Debug)]
pub struct BridgeSub {
    pub fn_idx: u16,
    pub is_proc: bool,
    /// Return family for functions (same codes as [`BridgeParam::family`]); 0 for procedures.
    pub ret_family: u8,
    pub params: Vec<BridgeParam>,
    /// Protected-type method: run with the object pushed on `vm_obj_stack`.
    pub is_method: bool,
}

/// Identity of a subprogram body that survives the interpreter's per-call-site
/// `ResolvedSubprog` clone: first statement span, last statement span, statement count.
pub type BodyKey = (Span, Span, usize);

pub(crate) fn body_bridge_key(body: &[SeqStmt]) -> Option<BodyKey> {
    let first = body.first()?;
    let last = body.last()?;
    Some((seq_stmt_span(first), seq_stmt_span(last), body.len()))
}

fn family_code(f: VmFamily) -> u8 {
    match f {
        VmFamily::Int => 0,
        VmFamily::Bool => 1,
        VmFamily::Logic => 2,
        VmFamily::Char => 3,
        VmFamily::File => 4,
        VmFamily::IntArr => 5,
        VmFamily::Real => 6,
        VmFamily::Opaque => 7,
    }
}

/// `CallProc` payload: callee index plus out/inout writeback into caller slots.
#[derive(Clone, Debug)]
pub struct ProcCallDesc {
    pub fn_idx: u16,
    pub n_args: u8,
    pub writeback: Vec<(u8, u16)>,
}

/// Where `CallMethod` finds the protected object id.
#[derive(Copy, Clone, Debug)]
pub enum MethodObj {
    /// Process (or subprogram) variable holding `SimVal::Protected`.
    ProcLocal(Symbol),
    /// Implicit current object (`state.vm_obj_stack`).
    Current,
    /// Package/architecture `shared variable` of protected type (`protected.shared_vars`).
    Shared(Symbol),
}

/// `CallMethod` payload.
#[derive(Clone, Debug)]
pub struct MethodCallDesc {
    pub fn_idx: u16,
    pub n_args: u8,
    pub is_func: bool,
    pub obj: MethodObj,
    pub writeback: Vec<(u8, u16)>,
}

type SubTable = HashMap<usize, (u16, SubSig)>;

/// Per-process bytecode compilation outcome for `--vm-stats` telemetry.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ProcCompileOutcome {
    /// Compiled to native Forkline bytecode VM fast path.
    CompiledVm,
    /// Collapsed into zero-process direct port link propagation in `SimPlan`.
    CollapsedPort,
    /// Fell back to full 9-state / arbitrary-width `EvalCtx` with a categorized reason.
    FallbackEvalCtx(&'static str),
}

/// Aggregated VM fast-path coverage statistics for an elaborated design.
#[derive(Clone, Debug)]
pub struct VmStats {
    pub total_procs: usize,
    pub compiled_vm: usize,
    pub collapsed_ports: usize,
    pub fallback_eval: usize,
    /// Grouped fallback reasons sorted descending by count, then alphabetically.
    pub fallback_reasons: Vec<(&'static str, usize)>,
}

impl VmStats {
    /// Percentage of all elaborated processes running on the fast path (`CompiledVm + CollapsedPort`).
    pub fn fast_path_pct(&self) -> f64 {
        if self.total_procs == 0 {
            100.0
        } else {
            ((self.compiled_vm + self.collapsed_ports) as f64 / self.total_procs as f64) * 100.0
        }
    }
}

/// Declared scalar range of a subprogram-local variable (`StoreLocalChecked`).
#[derive(Copy, Clone, Debug)]
pub struct RangeCheckDesc {
    pub lo: i64,
    pub hi: i64,
    pub ty: Symbol,
    pub name: Symbol,
}

/// One scalar or <=64-bit logic-vector field of a record signal, read from its bytes.
#[derive(Copy, Clone, Debug)]
pub struct SigFieldDesc {
    pub sig: SigId,
    pub off: u32,
    pub len: u32,
    /// 0 Logic9, 1 boolean enum, 2 bit enum, 3 other enum, 4 integer scalar, 5 logic vector.
    pub kind: u8,
    pub left: i16,
    pub dir_to: bool,
    /// W6-5b: driver/assign id (stores only; 0 for loads).
    pub assign: u32,
}

/// Shared side-pools built during bytecode compilation (keeps `Instr` <=12 bytes).
#[derive(Clone, Debug, Default)]
struct CompilePools {
    jump_tables: Vec<JumpTable>,
    /// `LoadSigField` descriptors (append-only; an unused entry after rollback is harmless).
    sig_fields: Vec<SigFieldDesc>,
    /// `StoreLocalChecked` descriptors (append-only).
    range_checks: Vec<RangeCheckDesc>,
    strings: Vec<String>,
    consts: Vec<VmVal>,
    ram_loads: Vec<RamLoadDesc>,
    ram_stores: Vec<RamStoreDesc>,
    sig_stores: Vec<StoreSigDesc>,
    wait_durs: Vec<u64>,
    wait_sets: Vec<Vec<SigId>>,
    reports: Vec<(ExprId, Option<ExprId>)>,
    interp_stmts: Vec<InterpStmtDesc>,
    proc_calls: Vec<ProcCallDesc>,
    prot_fields: Vec<Symbol>,
    method_calls: Vec<MethodCallDesc>,
    /// Integer-array interpreter locals (`LoadIntArrElem` / `StoreIntArrElem` / `FillIntArr`).
    arr_syms: Vec<Symbol>,
    /// File formals referenced by `FileWriteChar` / `FileReadChar` / `FileEndfile`.
    file_syms: Vec<Symbol>,
    /// Protected method decl pointer -> protected type name. Not rolled back.
    method_owner: HashMap<usize, Symbol>,
}

#[derive(Copy, Clone)]
struct PoolWatermark {
    jt: usize,
    str: usize,
    consts: usize,
    ram_loads: usize,
    ram_stores: usize,
    sig_stores: usize,
    wait_durs: usize,
    wait_sets: usize,
    reports: usize,
    interp_stmts: usize,
    proc_calls: usize,
    prot_fields: usize,
    method_calls: usize,
    arr_syms: usize,
    file_syms: usize,
}

impl CompilePools {
    fn mark(&self) -> PoolWatermark {
        PoolWatermark {
            jt: self.jump_tables.len(),
            str: self.strings.len(),
            consts: self.consts.len(),
            ram_loads: self.ram_loads.len(),
            ram_stores: self.ram_stores.len(),
            sig_stores: self.sig_stores.len(),
            wait_durs: self.wait_durs.len(),
            wait_sets: self.wait_sets.len(),
            reports: self.reports.len(),
            interp_stmts: self.interp_stmts.len(),
            proc_calls: self.proc_calls.len(),
            prot_fields: self.prot_fields.len(),
            method_calls: self.method_calls.len(),
            arr_syms: self.arr_syms.len(),
            file_syms: self.file_syms.len(),
        }
    }

    fn rollback(&mut self, wm: PoolWatermark) {
        self.jump_tables.truncate(wm.jt);
        self.strings.truncate(wm.str);
        self.consts.truncate(wm.consts);
        self.ram_loads.truncate(wm.ram_loads);
        self.ram_stores.truncate(wm.ram_stores);
        self.sig_stores.truncate(wm.sig_stores);
        self.wait_durs.truncate(wm.wait_durs);
        self.wait_sets.truncate(wm.wait_sets);
        self.reports.truncate(wm.reports);
        self.interp_stmts.truncate(wm.interp_stmts);
        self.proc_calls.truncate(wm.proc_calls);
        self.prot_fields.truncate(wm.prot_fields);
        self.method_calls.truncate(wm.method_calls);
        self.arr_syms.truncate(wm.arr_syms);
        self.file_syms.truncate(wm.file_syms);
    }
}

/// Shared, immutable compiled execution plan (reused across all CoW fault threads via `Arc`).
#[derive(Clone, Debug)]
pub struct CompiledProgram {
    pub sig_fields: Vec<SigFieldDesc>,
    pub range_checks: Vec<RangeCheckDesc>,
    pub procs: Vec<Option<CompiledProc>>,
    pub outcomes: Vec<ProcCompileOutcome>,
    pub funcs: Vec<CompiledFn>,
    pub jump_tables: Vec<JumpTable>,
    pub strings: Vec<String>,
    pub consts: Vec<VmVal>,
    pub ram_loads: Vec<RamLoadDesc>,
    pub ram_stores: Vec<RamStoreDesc>,
    pub sig_stores: Vec<StoreSigDesc>,
    pub wait_durs: Vec<u64>,
    pub wait_sets: Vec<Vec<SigId>>,
    pub reports: Vec<(ExprId, Option<ExprId>)>,
    pub interp_stmts: Vec<InterpStmtDesc>,
    pub proc_calls: Vec<ProcCallDesc>,
    pub prot_fields: Vec<Symbol>,
    pub method_calls: Vec<MethodCallDesc>,
    pub arr_syms: Vec<Symbol>,
    pub file_syms: Vec<Symbol>,
    pub sig_meta: Vec<SigVmMeta>,
    pub compiled_count: usize,
    /// Subprograms compiled into `funcs` and recorded in the call-site cache.
    pub compiled_subprograms: usize,
    /// Compiled package subprograms reachable from the interpreter (keyed by body identity).
    pub sub_by_body: HashMap<BodyKey, BridgeSub>,
    /// Empty process context used when the interpreter runs a compiled body.
    pub bridge_proc: CompiledProc,
}

impl CompiledProgram {
    pub fn compile(design: &ElaboratedDesign, is_multi_driver: &[bool]) -> Self {
        Self::compile_inner(design, None, is_multi_driver)
    }

    pub fn compile_with_coverage(
        design: &ElaboratedDesign,
        cov: &crate::coverage::CoveragePlan,
        is_multi_driver: &[bool],
    ) -> Self {
        Self::compile_inner(design, Some(cov), is_multi_driver)
    }

    fn compile_inner(
        design: &ElaboratedDesign,
        cov: Option<&crate::coverage::CoveragePlan>,
        is_multi_driver: &[bool],
    ) -> Self {
        let mut user_chars = [0u64; 4];
        for sig in &design.signals {
            collect_user_chars(&sig.layout, &mut user_chars);
        }
        USER_CHAR_SET.with(|f| f.set(user_chars));
        let mut funcs: Vec<CompiledFn> = Vec::new();
        let mut fn_table: HashMap<(InstId, Symbol), (u16, usize)> = HashMap::new();
        let mut pools = CompilePools::default();
        let mut assign_lookup: HashMap<(ProcId, SigId, Span), u32> =
            HashMap::with_capacity(design.assign_sites.len());
        let mut port_assign_lookup: HashMap<(ProcId, SigId), u32> = HashMap::new();
        for site in &design.assign_sites {
            assign_lookup
                .entry((site.proc, site.target_sig, site.span))
                .or_insert(site.id.0);
            port_assign_lookup
                .entry((site.proc, site.target_sig))
                .or_insert(site.id.0);
        }

        for inst in &design.instances {
            for (&sym, list) in &inst.local_funcs {
                // Overloaded local subprograms fall back to EvalCtx's overload resolver.
                if list.len() != 1 {
                    continue;
                }
                let (fidx, decl) = &list[0];
                if let Decl::Subprogram {
                    kind: SubprogKind::Function,
                    params,
                    decls,
                    body: Some(stmts),
                    ..
                } = decl
                    && let Some(cf) = compile_function(
                        design,
                        inst.id,
                        *fidx,
                        params,
                        decls,
                        stmts,
                        &fn_table,
                        &assign_lookup,
                        is_multi_driver,
                        &mut pools,
                    ) {
                        let idx = funcs.len() as u16;
                        let n_params = cf.n_params;
                        let mut cf = cf;
                        cf.label = crate::state::subprogram_decl_frame_label(design, decl);
                        funcs.push(cf);
                        fn_table.insert((inst.id, sym), (idx, n_params));
                    }
            }
        }

        let mut sub_by_body: HashMap<BodyKey, BridgeSub> = HashMap::new();
        let sub_table = compile_subprogram_table(
            design,
            &mut funcs,
            &fn_table,
            &assign_lookup,
            is_multi_driver,
            &mut pools,
            &mut sub_by_body,
        );
        let compiled_subprograms = sub_table.len();

        let mut procs = Vec::with_capacity(design.processes.len());
        let mut outcomes = Vec::with_capacity(design.processes.len());
        let mut compiled_count = 0usize;
        for proc in &design.processes {
            let compiled = match &proc.kind {
                ElabProcKind::Sequential { decls, body } => {
                    let is_wait = matches!(proc.sensitivity, ElabSensitivity::WaitDriven);
                    let mut lifted = None;
                    if is_wait && !l9_lift_disabled() {
                        let mark = pools.mark();
                        L9_LIFT.with(|f| f.set(true));
                        L9_LIFTED_ANY.with(|f| f.set(false));
                        let r = compile_seq_proc(
                            design,
                            proc.id,
                            proc.inst,
                            proc.file_idx,
                            decls,
                            body,
                            is_wait,
                            &fn_table,
                            &assign_lookup,
                            cov,
                            is_multi_driver,
                            &mut pools,
                            &sub_table,
                        );
                        L9_LIFT.with(|f| f.set(false));
                        let any = L9_LIFTED_ANY.with(|f| f.get());
                        match r {
                            Some(cp) if any && cp.code.iter().all(instr_is_l9_exact_wait) => {
                                lifted = Some(Some(cp));
                            }
                            Some(cp) if !any => lifted = Some(Some(cp)),
                            _ => pools.rollback(mark),
                        }
                    }
                    if let Some(r) = lifted {
                        r
                    } else {
                    compile_seq_proc(
                        design,
                        proc.id,
                        proc.inst,
                        proc.file_idx,
                        decls,
                        body,
                        is_wait,
                        &fn_table,
                        &assign_lookup,
                        cov,
                        is_multi_driver,
                        &mut pools,
                        &sub_table,
                    )
                    }
                }
                ElabProcKind::ConcSigAssign { target, waveforms } => compile_conc_sig_assign(
                    design,
                    proc.id,
                    proc.inst,
                    proc.file_idx,
                    proc.span,
                    *target,
                    waveforms,
                    &fn_table,
                    &assign_lookup,
                    is_multi_driver,
                    &mut pools,
                    &sub_table,
                ),
                ElabProcKind::ConcSelectedAssign {
                    selector,
                    target,
                    alts,
                } => compile_conc_selected(
                    design,
                    proc.id,
                    proc.inst,
                    proc.file_idx,
                    proc.span,
                    *selector,
                    *target,
                    alts,
                    &fn_table,
                    &assign_lookup,
                    is_multi_driver,
                    &mut pools,
                    &sub_table,
                ),
                ElabProcKind::PortAssign {
                    dst_sig,
                    dst_sub: None,
                    src_inst,
                    src_file_idx,
                    src_expr,
                    ..
                } => compile_port_assign(
                    design,
                    proc.id,
                    *dst_sig,
                    *src_inst,
                    *src_file_idx,
                    *src_expr,
                    &fn_table,
                    &assign_lookup,
                    &port_assign_lookup,
                    is_multi_driver,
                    &mut pools,
                    &sub_table,
                ),
                ElabProcKind::PortAssign { .. } => None,
            };
            if compiled.is_some() {
                compiled_count += 1;
                outcomes.push(ProcCompileOutcome::CompiledVm);
            } else {
                outcomes.push(ProcCompileOutcome::FallbackEvalCtx(
                    classify_fallback_reason(design, proc, is_multi_driver),
                ));
            }
            procs.push(compiled);
        }

        let sig_meta = design.signals.iter().map(SigVmMeta::from_signal).collect();

        Self {
            sig_fields: std::mem::take(&mut pools.sig_fields),
            range_checks: std::mem::take(&mut pools.range_checks),
            procs,
            outcomes,
            funcs,
            jump_tables: pools.jump_tables,
            strings: pools.strings,
            consts: pools.consts,
            ram_loads: pools.ram_loads,
            ram_stores: pools.ram_stores,
            sig_stores: pools.sig_stores,
            wait_durs: pools.wait_durs,
            wait_sets: pools.wait_sets,
            reports: pools.reports,
            interp_stmts: pools.interp_stmts,
            proc_calls: pools.proc_calls,
            prot_fields: pools.prot_fields,
            method_calls: pools.method_calls,
            arr_syms: pools.arr_syms,
            file_syms: pools.file_syms,
            sig_meta,
            compiled_count,
            compiled_subprograms,
            sub_by_body,
            bridge_proc: CompiledProc {
                code: Vec::new(),
                n_locals: 0,
                is_wait_driven: false,
                has_persistent_locals: false,
                body_start_pc: 0,
                vec_read_sigs: Vec::new(),
                local_names: Vec::new(),
                local_ranges: Vec::new(),
                local_vec_lens: Vec::new(),
                local_range_names: Vec::new(),
                span_marks: Vec::new(),
                op_spans: Vec::new(),
                has_concat: false,
                nine_state_exact: false,
            },
        }
    }
}

fn classify_fallback_reason(
    design: &ElaboratedDesign,
    proc: &forkline_elab::ElabProcess,
    is_multi_driver: &[bool],
) -> &'static str {
    let sig_reason = |sid: SigId| -> Option<&'static str> {
        if is_multi_driver.get(sid.0 as usize).copied().unwrap_or(false) {
            return Some("multi_driver_bus");
        }
        let info = design.signal(sid);
        match &info.layout {
            ValueLayout::Logic9 | ValueLayout::Enum { .. } | ValueLayout::Scalar { .. } => None,
            ValueLayout::Array { elem, .. } => {
                if matches!(**elem, ValueLayout::Logic9) && info.state_bytes <= 64 {
                    None
                } else if matches!(**elem, ValueLayout::Logic9) {
                    Some("wide_vector_gt64")
                } else {
                    Some("composite_array_signal")
                }
            }
            ValueLayout::Record { .. } => Some("record_signal"),
        }
    };

    match &proc.kind {
        ElabProcKind::PortAssign { dst_sub: Some(_), .. } => "port_subelement_map",
        ElabProcKind::PortAssign { dst_sig, .. } => {
            if let Some(r) = sig_reason(*dst_sig) {
                return r;
            }
            "port_expr_fallback"
        }
        ElabProcKind::ConcSigAssign { target, waveforms } => {
            let hir = &design.hir_files[proc.file_idx];
            if let Expr::Name(sym) = hir.expr(*target).kind {
                if let Some(sid) = design.resolve_signal(proc.inst, sym)
                    && let Some(r) = sig_reason(sid) {
                        return r;
                    }
            } else {
                return "indexed_or_record_target";
            }
            if waveforms
                .iter()
                .any(|w| !matches!(w.delay_mode, DelayMode::Inertial) || !w.extra_elems.is_empty())
            {
                return "multi_waveform_or_reject";
            }
            "conc_assign_expr"
        }
        ElabProcKind::ConcSelectedAssign { target, .. } => {
            let hir = &design.hir_files[proc.file_idx];
            if let Expr::Name(sym) = hir.expr(*target).kind
                && let Some(sid) = design.resolve_signal(proc.inst, sym)
                    && let Some(r) = sig_reason(sid) {
                        return r;
                    }
            "conc_selected_expr"
        }
        ElabProcKind::Sequential { decls, body } => {
            for d in decls {
                match d {
                    Decl::Variable { shared: true, .. } | Decl::File { .. } => {
                        return "shared_var_or_file_io";
                    }
                    Decl::Subprogram { .. } => return "nested_subprogram_decl",
                    Decl::Type { .. } | Decl::Subtype { .. } => return "local_type_decl",
                    Decl::Variable {
                        shared: false,
                        subtype,
                        ..
                    } => {
                        let tm = subtype
                            .type_mark
                            .last()
                            .map(|&s| design.interner.resolve(s))
                            .unwrap_or("");
                        if !matches!(
                            tm,
                            "integer"
                                | "natural"
                                | "positive"
                                | "boolean"
                                | "std_logic"
                                | "std_ulogic"
                                | "bit"
                                | "std_logic_vector"
                                | "std_ulogic_vector"
                                | "unsigned"
                                | "signed"
                        ) {
                            return "composite_local_decl";
                        }
                    }
                    _ => {}
                }
            }
            if let Some(r) = scan_stmts_fallback(design, proc.inst, &design.hir_files[proc.file_idx], body, &sig_reason) {
                return r;
            }
            if matches!(proc.sensitivity, ElabSensitivity::WaitDriven) {
                return "wait_driven_tb_proc";
            }
            "seq_expr_or_stmt"
        }
    }
}

/// A `wait on` item the VM can wake on: a whole scalar or array signal name. Record signals
/// (tc1209: element drivers with delayed assigns) stay on the interpreter's sensitivity.
fn wait_on_scalar_sig(
    design: &ElaboratedDesign,
    inst: InstId,
    hir: &FileHir,
    e: ExprId,
) -> Option<SigId> {
    let Expr::Name(sym) = hir.expr(e).kind else {
        return None;
    };
    let sid = design.resolve_signal(inst, sym)?;
    matches!(
        design.signal(sid).layout,
        ValueLayout::Scalar { .. }
            | ValueLayout::Logic9
            | ValueLayout::Enum { .. }
            | ValueLayout::Array { .. }
            | ValueLayout::Record { .. }
    )
    .then_some(sid)
}

fn scan_stmts_fallback(
    design: &ElaboratedDesign,
    inst: InstId,
    hir: &FileHir,
    stmts: &[SeqStmt],
    sig_reason: &dyn Fn(SigId) -> Option<&'static str>,
) -> Option<&'static str> {
    for st in stmts {
        match st {
            SeqStmt::Call { expr, .. } => {
                let sym = match &hir.expr(*expr).kind {
                    Expr::Name(sym) => Some(*sym),
                    Expr::Selected { field, .. } => Some(*field),
                    Expr::IndexedOrCall { prefix, .. } => match hir.expr(*prefix).kind {
                        Expr::Name(s) | Expr::Selected { field: s, .. } => Some(s),
                        _ => None,
                    },
                    _ => None,
                };
                let stop_or_finish = sym.is_some_and(|s| {
                    let n = design.interner.resolve(s);
                    n == "stop" || n == "finish"
                });
                if !(stop_or_finish || call_is_vm_safe(design, inst, hir, *expr)) {
                    return Some("waiting_procedure_call");
                }
            }
            SeqStmt::Force { .. } | SeqStmt::Release { .. } => return Some("force_or_release"),
            SeqStmt::Wait { on, until, .. } => {
                let whole_sigs = !on.is_empty()
                    && until.is_none()
                    && on
                        .iter()
                        .all(|&e| wait_on_scalar_sig(design, inst, hir, e).is_some());
                if (!on.is_empty() || until.is_some()) && !whole_sigs {
                    return Some("wait_on_or_until");
                }
            }
            SeqStmt::SigAssign { target, waveforms, .. } => {
                if waveforms
                    .iter()
                    .any(|w| !matches!(w.delay_mode, DelayMode::Inertial) || !w.extra_elems.is_empty())
                {
                    return Some("multi_waveform_or_reject");
                }
                match &hir.expr(*target).kind {
                    Expr::Name(sym) => {
                        if let Some(sid) = design.resolve_signal(inst, *sym)
                            && let Some(r) = sig_reason(sid) {
                                return Some(r);
                            }
                    }
                    Expr::Selected { .. } => return Some("record_field_target"),
                    Expr::IndexedOrCall { prefix, .. } => {
                        if let Expr::Name(sym) = hir.expr(*prefix).kind
                            && let Some(sid) = design.resolve_signal(inst, sym)
                                && let Some(r) = sig_reason(sid) {
                                    return Some(r);
                                }
                    }
                    _ => {}
                }
            }
            SeqStmt::If { then_stmts, elsifs, else_stmts, .. } => {
                if let Some(r) = scan_stmts_fallback(design, inst, hir, then_stmts, sig_reason) {
                    return Some(r);
                }
                for (_, b) in elsifs {
                    if let Some(r) = scan_stmts_fallback(design, inst, hir, b, sig_reason) {
                        return Some(r);
                    }
                }
                if let Some(r) = scan_stmts_fallback(design, inst, hir, else_stmts, sig_reason) {
                    return Some(r);
                }
            }
            SeqStmt::Case { alts, .. } => {
                for (_, stmts) in alts {
                    if let Some(r) = scan_stmts_fallback(design, inst, hir, stmts, sig_reason) {
                        return Some(r);
                    }
                }
            }
            SeqStmt::Loop { body, .. } => {
                if let Some(r) = scan_stmts_fallback(design, inst, hir, body, sig_reason) {
                    return Some(r);
                }
            }
            _ => {}
        }
    }
    None
}

/// Reusable scratch buffers of 24-byte `Copy` `VmVal`s (zero heap allocations in steady state!).
#[derive(Default)]
pub struct VmScratch {
    pub stack: Vec<VmVal>,
    pub locals: Vec<VmVal>,
}

impl VmScratch {
    pub fn new() -> Self {
        Self {
            stack: Vec::with_capacity(32),
            locals: Vec::with_capacity(16),
        }
    }
}

#[inline]
pub fn run_compiled_proc(
    prog: &CompiledProgram,
    proc: &CompiledProc,
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    vm: &mut VmScratch,
    quiet: bool,
) -> bool {
    // Process activations never nest: reset rather than count, so this entry needs no
    // exit bookkeeping (a wrapper here measurably perturbed `exec_code` codegen).
    state.vm_exec_depth = 0;
    l9_enter(state, true);
    vm.stack.clear();
    state.vm_arrs.clear();
    state.vm_arr_marks.clear();
    if !proc.is_wait_driven && !proc.has_persistent_locals {
        vm.locals.clear();
        if proc.n_locals > 0 {
            vm.locals.resize(proc.n_locals, VmVal::Null);
        }
        let pre_packed = state.packed_updates.len();
        let pre_upd = state.delta_updates.len();
        let pre_errs = state.errors;
        let pre_out = state.output_lines.len();
        let mut bail_state: u8 = if state.rdw_chaos.is_none() {
            0
        } else {
            1
        };
        exec_code(
            prog,
            proc,
            &proc.code,
            pid,
            design,
            state,
            &mut vm.stack,
            &mut vm.locals,
            0,
            0,
            None,
            &mut bail_state,
            quiet,
        );
        if bail_state == 2 {
            state.packed_updates.truncate(pre_packed);
            state.delta_updates.truncate(pre_upd);
            state.errors = pre_errs;
            state.output_lines.truncate(pre_out);
            return false;
        }
        return true;
    }

    // Persistent-local or wait-driven compiled process: zero-copy swap of `vm_locals`!
    let mut proc_locals = std::mem::take(&mut state.procs[pid.0 as usize].vm_locals);
    let first_run = proc_locals.len() < proc.n_locals;
    let mut hydrated_from_eval = false;
    if first_run {
        proc_locals.resize(proc.n_locals, VmVal::Null);
        let eval_locals = &state.procs[pid.0 as usize].locals;
        if !proc.is_wait_driven && proc.has_persistent_locals && !eval_locals.is_empty() {
            let mut any_hydrated = false;
            for &(slot, sym) in &proc.local_names {
                if let Some(sv) = eval_locals.get(&sym) {
                    let Some(vv) = simval_to_vmval(sv) else {
                        return false;
                    };
                    if let Some(dst) = proc_locals.get_mut(slot as usize) {
                        *dst = vv;
                        any_hydrated = true;
                    }
                }
            }
            hydrated_from_eval = any_hydrated;
        }
    }
    let start_pc = if proc.is_wait_driven {
        state.procs[pid.0 as usize].vm_pc
    } else if first_run && !hydrated_from_eval {
        0
    } else {
        proc.body_start_pc as usize
    };
    let pre_packed = state.packed_updates.len();
    let pre_upd = state.delta_updates.len();
    let pre_errs = state.errors;
    let pre_out = state.output_lines.len();
    let saved_vm_locals = if !proc.is_wait_driven && state.rdw_chaos.is_none() {
        Some(proc_locals.clone())
    } else {
        None
    };
    let mut next_pc = start_pc;
    let mut bail_state: u8 = if !proc.is_wait_driven && state.rdw_chaos.is_none() {
        0
    } else {
        1
    };
    exec_code(
        prog,
        proc,
        &proc.code,
        pid,
        design,
        state,
        &mut vm.stack,
        &mut proc_locals,
        0,
        start_pc,
        if proc.is_wait_driven {
            Some((&mut next_pc, proc.body_start_pc as usize))
        } else {
            None
        },
        &mut bail_state,
        quiet,
    );
    if bail_state == 2 {
        state.packed_updates.truncate(pre_packed);
        state.delta_updates.truncate(pre_upd);
        state.errors = pre_errs;
        state.output_lines.truncate(pre_out);
        state.procs[pid.0 as usize].vm_locals = saved_vm_locals.unwrap_or(proc_locals);
        sync_vm_locals_to_eval(proc, state, pid);
        return false;
    }
    state.procs[pid.0 as usize].vm_locals = proc_locals;
    if proc.is_wait_driven {
        state.procs[pid.0 as usize].vm_pc = next_pc;
    }
    true
}

#[cold]
#[allow(clippy::too_many_arguments)]
fn exec_report_eval(
    compiled: &CompiledProc,
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    locals: &[VmVal],
    local_base: usize,
    msg: ExprId,
    sev: Option<ExprId>,
    quiet: bool,
) {
    let mut eval_locals: forkline_base::FastHashMap<Symbol, crate::value::SimVal> =
        forkline_base::FastHashMap::default();
    for &(slot, sym) in &compiled.local_names {
        if let Some(&v) = locals.get(local_base + slot as usize) {
            eval_locals.insert(sym, vmval_to_simval_st(&state.l9_pool, v));
        }
    }
    state.sync_dirty_bytes(design);
    let pinfo = design.process(pid);
    let mut ctx = crate::eval::EvalCtx {
        design,
        state,
        proc_id: pid,
        inst_id: pinfo.inst,
        file_idx: pinfo.file_idx,
        quiet,
        active_prot_type: None,
        nested_decls: Vec::new(),
        cov_plan: None,
    };
    let mv = ctx.eval_expr(msg, &mut eval_locals);
    if ctx.state.stopped {
        return;
    }
    let m = mv.to_bit_string();
    let s = match sev {
        Some(se) => {
            let sv = ctx.eval_expr(se, &mut eval_locals);
            if ctx.state.stopped {
                return;
            }
            sv.to_bit_string()
        }
        None => "note".to_owned(),
    };
    ctx.handle_report(&s, &m);
}

#[allow(clippy::too_many_arguments)]
fn exec_interp_proc_call(
    compiled: &CompiledProc,
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    locals: &mut [VmVal],
    local_base: usize,
    call_expr: ExprId,
    quiet: bool,
) -> bool {
    let mut eval_locals: forkline_base::FastHashMap<Symbol, crate::value::SimVal> =
        forkline_base::FastHashMap::default();
    for &(slot, sym) in &compiled.local_names {
        if let Some(&v) = locals.get(local_base + slot as usize) {
            eval_locals.insert(sym, vmval_to_simval_st(&state.l9_pool, v));
        }
    }
    state.sync_dirty_bytes(design);
    let pinfo = design.process(pid);
    let mut ctx = crate::eval::EvalCtx {
        design,
        state,
        proc_id: pid,
        inst_id: pinfo.inst,
        file_idx: pinfo.file_idx,
        quiet,
        active_prot_type: None,
        nested_decls: Vec::new(),
        cov_plan: None,
    };
    let outcome = ctx.exec_proc_call(call_expr, &mut eval_locals, false);
    if ctx.state.stopped || matches!(outcome, crate::eval::StepOutcome::Suspended) {
        return false;
    }
    for &(slot, sym) in &compiled.local_names {
        if let Some(sv) = eval_locals.get(&sym)
            && let Some(vv) = simval_to_vmval_sync(&mut state.l9_pool, &mut state.l9_live, sv)
            && let Some(dst) = locals.get_mut(local_base + slot as usize)
        {
            *dst = vv;
        }
    }
    true
}

/// Runs one cold statement of a compiled package subprogram through the interpreter,
/// with the referenced frame slots (and by-reference `Ext` values) as its locals.
#[cold]
#[allow(clippy::too_many_arguments)]
fn exec_sub_interp_stmt(
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    locals: &mut [VmVal],
    local_base: usize,
    desc: &InterpStmtDesc,
    quiet: bool,
) -> bool {
    let Some((file_idx, inst)) = desc.sub_ctx else {
        return false;
    };
    let mut ev: forkline_base::FastHashMap<Symbol, crate::value::SimVal> = Default::default();
    for &(slot, sym) in &desc.slots {
        match locals.get(local_base + slot as usize).copied() {
            Some(VmVal::Ext(i)) => {
                if let Some(v) = state.vm_ext.get(i as usize) {
                    ev.insert(sym, v.clone());
                }
            }
            Some(VmVal::Null) | None => {}
            Some(v) => {
                ev.insert(sym, vmval_to_simval_st(&state.l9_pool, v));
            }
        }
    }
    state.sync_dirty_bytes(design);
    let out = {
        let mut ctx = crate::eval::EvalCtx {
            design,
            state,
            proc_id: pid,
            inst_id: inst,
            file_idx,
            quiet,
            active_prot_type: None,
            nested_decls: Vec::new(),
            cov_plan: None,
        };
        ctx.exec_stmt_blocking(&desc.stmt, &mut ev)
    };
    for &(slot, sym) in &desc.slots {
        let Some(dst) = locals.get_mut(local_base + slot as usize) else {
            continue;
        };
        if matches!(dst, VmVal::Ext(_)) {
            continue;
        }
        let Some(sv) = ev.get(&sym) else {
            continue;
        };
        let vv = match sv {
            crate::value::SimVal::Real(r) => Some(VmVal::Real(r.to_bits())),
            other => simval_to_vmval_sync(&mut state.l9_pool, &mut state.l9_live, other),
        };
        match vv {
            Some(vv) => *dst = vv,
            None => {
                state.report_runtime_error(format!(
                    "bytecode VM: cannot sync local `{}` back from an interpreted subprogram statement",
                    design.interner.resolve(sym)
                ));
                return false;
            }
        }
    }
    match out {
        crate::eval::StepOutcome::Done => !state.stopped,
        crate::eval::StepOutcome::Stopped => false,
        _ => {
            state.report_runtime_error(
                "bytecode VM: unexpected control flow from an interpreted subprogram statement",
            );
            false
        }
    }
}

/// Runs (or resumes) one interpreted procedure call for a compiled wait-driven process.
/// Returns 0 = done (locals synced back), 1 = suspended inside the call, 2 = stopped/error.
#[cold]
#[allow(clippy::too_many_arguments)]
fn exec_interp_call_wait(
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    locals: &mut [VmVal],
    local_base: usize,
    desc: &InterpStmtDesc,
    quiet: bool,
) -> u8 {
    let p = pid.0 as usize;
    if !state.procs[p].vm_interp_pending {
        let mut ev = std::mem::take(&mut state.procs[p].locals);
        for &(slot, sym) in &desc.slots {
            if let Some(&v) = locals.get(local_base + slot as usize)
                && !matches!(v, VmVal::Null)
            {
                if let (
                    VmVal::Enum(idx),
                    Some(crate::value::SimVal::Enum(prev_idx, sym_nm)),
                ) = (v, ev.get(&sym).cloned())
                    && idx as usize == prev_idx
                {
                    ev.insert(sym, crate::value::SimVal::Enum(prev_idx, sym_nm));
                } else {
                    ev.insert(sym, vmval_to_simval_st(&state.l9_pool, v));
                }
            }
        }
        state.procs[p].locals = ev;
        state.procs[p].stack.clear();
    }
    state.sync_dirty_bytes(design);
    let pinfo = design.process(pid);
    state.interp_one_shot = true;
    let out = {
        let mut ctx = crate::eval::EvalCtx {
            design,
            state,
            proc_id: pid,
            inst_id: pinfo.inst,
            file_idx: pinfo.file_idx,
            quiet,
            active_prot_type: None,
            nested_decls: Vec::new(),
            cov_plan: None,
        };
        ctx.resume_wait_process(std::slice::from_ref(&desc.stmt))
    };
    state.interp_one_shot = false;
    match out {
        crate::eval::StepOutcome::Suspended => {
            state.procs[p].vm_interp_pending = true;
            1
        }
        crate::eval::StepOutcome::Done => {
            state.procs[p].vm_interp_pending = false;
            state.procs[p].stack.clear();
            for &(slot, sym) in &desc.slots {
                if let Some(sv) = state.procs[p].locals.get(&sym) {
                    match simval_to_vmval_sync(&mut state.l9_pool, &mut state.l9_live, sv) {
                        Some(vv) => {
                            if let Some(dst) = locals.get_mut(local_base + slot as usize) {
                                *dst = vv;
                            }
                        }
                        None => {
                            state.report_runtime_error(format!(
                                "bytecode VM: cannot sync local `{}` back from an interpreted call",
                                design.interner.resolve(sym)
                            ));
                            state.stopped = true;
                            state.exit_code = 1;
                            return 2;
                        }
                    }
                }
            }
            if state.stopped { 2 } else { 0 }
        }
        _ => {
            state.procs[p].vm_interp_pending = false;
            2
        }
    }
}

/// W6-6a: evaluates one hybrid-process expression through the interpreter, with the
/// referenced VM slots synced in, and converts the result to a VM value.
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn exec_interp_expr(
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    locals: &mut [VmVal],
    local_base: usize,
    desc: &InterpStmtDesc,
    quiet: bool,
) -> Option<VmVal> {
    let expr = desc.expr?;
    let mut ev = std::mem::take(&mut state.procs[pid.0 as usize].locals);
    for &(slot, sym) in &desc.slots {
        if let Some(&v) = locals.get(local_base + slot as usize)
            && !matches!(v, VmVal::Null)
        {
            if let (
                VmVal::Enum(idx),
                Some(crate::value::SimVal::Enum(prev_idx, sym_nm)),
            ) = (v, ev.get(&sym).cloned())
                && idx as usize == prev_idx
            {
                ev.insert(sym, crate::value::SimVal::Enum(prev_idx, sym_nm));
            } else {
                ev.insert(sym, vmval_to_simval_st(&state.l9_pool, v));
            }
        }
    }
    state.sync_dirty_bytes(design);
    let pinfo = design.process(pid);
    let sv = {
        let mut ctx = crate::eval::EvalCtx {
            design,
            state,
            proc_id: pid,
            inst_id: pinfo.inst,
            file_idx: pinfo.file_idx,
            quiet,
            active_prot_type: None,
            nested_decls: Vec::new(),
            cov_plan: None,
        };
        ctx.eval_expr(expr, &mut ev)
    };
    state.procs[pid.0 as usize].locals = ev;
    if state.stopped {
        return None;
    }
    let vv = match &sv {
        crate::value::SimVal::Real(r) => Some(VmVal::Real(r.to_bits())),
        other => simval_to_vmval_sync(&mut state.l9_pool, &mut state.l9_live, other),
    };
    if vv.is_none() {
        state.report_runtime_error("bytecode VM: interpreted expression result is not a VM value");
        state.stopped = true;
        state.exit_code = 1;
    }
    vv
}

#[cold]
#[allow(clippy::too_many_arguments)]
fn exec_interp_stmt(
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    locals: &mut [VmVal],
    local_base: usize,
    desc: &InterpStmtDesc,
    quiet: bool,
) -> bool {
    let mut ev = std::mem::take(&mut state.procs[pid.0 as usize].locals);
    for &(slot, sym) in &desc.slots {
        if let Some(&v) = locals.get(local_base + slot as usize)
            && !matches!(v, VmVal::Null)
        {
            // `VmVal::Enum` has no name; keep the interpreter enum when the index matches.
            if let (
                VmVal::Enum(idx),
                Some(crate::value::SimVal::Enum(prev_idx, sym_nm)),
            ) = (v, ev.get(&sym).cloned())
                && idx as usize == prev_idx
            {
                ev.insert(sym, crate::value::SimVal::Enum(prev_idx, sym_nm));
            } else {
                ev.insert(sym, vmval_to_simval_st(&state.l9_pool, v));
            }
        }
    }
    state.sync_dirty_bytes(design);
    let pinfo = design.process(pid);
    let out = {
        let mut ctx = crate::eval::EvalCtx {
            design,
            state,
            proc_id: pid,
            inst_id: pinfo.inst,
            file_idx: pinfo.file_idx,
            quiet,
            active_prot_type: None,
            nested_decls: Vec::new(),
            cov_plan: None,
        };
        ctx.exec_stmt_blocking(&desc.stmt, &mut ev)
    };
    for &(slot, sym) in &desc.slots {
        if let Some(sv) = ev.get(&sym) {
            match simval_to_vmval_sync(&mut state.l9_pool, &mut state.l9_live, sv) {
                Some(vv) => {
                    if let Some(dst) = locals.get_mut(local_base + slot as usize) {
                        *dst = vv;
                    }
                }
                None => {
                    state.report_runtime_error(format!(
                        "bytecode VM: cannot sync local `{}` back from an interpreted statement",
                        design.interner.resolve(sym)
                    ));
                    state.stopped = true;
                    state.exit_code = 1;
                }
            }
        }
    }
    state.procs[pid.0 as usize].locals = ev;
    match out {
        crate::eval::StepOutcome::Done => !state.stopped,
        crate::eval::StepOutcome::Stopped => false,
        _ => {
            state.report_runtime_error(
                "bytecode VM: unexpected control flow from an interpreted statement",
            );
            state.stopped = true;
            state.exit_code = 1;
            false
        }
    }
}

fn simval_to_vmval_opt(v: &crate::value::SimVal) -> Option<VmVal> {
    match v {
        crate::value::SimVal::Null => Some(VmVal::Null),
        crate::value::SimVal::Bool(b) => Some(VmVal::Bool(*b)),
        crate::value::SimVal::Int(n) => Some(VmVal::Int(*n)),
        crate::value::SimVal::Logic(l) => Some(VmVal::Logic(*l)),
        crate::value::SimVal::Enum(idx, _) => Some(VmVal::Enum(*idx as u32)),
        crate::value::SimVal::LogicVec {
            bits,
            left,
            dir,
            signed,
            ..
        } if bits.len() <= 64 => {
            let mut val = 0u64;
            let mut xmask = 0u64;
            for &b in bits.iter() {
                val <<= 1;
                xmask <<= 1;
                match b {
                    Logic9::One | Logic9::H => val |= 1,
                    Logic9::Zero | Logic9::L => {}
                    _ => xmask |= 1,
                }
            }
            Some(VmVal::Vec64 { w9: 0,
                val,
                xmask,
                len: bits.len() as u8,
                left: *left as i16,
                dir_to: *dir == Dir::To,
                signed: *signed,
            })
        }
        _ => None,
    }
}

/// A procedure call can run on the VM via `CallInterpProc` when it cannot suspend:
/// a known non-waiting builtin, or a user procedure whose body (and nested package
/// procedure calls) contain no `wait`.
fn call_is_vm_safe(
    design: &ElaboratedDesign,
    inst: InstId,
    hir: &FileHir,
    expr: ExprId,
) -> bool {
    let sym = match &hir.expr(expr).kind {
        Expr::Name(sym) => *sym,
        Expr::Selected { field, .. } => *field,
        Expr::IndexedOrCall { prefix, .. } => match hir.expr(*prefix).kind {
            Expr::Name(s) | Expr::Selected { field: s, .. } => s,
            _ => return false,
        },
        _ => return false,
    };
    let name = design.interner.resolve(sym);
    if name == "stop" || name == "finish" {
        return false;
    }
    let builtin = matches!(
        name,
        "write"
            | "swrite"
            | "hwrite"
            | "bwrite"
            | "owrite"
            | "writeline"
            | "tee"
            | "file_open"
            | "file_close"
            | "flush"
            | "read"
            | "hread"
            | "oread"
            | "bread"
            | "sread"
            | "string_read"
            | "readline"
            | "deallocate"
    );
    let subs = design.lookup_subprograms(inst, sym);
    let mut saw_proc = false;
    for (fidx, d) in subs {
        if let Decl::Subprogram {
            kind: SubprogKind::Procedure,
            decls,
            body: Some(body),
            ..
        } = d
        {
            saw_proc = true;
            if crate::eval::subprogram_may_wait(design, fidx, decls, body, 0) {
                return false;
            }
        }
    }
    builtin || saw_proc
}

/// Writes dirty VM-cached protected fields back into `obj.fields` (same conversion the
/// uncached `StoreField` used) and drops the cache, so the interpreter sees current values.
pub(crate) fn flush_prot_vm_fields(obj: &mut crate::heap::ProtectedObj) {
    if obj.vm_fields.is_empty() {
        return;
    }
    for (v, sym, dirty) in obj.vm_fields.drain(..) {
        if dirty && v != VmVal::Null {
            let sv = match v {
                VmVal::Int(n) => crate::value::SimVal::Int(n),
                other => vmval_to_simval(other),
            };
            obj.fields.insert(sym, sv);
        }
    }
}

fn vmval_to_simval(v: VmVal) -> crate::value::SimVal {
    match v {
        VmVal::Null | VmVal::Arr(_) | VmVal::Ext(_) => crate::value::SimVal::Null,
        VmVal::Real(b) => crate::value::SimVal::Real(f64::from_bits(b)),
        VmVal::Bool(b) => crate::value::SimVal::Bool(b),
        VmVal::Int(n) => crate::value::SimVal::Int(n),
        VmVal::Logic(l) => crate::value::SimVal::Logic(l),
        VmVal::Enum(e) => crate::value::SimVal::Int(e as i64),
        VmVal::OthersLogic(l) => crate::value::SimVal::Logic(l),
        VmVal::Vec64 { w9: _,
            val,
            xmask,
            len,
            left,
            dir_to,
            signed,
        } => {
            let mut bits = Vec::with_capacity(len as usize);
            for i in 0..len as usize {
                let shift = (len as usize - 1) - i;
                let l = if ((xmask >> shift) & 1) != 0 {
                    Logic9::X
                } else if ((val >> shift) & 1) != 0 {
                    Logic9::One
                } else {
                    Logic9::Zero
                };
                bits.push(l);
            }
            let right = if dir_to {
                left as i64 + len as i64 - 1
            } else {
                left as i64 - len as i64 + 1
            };
            crate::value::SimVal::LogicVec {
                bits: crate::value::SmallBits::from_slice(&bits),
                left: left as i64,
                right,
                dir: if dir_to { Dir::To } else { Dir::Downto },
                signed,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Wave 6 (W6-2): exact 9-state side buffer.
//
// `Vec64.w9 == 0`: every `xmask` lane is 'X' (pre-wave-6 semantics).
// `1..=L9_CAP`: index into `SimState.l9_pool`, one exact Logic9 byte per lane
// (MSB lane first). Entries are immutable; any change allocates a new entry, so
// aliasing is impossible. `val`/`xmask` always keep the lossy projection that
// `decode_logic9_bytes` produces (L -> 0, H -> 1, U/Z/W/- -> X), so a consumer
// that ignores `w9` behaves exactly as before wave 6, never worse.
// Handles with bit 15 set are reserved for compile-time constants (not yet used)
// and are never touched by `l9_gc`.
// ---------------------------------------------------------------------------

/// Pool size that triggers a compaction at the next GC point.
pub(crate) const L9_GC_AT: usize = 16384;
/// Hard cap on live pool entries (handles 1..=L9_CAP).
pub(crate) const L9_CAP: usize = 32767;

#[inline(always)]
fn vec_w9(v: &VmVal) -> u16 {
    if let VmVal::Vec64 { w9, .. } = *v { w9 } else { 0 }
}

/// Scalar logic value outside {X, 0, 1}.
#[inline(always)]
fn logic_is_weird(v: &VmVal) -> bool {
    matches!(v, VmVal::Logic(l) if !matches!(l, Logic9::X | Logic9::Zero | Logic9::One))
}

#[cold]
fn l9_alloc(state: &mut SimState, bytes: &[u8]) -> u16 {
    if state.l9_pool.len() > L9_CAP {
        state.report_runtime_error("bytecode VM: 9-state value pool exhausted");
        return 0;
    }
    let mut e = [0u8; 64];
    let n = bytes.len().min(64);
    e[..n].copy_from_slice(&bytes[..n]);
    state.l9_pool.push(e);
    state.l9_live = true;
    (state.l9_pool.len() - 1) as u16
}

/// Build an exact `Vec64` from ≤64 Logic9 bytes (MSB first).
#[cold]
fn l9_vec_from_bytes(
    state: &mut SimState,
    bytes: &[u8],
    left: i16,
    dir_to: bool,
    signed: bool,
) -> VmVal {
    let (val, xmask) = decode_logic9_bytes(bytes);
    let w9 = if bytes.iter().all(|&b| matches!(b, 1..=3)) {
        0
    } else {
        l9_alloc(state, bytes)
    };
    VmVal::Vec64 {
        w9,
        val,
        xmask,
        len: bytes.len() as u8,
        left,
        dir_to,
        signed,
    }
}

/// W6-5b: zero-delay write of one record-signal field (cold; mirrors the interpreter's
/// sub-offset `push_delta_at_drv`).
#[cold]
#[inline(never)]
fn exec_store_sig_field(
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    d: SigFieldDesc,
    v: VmVal,
) -> bool {
    let n = d.len as usize;
    let mut bytes = SmallBytes::zeroed(n);
    match (d.kind, v) {
        (0, VmVal::Logic(l) | VmVal::OthersLogic(l)) => bytes[0] = l as u8,
        (1, VmVal::Bool(b)) => bytes[0] = b as u8,
        (2, VmVal::Logic(l) | VmVal::OthersLogic(l)) => bytes[0] = (l == Logic9::One) as u8,
        (3, VmVal::Enum(i)) => bytes[0] = i as u8,
        (5, VmVal::OthersLogic(l)) => bytes.fill(l as u8),
        (5, v @ VmVal::Vec64 { len, .. }) if len as usize == n => {
            let mut out = [0u8; 64];
            let k = l9_vec_bytes(&state.l9_pool, &v, &mut out);
            bytes[..k.min(n)].copy_from_slice(&out[..k.min(n)]);
        }
        _ => {
            state.report_runtime_error("bytecode VM: unsupported record field store value");
            return false;
        }
    }
    if (d.off as usize) + n > design.signal(d.sig).state_bytes {
        state.report_runtime_error("bytecode VM: record field out of range");
        return false;
    }
    state.push_delta_at_drv(
        d.sig,
        d.off as usize,
        bytes,
        false,
        d.assign,
        crate::provenance::WriteKind::Normal,
        pid.0,
    );
    true
}

/// W6-5: a vector record-signal field holding U/Z/W/L/H/- lanes, read exactly.
#[cold]
#[inline(never)]
fn l9_sig_field_vec(state: &mut SimState, design: &ElaboratedDesign, d: SigFieldDesc) -> VmVal {
    let (o, n) = (d.off as usize, d.len as usize);
    let mut buf = [0u8; 64];
    let k = n.min(64);
    if let Some(b) = state.sig_bytes(design, d.sig).get(o..o + k) {
        buf[..k].copy_from_slice(b);
    }
    l9_vec_from_bytes(state, &buf[..k], d.left, d.dir_to, false)
}

/// Exact Logic9 bytes of a `Vec64` (MSB first) into `out`; returns the lane count.
fn l9_vec_bytes(pool: &[[u8; 64]], v: &VmVal, out: &mut [u8; 64]) -> usize {
    let VmVal::Vec64 {
        w9, val, xmask, len, ..
    } = *v
    else {
        return 0;
    };
    let n = (len as usize).min(64);
    if w9 != 0
        && w9 < 0x8000
        && let Some(e) = pool.get(w9 as usize)
    {
        out[..n].copy_from_slice(&e[..n]);
        return n;
    }
    for (i, o) in out.iter_mut().enumerate().take(n) {
        let shift = n - 1 - i;
        *o = if ((xmask >> shift) & 1) != 0 {
            Logic9::X as u8
        } else if ((val >> shift) & 1) != 0 {
            Logic9::One as u8
        } else {
            Logic9::Zero as u8
        };
    }
    n
}

/// Exact `VmVal -> SimVal` (honours `w9`).
pub(crate) fn vmval_to_simval_st(pool: &[[u8; 64]], v: VmVal) -> crate::value::SimVal {
    if let VmVal::Vec64 {
        w9,
        len,
        left,
        dir_to,
        signed,
        ..
    } = v
        && w9 != 0
    {
        let mut b = [0u8; 64];
        let n = l9_vec_bytes(pool, &v, &mut b);
        let bits: Vec<Logic9> = b[..n].iter().map(|&x| Logic9::from_byte(x)).collect();
        let right = if dir_to {
            left as i64 + len as i64 - 1
        } else {
            left as i64 - len as i64 + 1
        };
        return crate::value::SimVal::LogicVec {
            bits: crate::value::SmallBits::from_slice(&bits),
            left: left as i64,
            right,
            dir: if dir_to { Dir::To } else { Dir::Downto },
            signed,
        };
    }
    vmval_to_simval(v)
}

/// Exact `SimVal -> VmVal` for ≤64-lane logic vectors holding U/Z/W/L/H/-.
/// `None` for anything else (callers then use the plain converters).
pub(crate) fn l9_from_simval(state: &mut SimState, sv: &crate::value::SimVal) -> Option<VmVal> {
    let crate::value::SimVal::LogicVec {
        bits,
        left,
        dir,
        signed,
        ..
    } = sv
    else {
        return None;
    };
    if bits.is_empty() || bits.len() > 64 {
        return None;
    }
    if bits
        .iter()
        .all(|l| matches!(l, Logic9::X | Logic9::Zero | Logic9::One))
    {
        return None;
    }
    let mut b = [0u8; 64];
    for (o, l) in b.iter_mut().zip(bits.iter()) {
        *o = *l as u8;
    }
    Some(l9_vec_from_bytes(
        state,
        &b[..bits.len()],
        *left as i16,
        *dir == Dir::To,
        *signed,
    ))
}

/// Exact `SimVal -> VmVal` for the VM/interpreter sync sites (disjoint pool borrow).
/// Falls back to the lossy converter for plain values and, never silently in the
/// VM proper, when the pool is full at a sync point (the next GC point compacts it).
pub(crate) fn simval_to_vmval_sync(
    pool: &mut Vec<[u8; 64]>,
    live: &mut bool,
    sv: &crate::value::SimVal,
) -> Option<VmVal> {
    if let crate::value::SimVal::LogicVec {
        bits,
        left,
        dir,
        signed,
        ..
    } = sv
        && !bits.is_empty()
        && bits.len() <= 64
        && pool.len() <= L9_CAP
        && !bits
            .iter()
            .all(|l| matches!(l, Logic9::X | Logic9::Zero | Logic9::One))
    {
        let mut b = [0u8; 64];
        for (o, l) in b.iter_mut().zip(bits.iter()) {
            *o = *l as u8;
        }
        let (val, xmask) = decode_logic9_bytes(&b[..bits.len()]);
        pool.push(b);
        *live = true;
        return Some(VmVal::Vec64 {
            w9: (pool.len() - 1) as u16,
            val,
            xmask,
            len: bits.len() as u8,
            left: *left as i16,
            dir_to: *dir == Dir::To,
            signed: *signed,
        });
    }
    simval_to_vmval_opt(sv)
}

/// Convert an interpreter result back to a `VmVal`, exactly.
fn l9_result(state: &mut SimState, r: crate::value::SimVal) -> VmVal {
    if let Some(v) = l9_from_simval(state, &r) {
        return v;
    }
    simval_to_vmval_opt(&r).unwrap_or(VmVal::Null)
}

/// Binary op with a 9-state operand: delegate to the interpreter's own operator.
#[cold]
#[inline(never)]
fn l9_binary(state: &mut SimState, op: BinaryOp, lv: VmVal, rv: VmVal) -> VmVal {
    let a = vmval_to_simval_st(&state.l9_pool, lv);
    let b = vmval_to_simval_st(&state.l9_pool, rv);
    let r = crate::eval::eval_binary(op, a, b);
    l9_result(state, r)
}

/// Unary op with a 9-state operand: delegate to the interpreter's own operator.
#[cold]
#[inline(never)]
fn l9_unary(state: &mut SimState, op: UnaryOp, rv: VmVal) -> VmVal {
    let a = vmval_to_simval_st(&state.l9_pool, rv);
    let r = crate::eval::eval_unary(op, a);
    l9_result(state, r)
}

/// Exact load of a packed logic-vector signal that currently holds U/Z/W/L/H/-.
/// Memoized per activation so polling a 'Z' bus does not allocate per read.
#[cold]
#[inline(never)]
fn l9_load_sig(
    state: &mut SimState,
    design: &ElaboratedDesign,
    sig: SigId,
    m: SigVmMeta,
) -> VmVal {
    if m.len == 0 {
        return VmVal::Vec64 {
            w9: 0,
            val: 0,
            xmask: 0,
            len: 0,
            left: m.left,
            dir_to: m.dir_to,
            signed: m.signed,
        };
    }
    let si = sig.0;
    let mut memo_h = 0u16;
    for &(s, h) in &state.l9_sig_memo {
        if s == si {
            memo_h = h;
            break;
        }
    }
    if memo_h != 0 {
        let idx = si as usize;
        return VmVal::Vec64 {
            w9: memo_h,
            val: state.sig_packed_val[idx],
            xmask: state.sig_packed_xmask[idx],
            len: m.len,
            left: m.left,
            dir_to: m.dir_to,
            signed: m.signed,
        };
    }
    state.sync_one_sig(design, sig);
    let mut b = [0u8; 64];
    let n = {
        let raw = state.sig_bytes(design, sig);
        let n = raw.len().min(64);
        b[..n].copy_from_slice(&raw[..n]);
        n
    };
    let v = l9_vec_from_bytes(state, &b[..n], m.left, m.dir_to, m.signed);
    let h = vec_w9(&v);
    if h != 0 {
        state.l9_sig_memo.push((si, h));
    }
    v
}

/// `LoadSig` of a packed vector while some vector signal holds 9-state values.
#[cold]
#[inline(never)]
fn l9_load_sig_maybe(
    state: &mut SimState,
    design: &ElaboratedDesign,
    sig: SigId,
    m: SigVmMeta,
) -> VmVal {
    if m.len == 0 {
        return l9_load_sig(state, design, sig, m);
    }
    let si = sig.0 as usize;
    if state.sig_has_non_01x[si] {
        return l9_load_sig(state, design, sig, m);
    }
    VmVal::Vec64 {
        w9: 0,
        val: state.sig_packed_val[si],
        xmask: state.sig_packed_xmask[si],
        len: m.len,
        left: m.left,
        dir_to: m.dir_to,
        signed: m.signed,
    }
}

/// Generic binary op once 9-state values may be live (checks the handles itself).
#[cold]
#[inline(never)]
fn l9_binary_maybe(state: &mut SimState, op: BinaryOp, lv: VmVal, rv: VmVal) -> VmVal {
    if (vec_w9(&lv) | vec_w9(&rv)) != 0
        || (op == BinaryOp::Concat && (logic_is_weird(&lv) || logic_is_weird(&rv)))
    {
        l9_binary(state, op, lv, rv)
    } else {
        vm_binary(op, lv, rv)
    }
}

/// `Unary` once 9-state values may be live.
#[cold]
#[inline(never)]
fn l9_unary_maybe(state: &mut SimState, op: UnaryOp, rv: VmVal) -> VmVal {
    if vec_w9(&rv) != 0 {
        l9_unary(state, op, rv)
    } else {
        vm_unary(op, rv)
    }
}

/// Exact signal encoding of a `Vec64` that carries a 9-state handle.
#[cold]
#[inline(never)]
fn l9_encode_sig(state: &SimState, info: &forkline_elab::SignalInfo, val: VmVal) -> SmallBytes {
    let len = info.state_bytes.max(1);
    let mut out = SmallBytes::zeroed(len);
    let mut b = [0u8; 64];
    let n = l9_vec_bytes(&state.l9_pool, &val, &mut b);
    let k = n.min(len);
    out[..k].copy_from_slice(&b[..k]);
    out
}

/// Fill a `Vec64` of `len` lanes with one 9-state value (`(others => 'Z')`).
#[cold]
#[inline(never)]
fn l9_fill(state: &mut SimState, l: Logic9, len: u8, left: i16, dir_to: bool, signed: bool) -> VmVal {
    let b = [l as u8; 64];
    l9_vec_from_bytes(state, &b[..(len as usize).min(64)], left, dir_to, signed)
}

/// Compacting GC of the 9-state pool. Only call where every live `VmVal` is in a
/// root: the running `stack`/`locals`, every `ProcRuntime.vm_locals`, protected
/// `vm_fields` caches and the per-activation signal memo (`vm_exec_depth == 1`).
#[cold]
#[inline(never)]
pub(crate) fn l9_gc(state: &mut SimState, stack: &mut [VmVal], locals: &mut [VmVal]) {
    let n = state.l9_pool.len();
    let mut remap = vec![0u16; n];
    fn mark(v: &VmVal, remap: &mut [u16]) {
        if let VmVal::Vec64 { w9, .. } = *v
            && w9 != 0
            && (w9 as usize) < remap.len()
        {
            remap[w9 as usize] = 1;
        }
    }
    for v in stack.iter().chain(locals.iter()) {
        mark(v, &mut remap);
    }
    for p in &state.procs {
        for v in &p.vm_locals {
            mark(v, &mut remap);
        }
    }
    for o in state.protected.objs.iter().flatten() {
        for (v, _, _) in &o.vm_fields {
            mark(v, &mut remap);
        }
    }
    for &(_, h) in &state.l9_sig_memo {
        if (h as usize) < n {
            remap[h as usize] = 1;
        }
    }
    let mut pool: Vec<[u8; 64]> = Vec::with_capacity(n.min(L9_GC_AT));
    pool.push([0u8; 64]);
    for (i, r) in remap.iter_mut().enumerate().skip(1) {
        if *r != 0 {
            pool.push(state.l9_pool[i]);
            *r = (pool.len() - 1) as u16;
        }
    }
    fn fix(v: &mut VmVal, remap: &[u16]) {
        if let VmVal::Vec64 { w9, .. } = v
            && *w9 != 0
            && (*w9 as usize) < remap.len()
        {
            *w9 = remap[*w9 as usize];
        }
    }
    for v in stack.iter_mut().chain(locals.iter_mut()) {
        fix(v, &remap);
    }
    for p in &mut state.procs {
        for v in &mut p.vm_locals {
            fix(v, &remap);
        }
    }
    for o in state.protected.objs.iter_mut().flatten() {
        for (v, _, _) in &mut o.vm_fields {
            fix(v, &remap);
        }
    }
    for e in &mut state.l9_sig_memo {
        if (e.1 as usize) < n {
            e.1 = remap[e.1 as usize];
        }
    }
    state.l9_pool = pool;
}

/// Lane position (0 = leftmost/MSB) of element index `e` in a vector.
#[inline]
fn l9_pos(left: i16, dir_to: bool, e: i64) -> i64 {
    if dir_to { e - left as i64 } else { left as i64 - e }
}

/// `SliceConst` while 9-state values may be live.
#[cold]
#[inline(never)]
fn l9_slice_maybe(state: &mut SimState, pv: VmVal, sl: i16, sd: bool, sr: i16) -> VmVal {
    let r = vm_slice(pv, sl, sd, sr);
    let (VmVal::Vec64 { w9, left, dir_to, .. }, VmVal::Vec64 { len: rl, left: rleft, dir_to: rdir, signed, .. }) = (pv, r) else {
        return r;
    };
    if w9 == 0 {
        return r;
    }
    let mut src = [0u8; 64];
    let n = l9_vec_bytes(&state.l9_pool, &pv, &mut src);
    let mut out = [0u8; 64];
    for (j, o) in out.iter_mut().enumerate().take(rl as usize) {
        let e = if rdir { rleft as i64 + j as i64 } else { rleft as i64 - j as i64 };
        let p = l9_pos(left, dir_to, e);
        if p < 0 || p as usize >= n {
            return r;
        }
        *o = src[p as usize];
    }
    l9_vec_from_bytes(state, &out[..rl as usize], rleft, rdir, signed)
}

/// `IndexDyn` while 9-state values may be live.
#[cold]
#[inline(never)]
fn l9_index_maybe(state: &mut SimState, pv: VmVal, idx: i64) -> VmVal {
    let r = vm_index(pv, idx);
    if let VmVal::Vec64 { w9, left, dir_to, .. } = pv
        && w9 != 0
        && let VmVal::Logic(_) = r
    {
        let mut src = [0u8; 64];
        let n = l9_vec_bytes(&state.l9_pool, &pv, &mut src);
        let p = l9_pos(left, dir_to, idx);
        if p >= 0 && (p as usize) < n {
            return VmVal::Logic(Logic9::from_byte(src[p as usize]));
        }
    }
    r
}

/// Shifts/rotates of a 9-state vector (`kind`: 0 shift_right, 1 shift_left,
/// 2 rotate_left, 3 rotate_right). Fill is '0', or the sign lane for signed shift_right.
#[cold]
#[inline(never)]
fn l9_shift(state: &mut SimState, v: VmVal, n: u32, kind: u8) -> VmVal {
    let VmVal::Vec64 { left, dir_to, signed, .. } = v else {
        return v;
    };
    let mut b = [0u8; 64];
    let len = l9_vec_bytes(&state.l9_pool, &v, &mut b);
    let mut out = [Logic9::Zero as u8; 64];
    if len > 0 {
        let k = n as usize;
        for (i, o) in out.iter_mut().enumerate().take(len) {
            *o = match kind {
                0 => {
                    if i < k {
                        if signed { b[0] } else { Logic9::Zero as u8 }
                    } else {
                        b[i - k]
                    }
                }
                1 => {
                    if i + k < len { b[i + k] } else { Logic9::Zero as u8 }
                }
                2 => b[(i + k % len) % len],
                _ => b[(i + len - k % len) % len],
            };
        }
    }
    l9_vec_from_bytes(state, &out[..len], left, dir_to, signed)
}

/// Back-edge GC point (every 256 back-edges while 9-state values are live).
#[cold]
#[inline(never)]
fn l9_gc_point(state: &mut SimState, stack: &mut [VmVal], locals: &mut [VmVal]) {
    if state.l9_pool.len() > L9_GC_AT && state.vm_exec_depth == 1 {
        l9_gc(state, stack, locals);
    }
}

/// VM top-level entry bookkeeping: depth counter, per-activation memo, GC.
/// `allow_gc` is false for the bridge entry, whose `args` are not a GC root yet.
#[inline(always)]
fn l9_enter(state: &mut SimState, allow_gc: bool) {
    state.vm_exec_depth += 1;
    if state.vm_exec_depth == 1 {
        if !state.l9_sig_memo.is_empty() {
            state.l9_sig_memo.clear();
        }
        if allow_gc && state.l9_pool.len() > L9_GC_AT {
            l9_gc(state, &mut [], &mut []);
        }
        state.l9_live = state.l9_pool.len() > 1;
    }
}

enum IntArrAccess {
    Value(i64),
    OutOfRange,
    Unavailable,
}

fn int_arr_pos(left: i64, dir: Dir, right: i64, idx: i64, len: usize) -> Option<usize> {
    let lo = left.min(right);
    let hi = left.max(right);
    if idx < lo || idx > hi {
        return None;
    }
    let pos = if dir == Dir::To {
        idx - left
    } else {
        left - idx
    };
    if pos >= 0 && (pos as usize) < len {
        Some(pos as usize)
    } else {
        None
    }
}

fn int_arr_read(state: &SimState, pid: ProcId, sym: Symbol, idx: i64) -> IntArrAccess {
    match state.procs[pid.0 as usize].locals.get(&sym) {
        Some(crate::value::SimVal::Array {
            elems,
            left,
            dir,
            right,
        }) => match int_arr_pos(*left, *dir, *right, idx, elems.len()) {
            Some(pos) => match &elems[pos] {
                crate::value::SimVal::Int(n) => IntArrAccess::Value(*n),
                _ => IntArrAccess::Unavailable,
            },
            None => IntArrAccess::OutOfRange,
        },
        _ => IntArrAccess::Unavailable,
    }
}

fn int_arr_write(state: &mut SimState, pid: ProcId, sym: Symbol, idx: i64, n: i64) -> IntArrAccess {
    match state.procs[pid.0 as usize].locals.get_mut(&sym) {
        Some(crate::value::SimVal::Array {
            elems,
            left,
            dir,
            right,
        }) => {
            let len = elems.len();
            match int_arr_pos(*left, *dir, *right, idx, len) {
                Some(pos) => {
                    elems[pos] = crate::value::SimVal::Int(n);
                    IntArrAccess::Value(n)
                }
                None => IntArrAccess::OutOfRange,
            }
        }
        _ => IntArrAccess::Unavailable,
    }
}

#[allow(clippy::too_many_arguments)]
#[inline]
fn exec_code(
    prog: &CompiledProgram,
    compiled: &CompiledProc,
    code: &[Instr],
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    stack: &mut Vec<VmVal>,
    locals: &mut Vec<VmVal>,
    local_base: usize,
    start_pc: usize,
    mut wait_ctrl: Option<(&mut usize, usize)>,
    bail_state: &mut u8,
    quiet: bool,
) -> Option<VmVal> {
    let mut pc: usize = start_pc;
    let mut vm_steps: usize = 0;
    let max_vm_steps = state.max_loop_iters.max(1);
    while pc < code.len() {
        match code[pc] {
            Instr::PushConst(idx) => stack.push(prog.consts[idx as usize]),
            Instr::LoadSig(sig) => {
                let si = sig.0 as usize;
                let m = prog.sig_meta[si];
                let v = match m.kind {
                    PackedKind::LogicVec64 => {
                        if state.non_01x_vec_count != 0 {
                            l9_load_sig_maybe(state, design, sig, m)
                        } else {
                            VmVal::Vec64 { w9: 0,
                                val: state.sig_packed_val[si],
                                xmask: state.sig_packed_xmask[si],
                                len: m.len,
                                left: m.left,
                                dir_to: m.dir_to,
                                signed: m.signed,
                            }
                        }
                    }
                    PackedKind::Logic9 => {
                        VmVal::Logic(Logic9::from_byte(state.sig_packed_val[si] as u8))
                    }
                    PackedKind::Bool => VmVal::Bool(state.sig_packed_val[si] != 0),
                    PackedKind::BitEnum => VmVal::Logic(if state.sig_packed_val[si] != 0 {
                        Logic9::One
                    } else {
                        Logic9::Zero
                    }),
                    PackedKind::Enum => VmVal::Enum(state.sig_packed_val[si] as u32),
                    PackedKind::Int => VmVal::Int(state.sig_packed_val[si] as i64),
                    PackedKind::None => {
                        decode_vm_sig(design.signal(sig), state.sig_bytes(design, sig))
                    }
                };
                stack.push(v);
            }
            Instr::LoadLocal(slot) => {
                stack.push(locals[local_base + slot as usize]);
            }
            Instr::StoreLocalChecked { slot, idx } => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                if let VmVal::Int(n) = v
                    && state.strict_runtime
                {
                    let d = &prog.range_checks[idx as usize];
                    if n < d.lo || n > d.hi {
                        range_violation_cold(state, design, n, d);
                        return None;
                    }
                }
                locals[local_base + slot as usize] = v;
            }
            Instr::StoreLocal(slot) => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                if state.strict_runtime && local_base == 0 {
                    if let (Some(&Some((lo, hi))), VmVal::Int(n)) =
                        (compiled.local_ranges.get(slot as usize), v)
                        && (n < lo || n > hi) {
                            vm_local_range_error(state, design, compiled, slot, n, lo, hi, pc);
                            return None;
                        }
                    if let (Some(&Some(expected_len)), VmVal::Vec64 { len, .. }) =
                        (compiled.local_vec_lens.get(slot as usize), v)
                        && len != expected_len {
                            let nm = compiled
                                .local_names
                                .iter()
                                .find(|(s, _)| *s == slot)
                                .map(|(_, sym)| design.interner.display(*sym).to_string());
                            state.report_runtime_error(crate::state::fmt_length_mismatch(
                                "variable",
                                nm.as_deref(),
                                len as usize,
                                expected_len as usize,
                            ));
                            return None;
                        }
                }
                let dst = &mut locals[local_base + slot as usize];
                if let (
                    VmVal::Vec64 {
                        len,
                        left,
                        dir_to,
                        signed,
                        ..
                    },
                    VmVal::OthersLogic(l),
                ) = (*dst, v)
                {
                    let m = mask_bits(len);
                    let (bits, xm) = match l {
                        Logic9::Zero => (0, 0),
                        Logic9::One => (m, 0),
                        Logic9::X => (0, m),
                        _ => {
                            let nv = l9_fill(state, l, len, left, dir_to, signed);
                            locals[local_base + slot as usize] = nv;
                            pc += 1;
                            continue;
                        }
                    };
                    *dst = VmVal::Vec64 { w9: 0,
                        val: bits,
                        xmask: xm,
                        len,
                        left,
                        dir_to,
                        signed,
                    };
                } else if let (
                    VmVal::Vec64 {
                        len,
                        left,
                        dir_to,
                        signed,
                        ..
                    },
                    VmVal::Vec64 {
                        val: nv,
                        xmask: nx,
                        len: nlen,
                        w9: nw9,
                        ..
                    },
                ) = (*dst, v)
                {
                    let use_len = if nlen == len { len } else { nlen };
                    let m = mask_bits(use_len);
                    *dst = VmVal::Vec64 { w9: nw9,
                        val: nv & m,
                        xmask: nx & m,
                        len: use_len,
                        left,
                        dir_to,
                        signed,
                    };
                } else {
                    *dst = v;
                }
            }
            Instr::StoreLocalIdx { slot, .. } => {
                let val = stack.pop().unwrap_or(VmVal::Null);
                let idx = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                if let VmVal::Vec64 {
                    val: ref mut bits,
                    xmask: ref mut xm,
                    len,
                    left,
                    dir_to,
                    ..
                } = locals[local_base + slot as usize]
                {
                    let pos = if dir_to {
                        idx - left as i64
                    } else {
                        left as i64 - idx
                    };
                    if pos >= 0 && (pos as usize) < len as usize {
                        let shift = (len as usize - 1) - pos as usize;
                        let bit_mask = 1u64 << shift;
                        if let VmVal::Logic(l) = val {
                            match l {
                                Logic9::Zero | Logic9::L => {
                                    *bits &= !bit_mask;
                                    *xm &= !bit_mask;
                                }
                                Logic9::One | Logic9::H => {
                                    *bits |= bit_mask;
                                    *xm &= !bit_mask;
                                }
                                _ => {
                                    *bits &= !bit_mask;
                                    *xm |= bit_mask;
                                }
                            }
                        }
                    } else if state.strict_runtime {
                        let cur = locals[local_base + slot as usize];
                        vm_local_vec_oob_cold(state, design, prog, compiled, pid, code[pc], idx, cur);
                        return None;
                    }
                }
            }
            Instr::LoadIntArrElem { arr: idx, ity } => {
                let index = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                let sym = prog.arr_syms[idx as usize];
                let loaded = int_arr_read(state, pid, sym, index);
                match loaded {
                    IntArrAccess::Value(n) => stack.push(VmVal::Int(n)),
                    IntArrAccess::OutOfRange => {
                        return vm_int_arr_oob_cold(state, design, prog, pid, ity, sym, index);
                    }
                    IntArrAccess::Unavailable => {
                        state.report_runtime_error(
                            "bytecode VM: integer array local unavailable",
                        );
                        state.stopped = true;
                        state.exit_code = 1;
                        return None;
                    }
                }
            }
            Instr::StoreIntArrElem { arr: idx, ity } => {
                let val = stack.pop().and_then(|v| v.to_int());
                let index = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                let Some(n) = val else {
                    state.report_runtime_error("bytecode VM: integer array local unavailable");
                    state.stopped = true;
                    state.exit_code = 1;
                    return None;
                };
                let sym = prog.arr_syms[idx as usize];
                match int_arr_write(state, pid, sym, index, n) {
                    IntArrAccess::Value(_) => {}
                    IntArrAccess::OutOfRange => {
                        return vm_int_arr_oob_cold(state, design, prog, pid, ity, sym, index);
                    }
                    IntArrAccess::Unavailable => {
                        state.report_runtime_error(
                            "bytecode VM: integer array local unavailable",
                        );
                        state.stopped = true;
                        state.exit_code = 1;
                        return None;
                    }
                }
            }
            Instr::FillIntArr(idx) => {
                let Some(n) = stack.pop().and_then(|v| v.to_int()) else {
                    state.report_runtime_error("bytecode VM: integer array local unavailable");
                    state.stopped = true;
                    state.exit_code = 1;
                    return None;
                };
                let sym = prog.arr_syms[idx as usize];
                let filled = match state.procs[pid.0 as usize].locals.get_mut(&sym) {
                    Some(crate::value::SimVal::Array { elems, .. }) => {
                        for el in elems.iter_mut() {
                            *el = crate::value::SimVal::Int(n);
                        }
                        true
                    }
                    _ => false,
                };
                if !filled {
                    state.report_runtime_error("bytecode VM: integer array local unavailable");
                    state.stopped = true;
                    state.exit_code = 1;
                    return None;
                }
            }
            Instr::LoadRamElem(desc_idx) => {
                let RamLoadDesc {
                    sig,
                    left,
                    dir_to,
                    elem_bytes,
                    elem_left,
                    elem_dir_to,
                    elem_is_scalar_logic,
                    elem_signed,
                    ..
                } = prog.ram_loads[desc_idx as usize];
                let idx = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                let pos = if dir_to { idx - left } else { left - idx };
                let eb = elem_bytes as usize;
                let sig_len = design.signal(sig).state_bytes;
                let byte_off_opt = if pos >= 0 {
                    (pos as usize)
                        .checked_mul(eb)
                        .filter(|&off| off.saturating_add(eb) <= sig_len)
                } else {
                    None
                };
                if let Some(byte_off) = byte_off_opt {
                    let mut collided_seed: Option<u8> = None;
                    if state.rdw_chaos.is_some() {
                        let same_write = state
                            .delta_updates
                            .iter()
                            .any(|u| u.sig == sig && u.sub_offset == byte_off);
                        let now_fs = state.now_fs;
                        let upd_idx = state.delta_updates.len();
                        if let Some(ref mut rdw) = state.rdw_chaos {
                            if rdw.last_fs != now_fs {
                                rdw.last_fs = now_fs;
                                rdw.reads_this_ts.clear();
                            }
                            if same_write {
                                rdw.collisions += 1;
                                collided_seed = Some(rdw.corrupt_seed);
                            } else {
                                rdw.reads_this_ts.push((sig, byte_off, upd_idx));
                            }
                        }
                    }
                    let raw = state.sig_bytes(design, sig);
                    let slice = &raw[byte_off..byte_off + eb];
                    if elem_is_scalar_logic {
                        if *bail_state == 0
                            && collided_seed.is_none()
                            && compiled.has_concat
                            && !matches!(slice[0], 1..=3)
                        {
                            *bail_state = 2;
                            return None;
                        }
                        let l = if let Some(seed) = collided_seed {
                            if (seed & 1) != 0 {
                                Logic9::One
                            } else {
                                Logic9::Zero
                            }
                        } else {
                            Logic9::from_byte(slice[0])
                        };
                        stack.push(VmVal::Logic(l));
                    } else if let Some(seed) = collided_seed {
                        let mut val = 0u64;
                        for i in 0..eb {
                            val <<= 1;
                            let bit_pos = (eb - 1 - i) & 7;
                            if ((seed >> bit_pos) & 1) != 0 {
                                val |= 1;
                            }
                        }
                        stack.push(VmVal::Vec64 { w9: 0,
                            val,
                            xmask: 0,
                            len: eb as u8,
                            left: elem_left,
                            dir_to: elem_dir_to,
                            signed: elem_signed,
                        });
                    } else {
                        if *bail_state == 0 && slice.iter().any(|&b| !matches!(b, 1..=3)) {
                            *bail_state = 2;
                            return None;
                        }
                        let (val, xmask) = decode_logic9_bytes(slice);
                        stack.push(VmVal::Vec64 { w9: 0,
                            val,
                            xmask,
                            len: eb as u8,
                            left: elem_left,
                            dir_to: elem_dir_to,
                            signed: elem_signed,
                        });
                    }
                } else {
                    if state.strict_runtime
                        && vm_ram_oob_cold(state, design, prog, pid, desc_idx, false, sig_len > 0, idx)
                    {
                        return None;
                    }
                    stack.push(VmVal::Null);
                }
            }
            Instr::RisingEdge(sig) => {
                let matched = state.has_event(sig) && state.is_edge(sig, true);
                stack.push(VmVal::Bool(matched));
            }
            Instr::FallingEdge(sig) => {
                let matched = state.has_event(sig) && state.is_edge(sig, false);
                stack.push(VmVal::Bool(matched));
            }
            Instr::SigEvent(sig) => {
                stack.push(VmVal::Bool(state.has_event(sig)));
            }
            Instr::Unary(op) => {
                let rv = stack.pop().unwrap_or(VmVal::Null);
                if state.strict_runtime
                    && let VmVal::Int(n) = rv
                        && crate::eval::check_i32_unary(op, n).is_none() {
                            state.report_runtime_error(format!(
                                "integer overflow in unary operation on {n}"
                            ));
                            return None;
                        }
                let r = if state.l9_live {
                    l9_unary_maybe(state, op, rv)
                } else {
                    vm_unary(op, rv)
                };
                stack.push(r);
            }
            Instr::Binary(op) => {
                let rv = stack.pop().unwrap_or(VmVal::Null);
                let lv = stack.pop().unwrap_or(VmVal::Null);
                let Some(r) = exec_binary(state, op, lv, rv) else {
                    vm_binary_fail_cold(state, prog, compiled, code, pc);
                    return None;
                };
                stack.push(r);
            }
            Instr::BinLC { slot, cidx, op } => {
                let lv = locals[local_base + slot as usize];
                let rv = prog.consts[cidx as usize];
                let Some(r) = exec_binary(state, op, lv, rv) else {
                    vm_binary_fail_cold(state, prog, compiled, code, pc);
                    return None;
                };
                stack.push(r);
                pc += 2;
            }
            Instr::BinLL { a, b, op } => {
                let lv = locals[local_base + a as usize];
                let rv = locals[local_base + b as usize];
                let Some(r) = exec_binary(state, op, lv, rv) else {
                    vm_binary_fail_cold(state, prog, compiled, code, pc);
                    return None;
                };
                stack.push(r);
                pc += 2;
            }
            Instr::SliceConst { left, dir_to, right } => {
                let pv = stack.pop().unwrap_or(VmVal::Null);
                let r = if state.l9_live {
                    l9_slice_maybe(state, pv, left, dir_to, right)
                } else {
                    vm_slice(pv, left, dir_to, right)
                };
                stack.push(r);
            }
            Instr::ArrLoad { slot, name, ity } => {
                let idx = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                let VmVal::Arr(h) = locals[local_base + slot as usize] else {
                    state.report_runtime_error("bytecode VM: array handle missing");
                    return None;
                };
                let a = &state.vm_arrs[h as usize];
                let pos = idx - a.left;
                if pos < 0 || pos as usize >= a.data.len() {
                    return vm_arr_oob_cold(state, design, prog, pid, name, ity, idx, h);
                }
                stack.push(VmVal::Int(a.data[pos as usize]));
            }
            Instr::ArrStore { slot, name, ity } => {
                let v = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                let idx = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                let VmVal::Arr(h) = locals[local_base + slot as usize] else {
                    state.report_runtime_error("bytecode VM: array handle missing");
                    return None;
                };
                let a = &mut state.vm_arrs[h as usize];
                let pos = idx - a.left;
                if pos < 0 || pos as usize >= a.data.len() {
                    return vm_arr_oob_cold(state, design, prog, pid, name, ity, idx, h);
                }
                a.data[pos as usize] = v;
            }
            Instr::ArrAttr { slot, kind } => {
                let VmVal::Arr(h) = locals[local_base + slot as usize] else {
                    state.report_runtime_error("bytecode VM: array handle missing");
                    return None;
                };
                let a = &state.vm_arrs[h as usize];
                let n = a.data.len() as i64;
                stack.push(VmVal::Int(match kind {
                    0 | 2 => a.left,
                    1 | 3 => a.left + n - 1,
                    _ => n,
                }));
            }
            Instr::ArrNew(slot) => {
                let right = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                let left = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                let n = (right - left + 1).max(0) as usize;
                let h = state.vm_arrs.len() as u32;
                state.vm_arrs.push(crate::state::VmArr {
                    left,
                    // Same element default as the interpreter's array materialisation (0).
                    data: vec![0; n],
                });
                locals[local_base + slot as usize] = VmVal::Arr(h);
            }
            Instr::ArrFill(slot) => {
                let v = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                if let VmVal::Arr(h) = locals[local_base + slot as usize] {
                    state.vm_arrs[h as usize].data.fill(v);
                }
            }
            Instr::ArrFromStack(n) => {
                let n = n as usize;
                let start = stack.len().saturating_sub(n);
                let data: Vec<i64> = stack[start..].iter().map(|v| v.to_int().unwrap_or(0)).collect();
                stack.truncate(start);
                let h = state.vm_arrs.len() as u32;
                state.vm_arrs.push(crate::state::VmArr { left: 0, data });
                stack.push(VmVal::Arr(h));
            }
            Instr::ArrFromProcLocal(idx) => {
                let sym = prog.arr_syms[idx as usize];
                let arr = match state.procs[pid.0 as usize].locals.get(&sym) {
                    Some(crate::value::SimVal::Array {
                        elems,
                        left,
                        dir: Dir::To,
                        ..
                    }) => {
                        let mut data = Vec::with_capacity(elems.len());
                        for e in elems {
                            match e {
                                crate::value::SimVal::Int(n) => data.push(*n),
                                _ => {
                                    data.clear();
                                    break;
                                }
                            }
                        }
                        (data.len() == elems.len()).then_some(crate::state::VmArr { left: *left, data })
                    }
                    _ => None,
                };
                let Some(arr) = arr else {
                    state.report_runtime_error("bytecode VM: integer array actual unavailable");
                    return None;
                };
                let h = state.vm_arrs.len() as u32;
                state.vm_arrs.push(arr);
                stack.push(VmVal::Arr(h));
            }
            Instr::ArrMark => {
                let m = state.vm_arrs.len() as u32;
                state.vm_arr_marks.push(m);
            }
            Instr::ArrRelease => {
                if let Some(m) = state.vm_arr_marks.pop() {
                    state.vm_arrs.truncate(m as usize);
                }
            }
            Instr::ToReal => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                let r = match v {
                    VmVal::Real(b) => f64::from_bits(b),
                    VmVal::Int(n) => n as f64,
                    _ => 0.0,
                };
                stack.push(VmVal::Real(r.to_bits()));
            }
            Instr::RealToInt => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                stack.push(match v {
                    VmVal::Real(b) => VmVal::Int(f64::from_bits(b).round() as i64),
                    other => other,
                });
            }
            Instr::RealFn(k) => {
                let x = match stack.pop().unwrap_or(VmVal::Null) {
                    VmVal::Real(b) => f64::from_bits(b),
                    VmVal::Int(n) => n as f64,
                    _ => 0.0,
                };
                stack.push(VmVal::Real(real_fn_apply(k, x).to_bits()));
            }
            Instr::InsertSliceConst { left, dir_to, right } => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                let base = stack.pop().unwrap_or(VmVal::Null);
                let Some(nv) = vm_insert_slice(base, v, left, dir_to, right) else {
                    state.report_runtime_error(
                        "bytecode VM: slice assignment length or bounds mismatch",
                    );
                    return None;
                };
                stack.push(nv);
            }
            Instr::IndexDyn => {
                let idx = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                let pv = stack.pop().unwrap_or(VmVal::Null);
                let r = if state.l9_live {
                    l9_index_maybe(state, pv, idx)
                } else {
                    vm_index(pv, idx)
                };
                stack.push(r);
            }
            Instr::CastSigned(signed) => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                stack.push(match v {
                    VmVal::Vec64 {
                        val,
                        xmask,
                        len,
                        left,
                        dir_to,
                        w9,
                        ..
                    } => VmVal::Vec64 { w9,
                        val,
                        xmask,
                        len,
                        left,
                        dir_to,
                        signed,
                    },
                    other => other,
                });
            }
            Instr::ToX01 => {
                match stack.pop() {
                    Some(VmVal::Logic(l)) => stack.push(VmVal::Logic(l.to_x01())),
                    other => {
                        state.report_runtime_error(format!(
                            "bytecode VM: to_x01 on unsupported operand {other:?}"
                        ));
                        return None;
                    }
                }
            }
            Instr::ToInt => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                stack.push(VmVal::Int(v.to_int().unwrap_or(0)));
            }
            Instr::ToUnsigned => {
                let w = stack.pop().and_then(|v| v.to_int()).unwrap_or(0).clamp(0, 64) as u8;
                let n = stack.pop().and_then(|v| v.to_int()).unwrap_or(0) as u64;
                stack.push(VmVal::vec_from_u64(n, w, false));
            }
            Instr::ToSigned => {
                let w = stack.pop().and_then(|v| v.to_int()).unwrap_or(0).clamp(0, 64) as u8;
                let n = stack.pop().and_then(|v| v.to_int()).unwrap_or(0) as u64;
                stack.push(VmVal::vec_from_u64(n, w, true));
            }
            Instr::ShiftRight => {
                let n = stack.pop().and_then(|v| v.to_int()).unwrap_or(0).max(0) as u32;
                let v = stack.pop().unwrap_or(VmVal::Null);
                if state.l9_live && vec_w9(&v) != 0 {
                    let r = l9_shift(state, v, n, 0);
                    stack.push(r);
                    pc += 1;
                    continue;
                }
                if let VmVal::Vec64 { w9: _,
                    val,
                    xmask,
                    len,
                    left,
                    dir_to,
                    signed,
                } = v
                {
                    let m = mask_bits(len);
                    let (nv, nx) = if n >= len as u32 {
                        let fv = if signed && len > 0 && ((val >> (len - 1)) & 1) != 0 {
                            m
                        } else {
                            0
                        };
                        let fx = if signed && len > 0 && ((xmask >> (len - 1)) & 1) != 0 {
                            m
                        } else {
                            0
                        };
                        (fv, fx)
                    } else {
                        let shifted_v = val >> n;
                        let shifted_x = xmask >> n;
                        let fill_m = m & !mask_bits(len - n as u8);
                        let sign_v = if signed && len > 0 && ((val >> (len - 1)) & 1) != 0 {
                            fill_m
                        } else {
                            0
                        };
                        let sign_x = if signed && len > 0 && ((xmask >> (len - 1)) & 1) != 0 {
                            fill_m
                        } else {
                            0
                        };
                        ((shifted_v | sign_v) & m, (shifted_x | sign_x) & m)
                    };
                    stack.push(VmVal::Vec64 { w9: 0,
                        val: nv,
                        xmask: nx,
                        len,
                        left,
                        dir_to,
                        signed,
                    });
                } else {
                    stack.push(v);
                }
            }
            Instr::ShiftLeft => {
                let n = stack.pop().and_then(|v| v.to_int()).unwrap_or(0).max(0) as u32;
                let v = stack.pop().unwrap_or(VmVal::Null);
                if state.l9_live && vec_w9(&v) != 0 {
                    let r = l9_shift(state, v, n, 1);
                    stack.push(r);
                    pc += 1;
                    continue;
                }
                if let VmVal::Vec64 { w9: _,
                    val,
                    xmask,
                    len,
                    left,
                    dir_to,
                    signed,
                } = v
                {
                    let m = mask_bits(len);
                    let (nv, nx) = if n >= 64 {
                        (0, 0)
                    } else {
                        ((val << n) & m, (xmask << n) & m)
                    };
                    stack.push(VmVal::Vec64 { w9: 0,
                        val: nv,
                        xmask: nx,
                        len,
                        left,
                        dir_to,
                        signed,
                    });
                } else {
                    stack.push(v);
                }
            }
            Instr::RotateLeft => {
                let n = stack.pop().and_then(|v| v.to_int()).unwrap_or(0).max(0) as u32;
                let v = stack.pop().unwrap_or(VmVal::Null);
                if state.l9_live && vec_w9(&v) != 0 {
                    let r = l9_shift(state, v, n, 2);
                    stack.push(r);
                    pc += 1;
                    continue;
                }
                if let VmVal::Vec64 { w9: _,
                    val,
                    xmask,
                    len,
                    left,
                    dir_to,
                    signed,
                } = v
                {
                    let (nv, nx) = if len == 0 {
                        (0, 0)
                    } else {
                        let m = mask_bits(len);
                        let r = n % (len as u32);
                        if r == 0 {
                            (val & m, xmask & m)
                        } else {
                            let inv = (len as u32) - r;
                            (((val << r) | (val >> inv)) & m, ((xmask << r) | (xmask >> inv)) & m)
                        }
                    };
                    stack.push(VmVal::Vec64 { w9: 0,
                        val: nv,
                        xmask: nx,
                        len,
                        left,
                        dir_to,
                        signed,
                    });
                } else {
                    stack.push(v);
                }
            }
            Instr::RotateRight => {
                let n = stack.pop().and_then(|v| v.to_int()).unwrap_or(0).max(0) as u32;
                let v = stack.pop().unwrap_or(VmVal::Null);
                if state.l9_live && vec_w9(&v) != 0 {
                    let r = l9_shift(state, v, n, 3);
                    stack.push(r);
                    pc += 1;
                    continue;
                }
                if let VmVal::Vec64 { w9: _,
                    val,
                    xmask,
                    len,
                    left,
                    dir_to,
                    signed,
                } = v
                {
                    let (nv, nx) = if len == 0 {
                        (0, 0)
                    } else {
                        let m = mask_bits(len);
                        let r = n % (len as u32);
                        if r == 0 {
                            (val & m, xmask & m)
                        } else {
                            let inv = (len as u32) - r;
                            (((val >> r) | (val << inv)) & m, ((xmask >> r) | (xmask << inv)) & m)
                        }
                    };
                    stack.push(VmVal::Vec64 { w9: 0,
                        val: nv,
                        xmask: nx,
                        len,
                        left,
                        dir_to,
                        signed,
                    });
                } else {
                    stack.push(v);
                }
            }
            Instr::Resize => {
                let wv = stack.pop().unwrap_or(VmVal::Int(0));
                let w = match wv {
                    VmVal::Vec64 { len, .. } => len,
                    other => other.to_int().unwrap_or(0).clamp(0, 64) as u8,
                };
                let v = stack.pop().unwrap_or(VmVal::Null);
                match v {
                    VmVal::Vec64 {
                        val,
                        xmask,
                        len,
                        signed,
                        ..
                    } => {
                        let m = mask_bits(w);
                        let (nv, nx) = if signed && w > 0 && len > 0 && w < len {
                            // IEEE 1076 numeric_std.resize(SIGNED, NEW_SIZE): preserve sign bit at MSB.
                            let sb = (val >> (len - 1)) & 1;
                            let sx = (xmask >> (len - 1)) & 1;
                            let low_m = mask_bits(w - 1);
                            ((sb << (w - 1)) | (val & low_m), (sx << (w - 1)) | (xmask & low_m))
                        } else if signed && w > len && len > 0 {
                            let ext_m = m & !mask_bits(len);
                            let ev = if ((val >> (len - 1)) & 1) != 0 { ext_m } else { 0 };
                            let ex = if ((xmask >> (len - 1)) & 1) != 0 { ext_m } else { 0 };
                            ((val | ev) & m, (xmask | ex) & m)
                        } else {
                            (val & m, xmask & m)
                        };
                        stack.push(VmVal::Vec64 { w9: 0,
                            val: nv,
                            xmask: nx,
                            len: w,
                            left: (w as i16 - 1).max(0),
                            dir_to: false,
                            signed,
                        });
                    }
                    VmVal::Int(n) => stack.push(VmVal::vec_from_u64(n as u64, w, false)),
                    other => stack.push(other),
                }
            }
            Instr::AttrHigh => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                let h = match v {
                    VmVal::Vec64 {
                        len, left, dir_to, ..
                    } => {
                        let right = if dir_to {
                            left as i64 + len as i64 - 1
                        } else {
                            left as i64 - len as i64 + 1
                        };
                        (left as i64).max(right)
                    }
                    _ => 0,
                };
                stack.push(VmVal::Int(h));
            }
            Instr::AttrLow => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                let l = match v {
                    VmVal::Vec64 {
                        len, left, dir_to, ..
                    } => {
                        let right = if dir_to {
                            left as i64 + len as i64 - 1
                        } else {
                            left as i64 - len as i64 + 1
                        };
                        (left as i64).min(right)
                    }
                    _ => 0,
                };
                stack.push(VmVal::Int(l));
            }
            Instr::AttrLength => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                let l = match v {
                    VmVal::Vec64 { len, .. } => len as i64,
                    _ => 0,
                };
                stack.push(VmVal::Int(l));
            }
            Instr::InitVecFromRange {
                slot,
                ref_slot,
                signed,
            } => {
                if let VmVal::Vec64 {
                    len, left, dir_to, ..
                } = locals[local_base + ref_slot as usize]
                {
                    locals[local_base + slot as usize] = VmVal::Vec64 { w9: 0,
                        val: 0,
                        xmask: mask_bits(len),
                        len,
                        left,
                        dir_to,
                        signed,
                    };
                }
            }
            Instr::CaseEqConst(cidx) => {
                let c = prog.consts[cidx as usize];
                let eq = stack.last().is_some_and(|&top| {
                    // A 9-state lane (U/Z/W/L/H/-) never equals a constant's 0/1/X lane.
                    !(state.l9_live && vec_w9(&top) != 0) && vm_values_equal(top, c)
                });
                stack.push(VmVal::Bool(eq));
            }
            Instr::Pop => {
                stack.pop();
            }
            Instr::Jump(target) => {
                let t = target as usize;
                if t <= pc {
                    vm_steps += 1;
                    if vm_steps & 255 == 0 && state.l9_live {
                        l9_gc_point(state, stack, locals);
                    }
                    if vm_steps > max_vm_steps {
                        state.report_runtime_error(format!(
                            "bytecode VM step limit ({max_vm_steps}) exceeded in `{}`",
                            design.process(pid).name
                        ));
                        state.stopped = true;
                        state.exit_code = 1;
                        return None;
                    }
                }
                pc = t;
                continue;
            }
            Instr::JumpIfFalse(target) => {
                if !stack.pop().is_some_and(VmVal::to_bool) {
                    let t = target as usize;
                    if t <= pc {
                        vm_steps += 1;
                        if vm_steps > max_vm_steps {
                            state.report_runtime_error(format!(
                                "bytecode VM step limit ({max_vm_steps}) exceeded in `{}`",
                                design.process(pid).name
                            ));
                            state.stopped = true;
                            state.exit_code = 1;
                            return None;
                        }
                    }
                    pc = t;
                    continue;
                }
            }
            Instr::JumpIfTrue(target) => {
                if stack.pop().is_some_and(VmVal::to_bool) {
                    let t = target as usize;
                    if t <= pc {
                        vm_steps += 1;
                        if vm_steps > max_vm_steps {
                            state.report_runtime_error(format!(
                                "bytecode VM step limit ({max_vm_steps}) exceeded in `{}`",
                                design.process(pid).name
                            ));
                            state.stopped = true;
                            state.exit_code = 1;
                            return None;
                        }
                    }
                    pc = t;
                    continue;
                }
            }
            Instr::ShortCircuit { op, target } => {
                if let Some(VmVal::Bool(b)) = stack.last().copied() {
                    let sc = match (op, b) {
                        (BinaryOp::And, false) => Some(false),
                        (BinaryOp::Or, true) => Some(true),
                        (BinaryOp::Nand, false) => Some(true),
                        (BinaryOp::Nor, true) => Some(false),
                        _ => None,
                    };
                    if let Some(res) = sc {
                        *stack.last_mut().unwrap() = VmVal::Bool(res);
                        pc = target as usize;
                        continue;
                    }
                }
            }
            Instr::StoreSig(desc_idx) => {
                let val = stack.pop().unwrap_or(VmVal::Null);
                let desc = prog.sig_stores[desc_idx as usize];
                let sig = desc.sig;
                if state.strict_runtime {
                    if let (Some((lo, hi)), VmVal::Int(n)) = (desc.scalar_range, val)
                        && (n < lo || n > hi)
                    {
                        let siginfo = design.signal(sig);
                        let ty = siginfo.type_name.as_deref().unwrap_or("integer");
                        let name = if siginfo.display_name.is_empty() {
                            crate::state::path_leaf(&siginfo.path)
                        } else {
                            siginfo.display_name.as_str()
                        };
                        state.report_runtime_error_at(
                            crate::state::fmt_range_violation(
                                &n.to_string(),
                                ty,
                                &lo.to_string(),
                                &hi.to_string(),
                                "signal",
                                name,
                            ),
                            desc.span,
                        );
                        return None;
                    }
                    if desc.expected_vec_len != 0
                        && let VmVal::Vec64 { len, .. } = val
                        && len != desc.expected_vec_len
                    {
                        state.report_runtime_error(crate::state::fmt_length_mismatch(
                            "signal",
                            Some(crate::state::path_leaf(&design.signal(sig).path)),
                            len as usize,
                            desc.expected_vec_len as usize,
                        ));
                        return None;
                    }
                }
                if desc.delay_fs > 0 || state.has_waveform[sig.0 as usize] {
                    *bail_state = 1;
                }
                let val_w9 = if state.l9_live { vec_w9(&val) } else { 0 };
                if desc.delay_fs == 0
                    && !desc.is_multi_driver
                    && desc.kind != PackedKind::None
                    && val_w9 == 0
                    && let Some((pv, px)) = vmval_to_packed(desc.kind, desc.expected_vec_len, val)
                {
                    state.cancel_driver_waveform(sig, pid.0);
                    state.push_packed_delta(sig, pv, px, desc.assign);
                } else {
                    let info = design.signal(sig);
                    let bytes = if val_w9 != 0 {
                        l9_encode_sig(state, info, val)
                    } else {
                        encode_vm_sig(info, val)
                    };
                    if desc.delay_fs > 0 {
                        let at = state.now_fs.saturating_add(desc.delay_fs);
                        state.schedule_waveform(
                            sig,
                            pid.0,
                            &[(at, bytes, desc.assign)],
                            Some(desc.delay_fs),
                            false,
                        );
                    } else {
                        state.cancel_driver_waveform(sig, pid.0);
                        state.push_delta_drv(
                            sig,
                            bytes,
                            false,
                            desc.assign,
                            crate::provenance::WriteKind::Normal,
                            pid.0,
                        );
                    }
                }
            }
            Instr::StoreRamElem(desc_idx) => {
                let RamStoreDesc {
                    sig,
                    left,
                    dir_to,
                    elem_bytes,
                    elem_is_logic9,
                    assign,
                    ..
                } = prog.ram_stores[desc_idx as usize];
                let val = stack.pop().unwrap_or(VmVal::Null);
                let idx = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                let pos = if dir_to { idx - left } else { left - idx };
                let eb = elem_bytes as usize;
                let info = design.signal(sig);
                let sub_offset_opt = if pos >= 0 {
                    (pos as usize)
                        .checked_mul(eb)
                        .filter(|&off| off.saturating_add(eb) <= info.state_bytes)
                } else {
                    None
                };
                if let Some(sub_offset) = sub_offset_opt {
                    let mut bytes = SmallBytes::zeroed(eb);
                    if elem_is_logic9 {
                        if let VmVal::Logic(l) | VmVal::OthersLogic(l) = val {
                            bytes[0] = l as u8;
                        }
                    } else if let VmVal::Vec64 { val, xmask, .. } = val {
                        encode_logic9_bytes(&mut bytes[..eb], val, xmask);
                    } else if let VmVal::OthersLogic(l) = val {
                        bytes.fill(l as u8);
                    }
                    state.push_delta_at_drv(
                        sig,
                        sub_offset,
                        bytes,
                        false,
                        assign,
                        crate::provenance::WriteKind::Normal,
                        pid.0,
                    );
                    // Read-before-write RDW collision at same timestamp: corrupt the colliding read's output update.
                    if state.rdw_chaos.is_some() {
                        let now_fs = state.now_fs;
                        let mut hit_info: Option<(usize, u8)> = None;
                        if let Some(ref mut rdw) = state.rdw_chaos
                            && rdw.last_fs == now_fs
                                && let Some(&(_, _, upd_idx)) = rdw
                                    .reads_this_ts
                                    .iter()
                                    .find(|&&(rs, ro, _)| rs == sig && ro == sub_offset)
                                {
                                    rdw.collisions += 1;
                                    hit_info = Some((upd_idx, rdw.corrupt_seed));
                                }
                        if let Some((upd_idx, seed)) = hit_info
                            && let Some(upd) = state.delta_updates.get_mut(upd_idx)
                                && upd.sig != sig {
                                    let n = upd.bytes.len();
                                    for i in 0..n {
                                        let bit_pos = (n - 1 - i) & 7;
                                        upd.bytes[i] = if ((seed >> bit_pos) & 1) != 0 {
                                            Logic9::One as u8
                                        } else {
                                            Logic9::Zero as u8
                                        };
                                    }
                                }
                    }
                } else if state.strict_runtime
                    && vm_ram_oob_cold(state, design, prog, pid, desc_idx, true, info.state_bytes > 0, idx)
                {
                    return None;
                }
            }
            Instr::CallFn { fn_idx, n_args } => {
                let cf = &prog.funcs[fn_idx as usize];
                let new_base = locals.len();
                locals.resize(new_base + cf.n_locals, VmVal::Null);
                let n = n_args as usize;
                let arg_start = stack.len().saturating_sub(n);
                for i in 0..n {
                    let mut v = stack[arg_start + i];
                    if let Some(Some((l, d_to, r))) = cf.param_ranges.get(i) {
                        match v {
                            VmVal::Vec64 {
                                val,
                                xmask,
                                len,
                                signed,
                                ..
                            } => {
                                v = VmVal::Vec64 { w9: 0,
                                    val,
                                    xmask,
                                    len,
                                    left: *l,
                                    dir_to: *d_to,
                                    signed,
                                };
                            }
                            VmVal::OthersLogic(bit) => {
                                let w = if *d_to {
                                    (*r as i32 - *l as i32 + 1).max(0) as usize
                                } else {
                                    (*l as i32 - *r as i32 + 1).max(0) as usize
                                };
                                if w > 0 && w <= 64 {
                                    let len = w as u8;
                                    let (val, xmask) = vm_fill_logic_bits(bit, len);
                                    v = VmVal::Vec64 { w9: 0,
                                        val,
                                        xmask,
                                        len,
                                        left: *l,
                                        dir_to: *d_to,
                                        signed: false,
                                    };
                                }
                            }
                            _ => {}
                        }
                    }
                    locals[new_base + i] = v;
                }
                stack.truncate(arg_start);
                let ret = exec_code(
                    prog, compiled, &cf.code, pid, design, state, stack, locals, new_base, 0, None,
                    bail_state, quiet,
                )
                    .unwrap_or(VmVal::Null);
                locals.truncate(new_base);
                if state.stopped || *bail_state == 2 {
                    if state.stopped && *bail_state != 2 {
                        state.push_trace_frame(&cf.label);
                    }
                    return None;
                }
                stack.push(ret);
            }
            Instr::CallProc(desc_idx) => {
                let fn_idx = prog.proc_calls[desc_idx as usize].fn_idx;
                let n = prog.proc_calls[desc_idx as usize].n_args as usize;
                let cf = &prog.funcs[fn_idx as usize];
                let new_base = locals.len();
                locals.resize(new_base + cf.n_locals, VmVal::Null);
                let arg_start = stack.len().saturating_sub(n);
                for i in 0..n {
                    let v = stack.get(arg_start + i).copied().unwrap_or(VmVal::Null);
                    locals[new_base + i] = v;
                }
                stack.truncate(arg_start);
                let _ret = exec_code(
                    prog, compiled, &cf.code, pid, design, state, stack, locals, new_base, 0, None,
                    bail_state, quiet,
                );
                for &(pi, slot) in &prog.proc_calls[desc_idx as usize].writeback {
                    locals[local_base + slot as usize] = locals[new_base + pi as usize];
                }
                locals.truncate(new_base);
                if state.stopped || *bail_state == 2 {
                    if state.stopped && *bail_state != 2 {
                        state.push_trace_frame(&prog.funcs[fn_idx as usize].label);
                    }
                    return None;
                }
            }
            Instr::LoadField(idx) => {
                let v = vm_load_field(prog, state, idx)?;
                stack.push(v);
            }
            Instr::BinFC { field, cidx, op } => {
                let lv = vm_load_field(prog, state, field)?;
                let rv = prog.consts[cidx as usize];
                let Some(r) = exec_binary(state, op, lv, rv) else {
                    vm_binary_fail_cold(state, prog, compiled, code, pc);
                    return None;
                };
                stack.push(r);
                pc += 2;
            }
            Instr::BinLCS { slot, dst, cidx, op } => {
                let lv = locals[local_base + slot as usize];
                let rv = prog.consts[cidx as usize];
                let Some(r) = exec_binary(state, op, lv, rv) else {
                    vm_binary_fail_cold(state, prog, compiled, code, pc);
                    return None;
                };
                let checked = state.strict_runtime
                    && local_base == 0
                    && matches!(compiled.local_ranges.get(dst as usize), Some(Some(_)));
                let d = &mut locals[local_base + dst as usize];
                if !checked && matches!((r, *d), (VmVal::Int(_), VmVal::Int(_))) {
                    *d = r;
                    pc += 3;
                } else {
                    // Let the original `StoreLocal` at pc+3 do the checked store.
                    stack.push(r);
                    pc += 2;
                }
            }
            Instr::StoreField(idx) => {
                let v = stack.pop().unwrap_or(VmVal::Null);
                let Some(&oid) = state.vm_obj_stack.last() else {
                    state.report_runtime_error("bytecode VM: protected object not found");
                    return None;
                };
                let sym = prog.prot_fields[idx as usize];
                let Some(obj) = state.protected.get_mut(oid) else {
                    state.report_runtime_error("bytecode VM: protected object not found");
                    return None;
                };
                if v == VmVal::Null {
                    obj.fields.insert(sym, crate::value::SimVal::Null);
                    if let Some(e) = obj.vm_fields.get_mut(idx as usize) {
                        e.0 = VmVal::Null;
                    }
                } else {
                    let i = idx as usize;
                    if obj.vm_fields.len() <= i {
                        obj.vm_fields.resize(i + 1, (VmVal::Null, sym, false));
                    }
                    obj.vm_fields[i] = (v, sym, true);
                }
            }
            Instr::CallMethod(desc_idx) => {
                let fn_idx = prog.method_calls[desc_idx as usize].fn_idx;
                let n = prog.method_calls[desc_idx as usize].n_args as usize;
                let is_func = prog.method_calls[desc_idx as usize].is_func;
                let obj = prog.method_calls[desc_idx as usize].obj;
                let oid = match obj {
                    MethodObj::ProcLocal(sym) => {
                        match state.procs[pid.0 as usize].locals.get(&sym) {
                            Some(crate::value::SimVal::Protected(o)) => *o,
                            _ => {
                                state.report_runtime_error(
                                    "bytecode VM: protected object not found",
                                );
                                return None;
                            }
                        }
                    }
                    MethodObj::Shared(sym) => match state.protected.shared_vars.get(&sym) {
                        Some(&o) => o,
                        None => {
                            state.report_runtime_error("bytecode VM: protected object not found");
                            return None;
                        }
                    },
                    MethodObj::Current => match state.vm_obj_stack.last() {
                        Some(&o) => o,
                        None => {
                            state.report_runtime_error("bytecode VM: protected object not found");
                            return None;
                        }
                    },
                };
                state.vm_obj_stack.push(oid);
                let cf = &prog.funcs[fn_idx as usize];
                let new_base = locals.len();
                locals.resize(new_base + cf.n_locals, VmVal::Null);
                let arg_start = stack.len().saturating_sub(n);
                for i in 0..n {
                    let v = stack.get(arg_start + i).copied().unwrap_or(VmVal::Null);
                    locals[new_base + i] = v;
                }
                stack.truncate(arg_start);
                let ret = exec_code(
                    prog, compiled, &cf.code, pid, design, state, stack, locals, new_base, 0, None,
                    bail_state, quiet,
                );
                for &(pi, slot) in &prog.method_calls[desc_idx as usize].writeback {
                    locals[local_base + slot as usize] = locals[new_base + pi as usize];
                }
                locals.truncate(new_base);
                state.vm_obj_stack.pop();
                if state.stopped || *bail_state == 2 {
                    return None;
                }
                if is_func {
                    stack.push(ret.unwrap_or(VmVal::Null));
                }
            }
            Instr::CovStmt(id) => {
                if let Some(cov) = state.coverage.as_deref_mut() {
                    cov.hit_stmt(id);
                }
            }
            Instr::CovBranch(id) => {
                if let Some(cov) = state.coverage.as_deref_mut() {
                    cov.hit_branch(id);
                }
            }
            Instr::ReturnVal => {
                return stack.pop();
            }
            Instr::ReturnVoid => {
                return None;
            }
            Instr::ForInitCheck {
                slot,
                end_slot,
                step_up,
                exit_pc,
            } => {
                let cur = locals[local_base + slot as usize].to_int().unwrap_or(0);
                let end = locals[local_base + end_slot as usize].to_int().unwrap_or(0);
                if (step_up && cur > end) || (!step_up && cur < end) {
                    pc = exit_pc as usize;
                    continue;
                }
            }
            Instr::ForStepOrJump {
                slot,
                end_slot,
                step_up,
                exit_pc,
            } => {
                let step = if step_up { 1 } else { -1 };
                let cur = locals[local_base + slot as usize]
                    .to_int()
                    .unwrap_or(0)
                    .wrapping_add(step);
                locals[local_base + slot as usize] = VmVal::Int(cur);
                let end = locals[local_base + end_slot as usize].to_int().unwrap_or(0);
                if (step_up && cur > end) || (!step_up && cur < end) {
                    pc = exit_pc as usize;
                    continue;
                }
            }
            Instr::RisingEdgeJumpIfFalse { sig, target } => {
                let is_edge = state.has_event(sig) && state.is_edge(sig, true);
                if !is_edge {
                    pc = target as usize;
                    continue;
                }
            }
            Instr::FallingEdgeJumpIfFalse { sig, target } => {
                let is_edge = state.has_event(sig) && state.is_edge(sig, false);
                if !is_edge {
                    pc = target as usize;
                    continue;
                }
            }
            Instr::JumpTable(idx) => {
                let jt = &prog.jump_tables[idx as usize];
                // A 9-state lane never matches an integer-coded choice: take `others`.
                let v = stack
                    .pop()
                    .and_then(|v| if state.l9_live && vec_w9(&v) != 0 { None } else { v.to_int() });
                let dest = match v {
                    Some(n) => {
                        let off = n.wrapping_sub(jt.min_val);
                        if off >= 0 && (off as usize) < jt.targets.len() {
                            jt.targets[off as usize]
                        } else {
                            jt.default_pc
                        }
                    }
                    None => jt.default_pc,
                } as usize;
                if dest <= pc {
                    vm_steps += 1;
                    if vm_steps > max_vm_steps {
                        state.report_runtime_error(format!(
                            "bytecode VM step limit ({max_vm_steps}) exceeded in `{}`",
                            design.process(pid).name
                        ));
                        state.stopped = true;
                        state.exit_code = 1;
                        return None;
                    }
                }
                pc = dest;
                continue;
            }
            Instr::WaitForever => {
                state.procs[pid.0 as usize].wait = WaitCond::Forever;
                if let Some((npc, body_start)) = wait_ctrl.as_mut() {
                    **npc = if pc + 1 >= code.len() {
                        *body_start
                    } else {
                        pc + 1
                    };
                }
                return None;
            }
            Instr::WaitFor(dur_idx) => {
                let dur_fs = prog.wait_durs[dur_idx as usize];
                if dur_fs == 0 {
                    state.procs[pid.0 as usize].wait = WaitCond::UntilTime(state.now_fs);
                    state.next_delta_procs.push(pid);
                } else {
                    let wake = state.now_fs.saturating_add(dur_fs);
                    state.procs[pid.0 as usize].wait = WaitCond::UntilTime(wake);
                    state.schedule_event(wake, EventKind::ProcWake { proc: pid });
                }
                if let Some((npc, body_start)) = wait_ctrl.as_mut() {
                    **npc = if pc + 1 >= code.len() {
                        *body_start
                    } else {
                        pc + 1
                    };
                }
                return None;
            }
            Instr::WaitForDyn => {
                let dur = match stack.pop() {
                    Some(VmVal::Int(d)) if d >= 0 => d as u64,
                    other => {
                        state.report_runtime_error(format!(
                            "bytecode VM: wait for: invalid duration {other:?}"
                        ));
                        return None;
                    }
                };
                if dur == 0 {
                    state.procs[pid.0 as usize].wait = WaitCond::UntilTime(state.now_fs);
                    state.next_delta_procs.push(pid);
                } else {
                    let wake = state.now_fs.saturating_add(dur);
                    state.procs[pid.0 as usize].wait = WaitCond::UntilTime(wake);
                    state.schedule_event(wake, EventKind::ProcWake { proc: pid });
                }
                if let Some((npc, body_start)) = wait_ctrl.as_mut() {
                    **npc = if pc + 1 >= code.len() {
                        *body_start
                    } else {
                        pc + 1
                    };
                }
                return None;
            }
            Instr::WaitOnEdge { sig, rising } => {
                state.procs[pid.0 as usize].wait = WaitCond::OnEdge {
                    sig,
                    rising,
                    timeout_fs: None,
                };
                if let Some((npc, body_start)) = wait_ctrl.as_mut() {
                    **npc = if pc + 1 >= code.len() {
                        *body_start
                    } else {
                        pc + 1
                    };
                }
                return None;
            }
            Instr::WaitOnSigs(set_idx) => {
                let file_idx = design.process(pid).file_idx;
                let sigs = prog.wait_sets[set_idx as usize]
                    .iter()
                    .map(|&sig| WaitSense { sig, slice: None })
                    .collect();
                state.procs[pid.0 as usize].wait = WaitCond::OnSignals {
                    file_idx,
                    sigs,
                    until_expr: None,
                    timeout_fs: None,
                };
                if let Some((npc, body_start)) = wait_ctrl.as_mut() {
                    **npc = if pc + 1 >= code.len() {
                        *body_start
                    } else {
                        pc + 1
                    };
                }
                return None;
            }
            Instr::AssertMsg { msg_idx, sev } => {
                if !stack.pop().is_some_and(VmVal::to_bool) {
                    let msg = &prog.strings[msg_idx as usize];
                    let label = match sev {
                        0 => "Note",
                        1 => "Warning",
                        2 => "Error",
                        _ => "Failure",
                    };
                    if sev >= 2 {
                        state.errors += 1;
                    }
                    let init = if state.in_init { "(init): " } else { "" };
                    state
                        .output_lines
                        .push(format!("** {label}: {init}{msg} (@ {} ns)", state.now_fs / 1_000_000));
                    if sev >= 3 {
                        state.stopped = true;
                        state.exit_code = 1;
                        return None;
                    }
                }
            }
            Instr::ReportEval(rep_idx) => {
                *bail_state = 1;
                let (msg, sev) = prog.reports[rep_idx as usize];
                exec_report_eval(compiled, pid, design, state, locals, local_base, msg, sev, quiet);
                if state.stopped {
                    return None;
                }
            }
            Instr::CallInterpProc(call_expr) => {
                *bail_state = 1;
                if !exec_interp_proc_call(
                    compiled, pid, design, state, locals, local_base, call_expr, quiet,
                ) {
                    return None;
                }
            }
            Instr::InterpCallWait(idx) => {
                *bail_state = 1;
                match exec_interp_call_wait(
                    pid,
                    design,
                    state,
                    locals,
                    local_base,
                    &prog.interp_stmts[idx as usize],
                    quiet,
                ) {
                    0 => {}
                    1 => {
                        if let Some((npc, _)) = wait_ctrl.as_mut() {
                            **npc = pc;
                        }
                        return None;
                    }
                    _ => return None,
                }
            }
            Instr::StoreSigField(idx) => {
                let d = prog.sig_fields[idx as usize];
                let v = stack.pop().unwrap_or(VmVal::Null);
                if !exec_store_sig_field(pid, design, state, d, v) {
                    return None;
                }
            }
            Instr::LoadSigField(idx) => {
                let d = prog.sig_fields[idx as usize];
                let bytes = state.sig_bytes(design, d.sig);
                let (o, n) = (d.off as usize, d.len as usize);
                let Some(b) = bytes.get(o..o + n) else {
                    state.report_runtime_error("bytecode VM: record field out of range");
                    return None;
                };
                let v = match d.kind {
                    0 => VmVal::Logic(Logic9::from_byte(b[0])),
                    1 => VmVal::Bool(b[0] != 0),
                    2 => VmVal::Logic(if b[0] != 0 { Logic9::One } else { Logic9::Zero }),
                    3 => VmVal::Enum(b[0] as u32),
                    4 => {
                        let mut arr = [0u8; 8];
                        let k = n.min(8);
                        arr[..k].copy_from_slice(&b[..k]);
                        VmVal::Int(i64::from_le_bytes(arr))
                    }
                    _ => {
                        if b.iter().all(|&x| matches!(x, 1..=3)) {
                            let (val, xmask) = decode_logic9_bytes(b);
                            VmVal::Vec64 { w9: 0,
                                val,
                                xmask,
                                len: n as u8,
                                left: d.left,
                                dir_to: d.dir_to,
                                signed: false,
                            }
                        } else {
                            l9_sig_field_vec(state, design, d)
                        }
                    }
                };
                stack.push(v);
            }
            Instr::SubInterpStmt(idx) => {
                if !exec_sub_interp_stmt(
                    pid,
                    design,
                    state,
                    locals,
                    local_base,
                    &prog.interp_stmts[idx as usize],
                    quiet,
                ) {
                    return None;
                }
            }
            Instr::InterpExpr(idx) => {
                *bail_state = 1;
                let v = exec_interp_expr(
                    pid,
                    design,
                    state,
                    locals,
                    local_base,
                    &prog.interp_stmts[idx as usize],
                    quiet,
                )?;
                stack.push(v);
            }
            Instr::InterpStmt(idx) => {
                *bail_state = 1;
                if !exec_interp_stmt(
                    pid,
                    design,
                    state,
                    locals,
                    local_base,
                    &prog.interp_stmts[idx as usize],
                    quiet,
                ) {
                    return None;
                }
            }
            Instr::FileWriteChar(i) => {
                let v = stack.pop();
                let code = v.and_then(|v| v.to_int()).unwrap_or(0);
                let sym = prog.file_syms[i as usize];
                if state.files.files.contains_key(&sym) {
                    state.files.write_bytes(sym, &[code as u8]);
                }
            }
            Instr::FileReadChar { file, slot } => {
                if let Some(b) = state.files.read_byte(prog.file_syms[file as usize]) {
                    locals[local_base + slot as usize] = VmVal::Int(b as i64);
                }
            }
            Instr::FileEndfile(i) => {
                stack.push(VmVal::Bool(state.files.endfile(prog.file_syms[i as usize])));
            }
            Instr::CharVal => {
                let n = stack.pop().and_then(|v| v.to_int()).unwrap_or(0);
                if !(0..=255).contains(&n) && state.strict_runtime {
                    vm_char_val_error(state, compiled, code, n, pc);
                    return None;
                }
                stack.push(VmVal::Int(n.clamp(0, 255)));
            }
            Instr::StopSim(code) => {
                state.stopped = true;
                state.exit_code = code;
                state.stop_reason = if code == 0 && state.errors == 0 {
                    crate::state::StopReason::Finished
                } else {
                    crate::state::StopReason::Fatal
                };
                return None;
            }
        }
        pc += 1;
        // Wait-driven VHDL processes loop back to `body_start_pc` when falling off the end!
        if pc == code.len()
            && let Some((_, body_start)) = wait_ctrl
        {
            vm_steps += 1;
            if vm_steps > max_vm_steps {
                state.report_runtime_error(format!(
                    "bytecode VM step limit ({max_vm_steps}) exceeded in `{}`",
                    design.process(pid).name
                ));
                state.stopped = true;
                state.exit_code = 1;
                return None;
            }
            pc = body_start;
            continue;
        }
    }
    None
}

// =============================================================================
// Compiler: Elaborated HIR -> Flat Bytecode (24-byte VmVal)
// =============================================================================

struct Compiler<'a> {
    design: &'a ElaboratedDesign,
    proc: ProcId,
    inst: InstId,
    file_idx: usize,
    fn_table: &'a HashMap<(InstId, Symbol), (u16, usize)>,
    sub_table: Option<&'a SubTable>,
    assign_lookup: &'a HashMap<(ProcId, SigId, Span), u32>,
    is_multi_driver: &'a [bool],
    pools: &'a mut CompilePools,
    cov: Option<&'a crate::coverage::CoveragePlan>,
    allow_wait: bool,
    /// Package body: no instance signals or constants, only locals and enum literals.
    pkg_scope: bool,
    /// Subprogram frame: unresolved calls must not fall through to `CallInterpProc`.
    compiling_subprog: bool,
    /// Subprogram-local slots with a declared scalar range -> `range_checks` index.
    ranged_slots: HashMap<u16, u32>,
    /// `(first pc, value span)` of each compiled variable assignment.
    span_marks: Vec<(u32, Span)>,
    /// `(pc of Instr::Binary, expression span)` for overflow snippets.
    op_spans: Vec<(u32, Span)>,
    /// Static value range of a `for` loop variable slot (loop variables are constants).
    loop_var_ranges: HashMap<u16, (i64, i64)>,
    /// Latest forward jump target patched to the current end of code.
    jump_target_at: Option<usize>,
    /// Compiling an `if` branch body: a compiled package subprogram may hand an
    /// uncompilable statement there to the interpreter (`SubInterpStmt`).
    cold_ok: bool,
    /// Compiling a port-map actual (a plain copy, so vector signedness is irrelevant).
    port_ctx: bool,
    local_slots: HashMap<Symbol, u16>,
    for_var_slots: HashMap<Symbol, u16>,
    for_active: Vec<Symbol>,
    slot_family: HashMap<u16, VmFamily>,
    local_vec_widths: HashMap<u16, usize>,
    unsigned_locals: std::collections::HashSet<Symbol>,
    interp_locals: std::collections::HashSet<Symbol>,
    /// W6-6a: the next `compile_expr` call is in a context whose VHDL type is a VM
    /// scalar (condition, case selector, scalar-slot assignment) and may use `InterpExpr`.
    interp_expr_ok: bool,
    /// W6-5: the RHS of a zero-condition signal assignment; a <=64-bit vector record
    /// signal field read there only feeds `StoreSig` (signedness cannot matter).
    sig_field_vec_expr: Vec<ExprId>,
    /// Wait-driven `time` locals held natively as `Int` femtoseconds. Only
    /// static-time assignment, copy between time locals and `wait for` may touch them.
    time_slots: std::collections::HashSet<u16>,
    /// Integer-array interp locals: `(left, dir_to, right, arr_syms index)`.
    int_arrs: HashMap<Symbol, (i64, bool, i64, u16)>,
    /// Native integer arrays of a compiled subprogram: name -> slot holding `VmVal::Arr`.
    vm_arr_slots: HashMap<Symbol, u16>,
    /// Process variables whose type is a protected type (`var -> type name`).
    prot_locals: HashMap<Symbol, Symbol>,
    /// File formals of the subprogram currently being compiled.
    file_formals: HashSet<Symbol>,
    /// Current method: type name, scalar field names, opaque field names.
    prot_scope: Option<(Symbol, Vec<Symbol>, Vec<Symbol>)>,
    loop_stack: Vec<(Vec<usize>, Vec<usize>)>,
    n_locals: usize,
    code: Vec<Instr>,
}

fn collect_range_names(hir: &FileHir, range: &RangeHir, out: &mut HashSet<Symbol>) {
    match range {
        RangeHir::Bounds {
            lhs,
            dir: _,
            rhs,
            span: _,
        } => {
            collect_expr_names(hir, *lhs, out);
            collect_expr_names(hir, *rhs, out);
        }
        RangeHir::Attr { expr, span: _ } => collect_expr_names(hir, *expr, out),
        RangeHir::Unconstrained {
            type_mark: _,
            span: _,
        } => {}
    }
}

fn collect_choice_names(hir: &FileHir, choice: &Choice, out: &mut HashSet<Symbol>) {
    match choice {
        Choice::Expr(e) => collect_expr_names(hir, *e, out),
        Choice::Range(range) => collect_range_names(hir, range, out),
        Choice::Others => {}
    }
}

fn collect_waveform_names(hir: &FileHir, wave: &CondWaveform, out: &mut HashSet<Symbol>) {
    if let Some(value) = wave.value {
        collect_expr_names(hir, value, out);
    }
    if let Some(after) = wave.after {
        collect_expr_names(hir, after, out);
    }
    for (value, after) in &wave.extra_elems {
        collect_expr_names(hir, *value, out);
        if let Some(after) = after {
            collect_expr_names(hir, *after, out);
        }
    }
    match &wave.delay_mode {
        DelayMode::RejectInertial(expr) => collect_expr_names(hir, *expr, out),
        DelayMode::Inertial | DelayMode::Transport => {}
    }
    if let Some(cond) = wave.cond {
        collect_expr_names(hir, cond, out);
    }
}

fn collect_expr_names(hir: &FileHir, e: ExprId, out: &mut HashSet<Symbol>) {
    match &hir.expr(e).kind {
        Expr::Name(sym) => {
            out.insert(*sym);
        }
        Expr::Selected { prefix, field: _ } => collect_expr_names(hir, *prefix, out),
        Expr::IndexedOrCall { prefix, args } => {
            collect_expr_names(hir, *prefix, out);
            for arg in args {
                if let Some(formal) = arg.formal {
                    collect_expr_names(hir, formal, out);
                }
                if let Some(actual) = arg.actual {
                    collect_expr_names(hir, actual, out);
                }
            }
        }
        Expr::Slice { prefix, range } => {
            collect_expr_names(hir, *prefix, out);
            collect_range_names(hir, range, out);
        }
        Expr::Attr {
            prefix,
            attr: _,
            arg,
        } => {
            collect_expr_names(hir, *prefix, out);
            if let Some(arg) = arg {
                collect_expr_names(hir, *arg, out);
            }
        }
        Expr::Unary { op: _, rhs } => collect_expr_names(hir, *rhs, out),
        Expr::Binary { op: _, lhs, rhs } => {
            collect_expr_names(hir, *lhs, out);
            collect_expr_names(hir, *rhs, out);
        }
        Expr::Paren(inner) => collect_expr_names(hir, *inner, out),
        Expr::Aggregate(elems) => {
            for elem in elems {
                for choice in &elem.choices {
                    collect_choice_names(hir, choice, out);
                }
                collect_expr_names(hir, elem.value, out);
            }
        }
        Expr::Qualified {
            type_mark: _,
            expr,
        } => collect_expr_names(hir, *expr, out),
        Expr::Allocator(expr) => collect_expr_names(hir, *expr, out),
        Expr::ExternalName {
            class: _,
            path: _,
            subtype: _,
        }
        | Expr::IntLit(_)
        | Expr::RealLit(_)
        | Expr::PhysicalLit {
            int_val: _,
            real_val: _,
            is_int: _,
            unit: _,
        }
        | Expr::CharLit(_)
        | Expr::StringLit(_)
        | Expr::BitStringLit(_)
        | Expr::Null
        | Expr::Error => {}
    }
}

fn collect_stmt_names(hir: &FileHir, stmt: &SeqStmt, out: &mut HashSet<Symbol>) {
    match stmt {
        SeqStmt::SigAssign {
            target,
            waveforms,
            span: _,
        } => {
            collect_expr_names(hir, *target, out);
            for wave in waveforms {
                collect_waveform_names(hir, wave, out);
            }
        }
        SeqStmt::VarAssign {
            target,
            value,
            cond_else,
            span: _,
        } => {
            collect_expr_names(hir, *target, out);
            collect_expr_names(hir, *value, out);
            for (cond, value) in cond_else {
                collect_expr_names(hir, *cond, out);
                collect_expr_names(hir, *value, out);
            }
        }
        SeqStmt::Force {
            target,
            value,
            span: _,
        } => {
            collect_expr_names(hir, *target, out);
            collect_expr_names(hir, *value, out);
        }
        SeqStmt::Release { target, span: _ } => collect_expr_names(hir, *target, out),
        SeqStmt::If {
            cond,
            then_stmts,
            elsifs,
            else_stmts,
            span: _,
        } => {
            collect_expr_names(hir, *cond, out);
            for s in then_stmts {
                collect_stmt_names(hir, s, out);
            }
            for (cond, body) in elsifs {
                collect_expr_names(hir, *cond, out);
                for s in body {
                    collect_stmt_names(hir, s, out);
                }
            }
            for s in else_stmts {
                collect_stmt_names(hir, s, out);
            }
        }
        SeqStmt::Case {
            selector,
            alts,
            matching: _,
            span: _,
        } => {
            collect_expr_names(hir, *selector, out);
            for (choices, body) in alts {
                for choice in choices {
                    collect_choice_names(hir, choice, out);
                }
                for s in body {
                    collect_stmt_names(hir, s, out);
                }
            }
        }
        SeqStmt::Loop { kind, body, span: _, .. } => {
            match kind {
                LoopKind::Infinite => {}
                LoopKind::While(cond) => collect_expr_names(hir, *cond, out),
                LoopKind::For { var: _, range } => collect_range_names(hir, range, out),
            }
            for s in body {
                collect_stmt_names(hir, s, out);
            }
        }
        SeqStmt::Wait {
            on,
            until,
            for_expr,
            span: _,
        } => {
            for expr in on {
                collect_expr_names(hir, *expr, out);
            }
            if let Some(until) = until {
                collect_expr_names(hir, *until, out);
            }
            if let Some(for_expr) = for_expr {
                collect_expr_names(hir, *for_expr, out);
            }
        }
        SeqStmt::Assert {
            cond,
            report,
            severity,
            span: _,
        } => {
            collect_expr_names(hir, *cond, out);
            if let Some(report) = report {
                collect_expr_names(hir, *report, out);
            }
            if let Some(severity) = severity {
                collect_expr_names(hir, *severity, out);
            }
        }
        SeqStmt::Report {
            msg,
            severity,
            span: _,
        } => {
            collect_expr_names(hir, *msg, out);
            if let Some(severity) = severity {
                collect_expr_names(hir, *severity, out);
            }
        }
        SeqStmt::Call { expr, span: _ } => collect_expr_names(hir, *expr, out),
        SeqStmt::Return { expr, span: _ } => {
            if let Some(expr) = expr {
                collect_expr_names(hir, *expr, out);
            }
        }
        SeqStmt::Next {
            label: _,
            when,
            span: _,
        }
        | SeqStmt::Exit {
            label: _,
            when,
            span: _,
        } => {
            if let Some(when) = when {
                collect_expr_names(hir, *when, out);
            }
        }
        SeqStmt::Null { span: _ } => {}
    }
}

impl<'a> Compiler<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        design: &'a ElaboratedDesign,
        proc: ProcId,
        inst: InstId,
        file_idx: usize,
        fn_table: &'a HashMap<(InstId, Symbol), (u16, usize)>,
        assign_lookup: &'a HashMap<(ProcId, SigId, Span), u32>,
        is_multi_driver: &'a [bool],
        pools: &'a mut CompilePools,
    ) -> Self {
        Self {
            design,
            proc,
            inst,
            file_idx,
            fn_table,
            sub_table: None,
            assign_lookup,
            is_multi_driver,
            pools,
            cov: None,
            allow_wait: false,
            pkg_scope: false,
            compiling_subprog: false,
            ranged_slots: HashMap::default(),
            span_marks: Vec::new(),
            op_spans: Vec::new(),
            loop_var_ranges: HashMap::default(),
            jump_target_at: None,
            cold_ok: false,
            port_ctx: false,
            local_slots: HashMap::new(),
            for_var_slots: HashMap::new(),
            for_active: Vec::new(),
            slot_family: HashMap::new(),
            local_vec_widths: HashMap::new(),
            unsigned_locals: std::collections::HashSet::new(),
            interp_locals: std::collections::HashSet::new(),
            interp_expr_ok: false,
            sig_field_vec_expr: Vec::new(),
            time_slots: std::collections::HashSet::new(),
            int_arrs: HashMap::new(),
            vm_arr_slots: HashMap::new(),
            prot_locals: HashMap::new(),
            file_formals: HashSet::new(),
            prot_scope: None,
            loop_stack: Vec::new(),
            n_locals: 0,
            code: Vec::new(),
        }
    }

    fn emit_const(&mut self, v: VmVal) -> usize {
        let idx = self.pools.consts.len() as u32;
        self.pools.consts.push(v);
        self.emit(Instr::PushConst(idx))
    }

    fn emit_case_eq_const(&mut self, v: VmVal) -> usize {
        let idx = self.pools.consts.len() as u32;
        self.pools.consts.push(v);
        self.emit(Instr::CaseEqConst(idx))
    }

    fn emit_store_sig(&mut self, sig: SigId, delay_fs: u64, assign: u32, span: forkline_base::Span) -> usize {
        let info = self.design.signal(sig);
        let kind = classify_packed_kind(info);
        let expected_vec_len = match &info.layout {
            ValueLayout::Array {
                left,
                dir,
                right,
                elem,
                ..
            } if matches!(**elem, ValueLayout::Logic9) => {
                let lhs_len = match dir {
                    Dir::To => (right - left + 1).max(0) as usize,
                    Dir::Downto => (left - right + 1).max(0) as usize,
                };
                lhs_len.min(255) as u8
            }
            _ => 0,
        };
        let is_multi_driver = self
            .is_multi_driver
            .get(sig.0 as usize)
            .copied()
            .unwrap_or(false);
        let idx = self.pools.sig_stores.len() as u32;
        self.pools.sig_stores.push(StoreSigDesc {
            sig,
            delay_fs,
            assign,
            kind,
            expected_vec_len,
            is_multi_driver,
            scalar_range: info.scalar_range,
            span,
        });
        self.emit(Instr::StoreSig(idx))
    }

    fn emit_load_ram(&mut self, desc: RamLoadDesc) -> usize {
        let idx = self.pools.ram_loads.len() as u32;
        self.pools.ram_loads.push(desc);
        self.emit(Instr::LoadRamElem(idx))
    }

    fn emit_store_ram(&mut self, desc: RamStoreDesc) -> usize {
        let idx = self.pools.ram_stores.len() as u32;
        self.pools.ram_stores.push(desc);
        self.emit(Instr::StoreRamElem(idx))
    }

    fn emit_wait_for(&mut self, dur_fs: u64) -> usize {
        let idx = self.pools.wait_durs.len() as u32;
        self.pools.wait_durs.push(dur_fs);
        self.emit(Instr::WaitFor(idx))
    }

    fn emit_report_eval(&mut self, msg: ExprId, sev: Option<ExprId>) -> usize {
        let idx = self.pools.reports.len() as u32;
        self.pools.reports.push((msg, sev));
        self.emit(Instr::ReportEval(idx))
    }

    fn emit_cov_stmt(&mut self, span: Span) {
        if let Some(cov) = self.cov
            && let Some(id) = cov.lookup_stmt(self.proc, span) {
                self.emit(Instr::CovStmt(id));
            }
    }

    fn emit_cov_branch(&mut self, span: Span, kind: crate::coverage::BranchKind) {
        if let Some(cov) = self.cov
            && let Some(id) = cov.lookup_branch(self.proc, span, kind) {
                self.emit(Instr::CovBranch(id));
            }
    }

    /// Assign site for this process writing `sig` at `span`, or [`NO_ASSIGN`].
    /// W6-5b: `rec_sig.f <= e;` (zero delay, one unconditional waveform, single driver,
    /// logic/enum/boolean/vector field) as `StoreSigField`.
    fn compile_sig_field_store(
        &mut self,
        target: ExprId,
        waveforms: &[CondWaveform],
        span: Span,
    ) -> Option<()> {
        if waveforms.len() != 1 {
            return None;
        }
        let wf = &waveforms[0];
        if wf.cond.is_some()
            || wf.after.is_some()
            || !wf.extra_elems.is_empty()
            || !matches!(wf.delay_mode, DelayMode::Inertial)
        {
            return None;
        }
        let val_e = wf.value?;
        self.sig_field_vec_expr.push(target);
        let d = self.sig_field_desc(target);
        self.sig_field_vec_expr.clear();
        let mut d = d?;
        if d.kind == 4 {
            return None;
        }
        if self
            .is_multi_driver
            .get(d.sig.0 as usize)
            .copied()
            .unwrap_or(false)
        {
            return None;
        }
        d.assign = self.lookup_assign(d.sig, span);
        let ctx = self.char_ctx_of(target);
        self.compile_expr_char_ctx(val_e, ctx, true)?;
        let idx = self.pools.sig_fields.len() as u32;
        self.pools.sig_fields.push(d);
        self.emit(Instr::StoreSigField(idx));
        Some(())
    }

    fn lookup_assign(&self, sig: SigId, span: Span) -> u32 {
        self.assign_lookup
            .get(&(self.proc, sig, span))
            .copied()
            .unwrap_or(crate::provenance::NO_ASSIGN)
    }

    fn hir(&self) -> &'a FileHir {
        &self.design.hir_files[self.file_idx]
    }

    fn expr_is_numeric_unsigned(&self, expr_id: ExprId) -> bool {
        self.expr_is_numeric_unsigned_inner(expr_id, 0)
    }

    fn expr_is_numeric_unsigned_inner(&self, expr_id: ExprId, depth: usize) -> bool {
        if depth > 24 {
            return false;
        }
        match &self.hir().expr(expr_id).kind {
            Expr::Paren(inner) => self.expr_is_numeric_unsigned_inner(*inner, depth + 1),
            Expr::Qualified { type_mark, .. } => type_mark
                .last()
                .map(|&s| self.design.interner.resolve(s))
                .is_some_and(|tm| matches!(tm, "unsigned" | "u_unsigned" | "unresolved_unsigned")),
            Expr::Name(sym) => {
                if self.unsigned_locals.contains(sym) {
                    return true;
                }
                if let Some(sid) = self.design.resolve_signal(self.inst, *sym) {
                    return self.design.signal(sid).is_unsigned;
                }
                false
            }
            Expr::Slice { prefix, .. } => self.expr_is_numeric_unsigned_inner(*prefix, depth + 1),
            Expr::IndexedOrCall { prefix, args } => {
                let name_sym = match &self.hir().expr(*prefix).kind {
                    Expr::Name(s) => Some(*s),
                    Expr::Selected { field, .. } => Some(*field),
                    _ => None,
                };
                if let Some(sym) = name_sym {
                    let fname = self.design.interner.resolve(sym);
                    match fname {
                        "unsigned" | "u_unsigned" | "unresolved_unsigned" | "to_unsigned" => {
                            return true;
                        }
                        "signed"
                        | "u_signed"
                        | "unresolved_signed"
                        | "to_signed"
                        | "std_logic_vector"
                        | "std_ulogic_vector"
                        | "bit_vector"
                        | "to_stdlogicvector"
                        | "to_bitvector" => return false,
                        "resize"
                        | "shift_left"
                        | "shift_right"
                        | "rotate_left"
                        | "rotate_right"
                        | "to_01" => {
                            if let Some(ae) = args.first().and_then(|a| a.actual) {
                                return self.expr_is_numeric_unsigned_inner(ae, depth + 1);
                            }
                            return false;
                        }
                        _ => {}
                    }
                }
                self.expr_is_numeric_unsigned_inner(*prefix, depth + 1)
            }
            Expr::Unary { rhs, .. } => self.expr_is_numeric_unsigned_inner(*rhs, depth + 1),
            Expr::Binary { op, lhs, rhs } => match op {
                BinaryOp::Sll
                | BinaryOp::Srl
                | BinaryOp::Sla
                | BinaryOp::Sra
                | BinaryOp::Rol
                | BinaryOp::Ror => self.expr_is_numeric_unsigned_inner(*lhs, depth + 1),
                BinaryOp::Add
                | BinaryOp::Sub
                | BinaryOp::Mul
                | BinaryOp::Div
                | BinaryOp::Rem
                | BinaryOp::Mod
                | BinaryOp::And
                | BinaryOp::Or
                | BinaryOp::Xor
                | BinaryOp::Nand
                | BinaryOp::Nor
                | BinaryOp::Xnor
                | BinaryOp::Concat => {
                    self.expr_is_numeric_unsigned_inner(*lhs, depth + 1)
                        || self.expr_is_numeric_unsigned_inner(*rhs, depth + 1)
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn sig_fits_vm(&self, sig: SigId) -> bool {
        if self
            .is_multi_driver
            .get(sig.0 as usize)
            .copied()
            .unwrap_or(false)
        {
            return false;
        }
        let info = self.design.signal(sig);
        match &info.layout {
            ValueLayout::Scalar { bits: 53, .. } => false,
            ValueLayout::Logic9 | ValueLayout::Enum { .. } | ValueLayout::Scalar { .. } => true,
            ValueLayout::Array { elem, .. } => {
                matches!(**elem, ValueLayout::Logic9) && info.state_bytes <= 64
            }
            _ => false,
        }
    }

    /// Slot for a `for` loop variable. Sequential loops that reuse one name share a slot, so the
    /// name-keyed `local_names` map (used by the interpreter hand-offs, e.g. `ReportEval`) sees
    /// the live variable in every loop instead of only the last one. A loop nested inside a loop
    /// with the same variable name is not compiled (None), as sharing would clobber the outer one.
    fn alloc_for_var(&mut self, var: Symbol) -> Option<u16> {
        if self.for_active.contains(&var) {
            return None;
        }
        if let Some(&slot) = self.local_slots.get(&var)
            && self.for_var_slots.get(&var) == Some(&slot)
        {
            return Some(slot);
        }
        let slot = self.alloc_slot(Some(var));
        self.for_var_slots.insert(var, slot);
        Some(slot)
    }

    fn compile_for_body(&mut self, var: Symbol, body: &[SeqStmt]) -> Option<()> {
        self.for_active.push(var);
        let r = self.compile_seq_stmts(body);
        self.for_active.pop();
        r
    }

    fn alloc_slot(&mut self, sym: Option<Symbol>) -> u16 {
        let s = self.n_locals as u16;
        self.n_locals += 1;
        if let Some(k) = sym {
            self.local_slots.insert(k, s);
        }
        s
    }

    /// Index-expression type hint for index errors: a `strings` index naming the declared
    /// type of a plain-name index (`""` = name of unknown type), or `u16::MAX` (no name).
    fn idx_hint(&mut self, e: ExprId) -> u16 {
        let Expr::Name(s) = self.hir().expr(e).kind else {
            return u16::MAX;
        };
        let ty = crate::eval::decl_scalar_type_name(self.design, self.proc, s).unwrap_or_default();
        self.intern_string(ty).unwrap_or(u16::MAX)
    }

    /// `'pos` of character literal `c` in type `ty` (CHARACTER → code point; other
    /// enumerations → the literal's position). `None` if `ty` is unknown or `c` is
    /// not a literal of that type.
    fn char_lit_pos_in_type(&self, c: char, ty: Symbol) -> Option<i64> {
        if self.design.interner.resolve(ty).eq_ignore_ascii_case("character") {
            return Some(c as i64);
        }
        let vs = self.design.enum_type_variants.get(&ty)?;
        let mut buf = [0u8; 4];
        let ch = c.encode_utf8(&mut buf);
        let lit = format!("'{ch}'");
        vs.iter().position(|v| v == &lit).map(|i| i as i64)
    }

    /// Index-type `'pos` of a typeless character literal used to index `obj`.
    fn char_lit_index_pos(&self, obj: Symbol, c: char) -> Option<i64> {
        let name = crate::eval::decl_index_type_name(self.design, self.proc, obj)?;
        if name.eq_ignore_ascii_case("character") {
            return Some(c as i64);
        }
        let ty = self.design.interner.lookup_vhdl(&name)?;
        self.char_lit_pos_in_type(c, ty)
    }

    /// Compile an array index. A typeless character literal (`'0'`) is folded to
    /// the index type's `'pos` (`Int(48)` on CHARACTER) so the VM can keep using
    /// `to_int()` on the hot path.
    fn compile_index_expr(&mut self, obj: Symbol, idx: ExprId) -> Option<()> {
        let mut e = idx;
        while let Expr::Paren(inner) = self.hir().expr(e).kind {
            e = inner;
        }
        if let Expr::CharLit(c) = self.hir().expr(e).kind
            && let Some(pos) = self.char_lit_index_pos(obj, c)
        {
            self.emit_const(VmVal::Int(pos));
            return Some(());
        }
        self.compile_expr(idx)
    }

    /// Static discrete bound: an integer, or a character / enum literal as `'pos`
    /// in `index_ty`.
    fn eval_static_discrete_bound(&self, e: ExprId, index_ty: Option<Symbol>) -> Option<i64> {
        if let Some(n) = self.eval_static_int(e) {
            return Some(n);
        }
        let mut e = e;
        while let Expr::Paren(inner) = self.hir().expr(e).kind {
            e = inner;
        }
        match &self.hir().expr(e).kind {
            Expr::CharLit(c) => self.char_lit_pos_in_type(*c, index_ty?),
            Expr::Name(sym) => self
                .design
                .resolve_enum(self.inst, *sym)
                .map(|(idx, _)| *idx as i64),
            _ => None,
        }
    }

    fn emit(&mut self, instr: Instr) -> usize {
        let idx = self.code.len();
        if let Instr::StoreLocal(slot) = instr
            && !self.ranged_slots.is_empty()
            && let Some(&ri) = self.ranged_slots.get(&slot)
            && !self.store_provably_in_range(ri)
        {
            self.code.push(Instr::StoreLocalChecked { slot, idx: ri });
            return idx;
        }
        self.code.push(instr);
        idx
    }

    /// The value about to be stored into a ranged local (top of stack, produced by the
    /// last emitted instruction) is statically inside `range_checks[ri]`. Only a
    /// straight-line producer counts: a store that is itself a jump target may receive
    /// the value from another path.
    fn store_provably_in_range(&self, ri: u32) -> bool {
        if self.jump_target_at == Some(self.code.len()) {
            return false;
        }
        let d = self.pools.range_checks[ri as usize];
        let within = |lo: i64, hi: i64| lo >= d.lo && hi <= d.hi;
        match self.code.last() {
            Some(Instr::PushConst(c)) => match self.pools.consts.get(*c as usize) {
                Some(VmVal::Int(n)) => within(*n, *n),
                _ => false,
            },
            Some(Instr::LoadLocal(src)) => {
                if let Some(&si) = self.ranged_slots.get(src) {
                    let s = self.pools.range_checks[si as usize];
                    within(s.lo, s.hi)
                } else if let Some(&(lo, hi)) = self.loop_var_ranges.get(src) {
                    within(lo, hi)
                } else {
                    false
                }
            }
            // 'LENGTH is always a natural value.
            Some(Instr::AttrLength) => within(0, i32::MAX as i64),
            _ => false,
        }
    }

    fn patch_jump(&mut self, idx: usize, target: usize) {
        if target == self.code.len() {
            self.jump_target_at = Some(target);
        }
        let t = target as u32;
        match &mut self.code[idx] {
            Instr::Jump(x)
            | Instr::JumpIfFalse(x)
            | Instr::JumpIfTrue(x)
            | Instr::ForInitCheck { exit_pc: x, .. }
            | Instr::ForStepOrJump { exit_pc: x, .. }
            | Instr::RisingEdgeJumpIfFalse { target: x, .. }
            | Instr::FallingEdgeJumpIfFalse { target: x, .. }
            | Instr::ShortCircuit { target: x, .. } => *x = t,
            _ => {}
        }
    }

    fn match_edge_expr(&self, expr_id: ExprId) -> Option<(SigId, bool)> {
        if let Expr::IndexedOrCall { prefix, args } = &self.hir().expr(expr_id).kind
            && args.len() == 1
                && let Expr::Name(sym) = self.hir().expr(*prefix).kind {
                    let fname = self.design.interner.resolve(sym);
                    if (fname == "rising_edge" || fname == "falling_edge")
                        && let Some(ae) = args[0].actual
                        && let Expr::Name(sig_sym) = self.hir().expr(ae).kind
                    {
                        let sid = self.design.resolve_signal(self.inst, sig_sym)?;
                        return Some((sid, fname == "rising_edge"));
                    }
                }
        None
    }

    fn intern_string(&mut self, s: String) -> Option<u16> {
        if self.pools.strings.len() >= u16::MAX as usize {
            return None;
        }
        let idx = self.pools.strings.len() as u16;
        self.pools.strings.push(s);
        Some(idx)
    }

    fn eval_static_int(&self, expr_id: ExprId) -> Option<i64> {
        match &self.hir().expr(expr_id).kind {
            Expr::IntLit(n) => Some(*n),
            Expr::Name(s) => self.design.resolve_const(self.inst, *s)?.as_int(),
            Expr::Paren(e) => self.eval_static_int(*e),
            Expr::Unary {
                op: UnaryOp::Minus,
                rhs,
            } => self.eval_static_int(*rhs).map(|n| n.wrapping_neg()),
            Expr::Binary { op, lhs, rhs } => {
                let a = self.eval_static_int(*lhs)?;
                let b = self.eval_static_int(*rhs)?;
                match op {
                    BinaryOp::Add => Some(a.wrapping_add(b)),
                    BinaryOp::Sub => Some(a.wrapping_sub(b)),
                    BinaryOp::Mul => Some(a.wrapping_mul(b)),
                    BinaryOp::Div if b != 0 => Some(a.wrapping_div(b)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn static_vec_width(&self, expr_id: ExprId) -> Option<usize> {
        match &self.hir().expr(expr_id).kind {
            Expr::CharLit(c) => vm_char_lit(*c).map(|_| 1),
            Expr::StringLit(s) => Some(s.len()),
            Expr::BitStringLit(s) => match parse_bit_string_literal(s) {
                crate::value::SimVal::LogicVec { bits, .. } => Some(bits.len()),
                _ => None,
            },
            Expr::Paren(inner) => self.static_vec_width(*inner),
            Expr::Name(sym) => {
                if let Some(&slot) = self.local_slots.get(sym) {
                    return self.local_vec_widths.get(&slot).copied();
                }
                if let Some(sid) = self.design.resolve_signal(self.inst, *sym) {
                    let info = self.design.signal(sid);
                    return match &info.layout {
                        ValueLayout::Logic9 => Some(1),
                        ValueLayout::Enum { variants } if crate::value::is_bit_enum(variants) => {
                            Some(1)
                        }
                        ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
                            Some(info.state_bytes)
                        }
                        _ => None,
                    };
                }
                None
            }
            Expr::Unary { rhs, .. } => self.static_vec_width(*rhs),
            Expr::Binary { op, lhs, rhs } => match op {
                BinaryOp::Concat => Some(
                    self.static_vec_width(*lhs)?
                        .saturating_add(self.static_vec_width(*rhs)?),
                ),
                BinaryOp::Sll
                | BinaryOp::Srl
                | BinaryOp::Sla
                | BinaryOp::Sra
                | BinaryOp::Rol
                | BinaryOp::Ror => self.static_vec_width(*lhs),
                BinaryOp::And
                | BinaryOp::Or
                | BinaryOp::Xor
                | BinaryOp::Nand
                | BinaryOp::Nor
                | BinaryOp::Xnor => self.static_vec_width(*lhs),
                _ => None,
            },
            Expr::Slice { range, .. } => {
                let RangeHir::Bounds { lhs, dir, rhs, .. } = range else {
                    return None;
                };
                let l = self.eval_static_int(*lhs)?;
                let r = self.eval_static_int(*rhs)?;
                Some(if *dir == Dir::To {
                    (r - l + 1).max(0) as usize
                } else {
                    (l - r + 1).max(0) as usize
                })
            }
            Expr::IndexedOrCall { prefix, args } => {
                let Expr::Name(sym) = self.hir().expr(*prefix).kind else {
                    return None;
                };
                let fname = self.design.interner.resolve(sym);
                match fname {
                    "to_unsigned" | "to_signed" | "resize" if args.len() == 2 => {
                        let w = self.eval_static_int(args[1].actual?)?;
                        Some(w.max(0) as usize)
                    }
                    "std_logic_vector" | "std_ulogic_vector" | "unsigned"
                    | "unresolved_unsigned" | "signed" | "unresolved_signed"
                        if args.len() == 1 =>
                    {
                        self.static_vec_width(args[0].actual?)
                    }
                    "shift_left" | "shift_right" | "rotate_left" | "rotate_right"
                        if args.len() == 2 =>
                    {
                        self.static_vec_width(args[0].actual?)
                    }
                    _ if args.len() == 1 => {
                        if let Some(&slot) = self.local_slots.get(&sym)
                            && self.local_vec_widths.contains_key(&slot) {
                                return Some(1);
                            }
                        if let Some(sid) = self.design.resolve_signal(self.inst, sym) {
                            let info = self.design.signal(sid);
                            if let ValueLayout::Array {
                                elem_bytes, elem, ..
                            } = &info.layout
                            {
                                if matches!(**elem, ValueLayout::Logic9) {
                                    return Some(1);
                                }
                                if let ValueLayout::Array { elem: ie, .. } = elem.as_ref()
                                    && matches!(**ie, ValueLayout::Logic9) {
                                        return Some(*elem_bytes);
                                    }
                            }
                        }
                        None
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn eval_static_time_fs(&self, expr_id: ExprId) -> Option<u64> {
        match &self.hir().expr(expr_id).kind {
            Expr::PhysicalLit {
                int_val,
                real_val,
                is_int,
                unit,
            } => {
                let m = time_unit_fs(self.design.interner.resolve(*unit))?;
                let fs = if *is_int {
                    int_val.checked_mul(m)?
                } else {
                    (*real_val * m as f64) as i64
                };
                Some(fs.max(0) as u64)
            }
            Expr::Binary { op, lhs, rhs } => {
                let a = self.eval_static_time_fs(*lhs)?;
                let b = self.eval_static_int(*rhs)?;
                match op {
                    BinaryOp::Div if b > 0 => Some(a / b as u64),
                    BinaryOp::Mul if b >= 0 => Some(a.saturating_mul(b as u64)),
                    _ => None,
                }
            }
            Expr::Paren(e) => self.eval_static_time_fs(*e),
            _ => None,
        }
    }

    /// `compile_expr` for a context whose type is a VM scalar (see `interp_expr_ok`).
    /// Layout of a signal name, record field or array element (`s`, `s.f`, `s(i)`).
    fn sig_expr_layout(&self, e: ExprId) -> Option<&'a ValueLayout> {
        match &self.hir().expr(e).kind {
            Expr::Paren(inner) => self.sig_expr_layout(*inner),
            Expr::Name(sym) => {
                if self.local_slots.contains_key(sym) || self.interp_locals.contains(sym) {
                    return None;
                }
                let sid = self.design.resolve_signal(self.inst, *sym)?;
                Some(&self.design.signal(sid).layout)
            }
            Expr::Selected { prefix, field } => {
                let ValueLayout::Record { fields } = self.sig_expr_layout(*prefix)? else {
                    return None;
                };
                let fname = self.design.interner.resolve(*field);
                fields.iter().find(|(n, _, _)| n.eq_ignore_ascii_case(fname)).map(|(_, _, fl)| fl)
            }
            Expr::IndexedOrCall { prefix, args } if args.len() == 1 => {
                let ValueLayout::Array { elem, .. } = self.sig_expr_layout(*prefix)? else {
                    return None;
                };
                Some(elem)
            }
            _ => None,
        }
    }

    fn char_ctx_of(&self, e: ExprId) -> Option<CharCtx<'a>> {
        char_ctx_of_layout(self.sig_expr_layout(e)?)
    }

    /// Compile `e`; a character literal that is also a user character enum literal takes
    /// its encoding from `ctx` (type-directed), and is not compiled without one.
    fn compile_expr_char_ctx(
        &mut self,
        e: ExprId,
        ctx: Option<CharCtx<'a>>,
        scalar_ctx: bool,
    ) -> Option<()> {
        let mut lit = e;
        while let Expr::Paren(inner) = self.hir().expr(lit).kind {
            lit = inner;
        }
        if let Expr::CharLit(c) = self.hir().expr(lit).kind
            && char_is_ambiguous(c)
        {
            match ctx? {
                CharCtx::Logic => {
                    let l = logic9_from_vhdl_char_lit(c)?;
                    self.emit_const(VmVal::Logic(l));
                }
                CharCtx::Enum(variants) => {
                    let mut buf = [0u8; 4];
                    let ch = c.encode_utf8(&mut buf);
                    let pos = variants.iter().position(|v| {
                        v.len() == ch.len() + 2 && v.starts_with('\'') && v[1..].starts_with(&*ch)
                    })?;
                    self.emit_const(VmVal::Enum(pos as u32));
                }
            }
            return Some(());
        }
        if scalar_ctx {
            self.compile_scalar_ctx_expr(e)
        } else {
            self.compile_expr(e)
        }
    }

    fn compile_scalar_ctx_expr(&mut self, expr_id: ExprId) -> Option<()> {
        self.interp_expr_ok = true;
        self.compile_expr(expr_id)
    }

    fn compile_expr(&mut self, expr_id: ExprId) -> Option<()> {
        let ok = std::mem::replace(&mut self.interp_expr_ok, false);
        if !ok || !self.hybrid() || self.compiling_subprog {
            return self.compile_expr_inner(expr_id);
        }
        let code_len = self.code.len();
        let wm = self.pools.mark();
        if self.compile_expr_inner(expr_id).is_some() {
            return Some(());
        }
        self.code.truncate(code_len);
        self.pools.rollback(wm);
        self.emit_interp_expr(expr_id)
    }

    /// W6-6a: a hybrid process expression in a VM-scalar context that names an
    /// interpreter-held local (`v_Job.kind`, `alive(v_Job)`) is evaluated by `EvalCtx`.
    #[cold]
    #[inline(never)]
    fn emit_interp_expr(&mut self, expr_id: ExprId) -> Option<()> {
        let mut names = HashSet::new();
        collect_expr_names(self.hir(), expr_id, &mut names);
        if !names.iter().any(|n| self.interp_locals.contains(n)) {
            return None;
        }
        let slots: Vec<(u16, Symbol)> = self
            .local_slots
            .iter()
            .filter(|&(&sym, _)| names.contains(&sym))
            .map(|(&sym, &slot)| (slot, sym))
            .collect();
        if slots.iter().any(|(slot, _)| {
            matches!(
                self.slot_family.get(slot),
                Some(VmFamily::Char | VmFamily::File | VmFamily::Opaque)
            )
        }) {
            return None;
        }
        let idx = self.pools.interp_stmts.len() as u32;
        let span = self.hir().expr(expr_id).span;
        self.pools.interp_stmts.push(InterpStmtDesc {
            stmt: SeqStmt::Null { span },
            slots,
            sub_ctx: None,
            expr: Some(expr_id),
        });
        self.emit(Instr::InterpExpr(idx));
        Some(())
    }

    fn compile_expr_inner(&mut self, expr_id: ExprId) -> Option<()> {
        if let Some(r) = self.try_compile_vm_arr_expr(expr_id) {
            return r;
        }
        if self.compiling_subprog
            && let Some(r) = self.try_compile_real_expr(expr_id)
        {
            return r;
        }
        if self.compiling_subprog && self.touches_opaque_slot(expr_id) {
            return None;
        }
        if !self.time_slots.is_empty() && self.touches_time_slot(expr_id) {
            return None;
        }
        match &self.hir().expr(expr_id).kind {
            Expr::IntLit(n) => {
                self.emit_const(VmVal::Int(*n));
                Some(())
            }
            Expr::CharLit(c) => {
                let l = vm_char_lit(*c)?;
                self.emit_const(VmVal::Logic(l));
                Some(())
            }
            Expr::StringLit(s) => {
                if s.chars().any(char_is_ambiguous) {
                    return None;
                }
                let v = VmVal::from_bin_str(s)?;
                self.emit_const(v);
                Some(())
            }
            Expr::BitStringLit(s) => {
                let sv = parse_bit_string_literal(s);
                let v = simval_to_vmval(&sv)?;
                self.emit_const(v);
                Some(())
            }
            Expr::Paren(inner) => self.compile_expr(*inner),
            Expr::Name(sym) => {
                let sym = *sym;
                if self.interp_locals.contains(&sym) {
                    return None;
                }
                if let Some(&slot) = self.local_slots.get(&sym) {
                    if matches!(
                        self.slot_family.get(&slot),
                        Some(VmFamily::Char | VmFamily::File | VmFamily::Opaque)
                    ) {
                        return None;
                    }
                    self.emit(Instr::LoadLocal(slot));
                    return Some(());
                }
                if self.prot_scalar_field(sym) {
                    let idx = self.intern_prot_field(sym)?;
                    self.emit(Instr::LoadField(idx));
                    return Some(());
                }
                if self.prot_opaque_field(sym) {
                    return None;
                }
                if let Some(ty) = self.prot_scope.as_ref().map(|p| p.0)
                    && self.try_emit_method_call(ty, sym, &[], MethodObj::Current, true)
                {
                    return Some(());
                }
                if self.pkg_scope {
                    if let Some((idx, _)) = self.design.resolve_enum(self.inst, sym) {
                        self.emit_const(VmVal::Enum(*idx as u32));
                        return Some(());
                    }
                    return match self.design.interner.resolve(sym) {
                        "true" => {
                            self.emit_const(VmVal::Bool(true));
                            Some(())
                        }
                        "false" => {
                            self.emit_const(VmVal::Bool(false));
                            Some(())
                        }
                        _ => None,
                    };
                }
                if let Some(sid) = self.design.resolve_signal(self.inst, sym) {
                    if !self.sig_fits_vm(sid) {
                        return None;
                    }
                    self.emit(Instr::LoadSig(sid));
                    return Some(());
                }
                if let Some(cv) = self.design.resolve_const(self.inst, sym) {
                    let is_signed = self
                        .design
                        .resolve_const_expr(self.inst, sym)
                        .and_then(|(_, _, tsym, _)| tsym)
                        .is_some_and(|ts| {
                            matches!(
                                self.design.interner.resolve(ts),
                                "signed" | "u_signed" | "unresolved_signed"
                            ) || self.design.vector_subtypes.get(&ts) == Some(&true)
                        });
                    let mut vmv = const_to_vmval(cv)?;
                    if matches!(vmv, VmVal::Real(_)) && !self.compiling_subprog {
                        return None;
                    }
                    if is_signed
                        && let VmVal::Vec64 { ref mut signed, .. } = vmv
                    {
                        *signed = true;
                    }
                    self.emit_const(vmv);
                    return Some(());
                }
                if let Some((idx, _)) = self.design.resolve_enum(self.inst, sym) {
                    self.emit_const(VmVal::Enum(*idx as u32));
                    return Some(());
                }
                // Parameterless architecture function called without parentheses.
                if let Some(&(fn_idx, 0)) = self.fn_table.get(&(self.inst, sym)) {
                    self.emit(Instr::CallFn { fn_idx, n_args: 0 });
                    return Some(());
                }
                match self.design.interner.resolve(sym) {
                    "true" => {
                        self.emit_const(VmVal::Bool(true));
                        Some(())
                    }
                    "false" => {
                        self.emit_const(VmVal::Bool(false));
                        Some(())
                    }
                    _ => None,
                }
            }
            Expr::Aggregate(elems) => {
                if elems.len() == 1 && elems[0].choices.iter().any(|c| matches!(c, Choice::Others))
                    && let Expr::CharLit(c) = self.hir().expr(elems[0].value).kind
                        && let Some(l) = vm_char_lit(c) {
                            self.emit_const(VmVal::OthersLogic(l));
                            return Some(());
                        }
                None
            }
            Expr::Unary { op, rhs } => {
                self.compile_expr(*rhs)?;
                self.emit(Instr::Unary(*op));
                Some(())
            }
            Expr::Binary { op, lhs, rhs } => {
                // W6-5c: `=`/`/=` on a vector record-signal field (or a slice of one) never
                // depends on signedness.
                if matches!(op, BinaryOp::Eq | BinaryOp::Neq) {
                    self.sig_field_vec_expr.push(*lhs);
                    self.sig_field_vec_expr.push(*rhs);
                }
                if self.compiling_subprog
                    && !matches!(
                        op,
                        BinaryOp::Add
                            | BinaryOp::Sub
                            | BinaryOp::Mul
                            | BinaryOp::Div
                            | BinaryOp::Eq
                            | BinaryOp::Neq
                            | BinaryOp::Lt
                            | BinaryOp::Le
                            | BinaryOp::Gt
                            | BinaryOp::Ge
                    )
                    && (self.is_real_expr(*lhs) || self.is_real_expr(*rhs))
                {
                    return None;
                }
                if *op == BinaryOp::Concat
                    && (self.static_vec_width(expr_id).is_some_and(|w| w > 64)
                        || self.static_vec_width(*lhs).is_some_and(|w| w > 64)
                        || self.static_vec_width(*rhs).is_some_and(|w| w > 64))
                {
                    return None;
                }
                // Known-width IEEE logical ops with unequal lengths fall back to
                // eval, which reports STD_LOGIC_1164."and"/... . Keeps the VM
                // binary hot path unchanged (NVC ieee15).
                if matches!(
                    *op,
                    BinaryOp::And
                        | BinaryOp::Or
                        | BinaryOp::Xor
                        | BinaryOp::Nand
                        | BinaryOp::Nor
                        | BinaryOp::Xnor
                ) {
                    if let (Some(lw), Some(rw)) =
                        (self.static_vec_width(*lhs), self.static_vec_width(*rhs))
                        && lw != rw
                    {
                        return None;
                    }
                }
                let char_ctx = if matches!(
                    op,
                    BinaryOp::Eq | BinaryOp::Neq | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
                ) {
                    self.char_ctx_of(*lhs).or_else(|| self.char_ctx_of(*rhs))
                } else {
                    None
                };
                self.compile_expr_char_ctx(*lhs, char_ctx, false)?;
                let sc_jump = if matches!(
                    *op,
                    BinaryOp::And | BinaryOp::Or | BinaryOp::Nand | BinaryOp::Nor
                ) {
                    let j = self.code.len();
                    self.emit(Instr::ShortCircuit { op: *op, target: 0 });
                    Some(j)
                } else {
                    None
                };
                self.compile_expr_char_ctx(*rhs, char_ctx, false)?;
                let eff_op = if matches!(*op, BinaryOp::Sla | BinaryOp::Sra)
                    && self.expr_is_numeric_unsigned(*lhs)
                {
                    if *op == BinaryOp::Sla {
                        BinaryOp::Sll
                    } else {
                        BinaryOp::Srl
                    }
                } else {
                    *op
                };
                let bin_pc = self.emit(Instr::Binary(eff_op));
                self.op_spans.push((bin_pc as u32, self.hir().expr(expr_id).span));
                if let Some(j) = sc_jump {
                    let end = self.code.len();
                    self.patch_jump(j, end);
                }
                Some(())
            }
            Expr::Slice { prefix, range } => {
                if self.sig_field_vec_expr.contains(&expr_id) {
                    self.sig_field_vec_expr.push(*prefix);
                }
                self.compile_expr(*prefix)?;
                let RangeHir::Bounds { lhs, dir, rhs, .. } = range else {
                    return None;
                };
                let l = self.eval_static_int(*lhs)?;
                let r = self.eval_static_int(*rhs)?;
                self.emit(Instr::SliceConst {
                    left: l as i16,
                    dir_to: *dir == Dir::To,
                    right: r as i16,
                });
                Some(())
            }
            Expr::Attr { prefix, attr, arg } => {
                if let Some(a) = *arg
                    && self.try_emit_character_pos(*prefix, *attr, a)
                {
                    return Some(());
                }
                if arg.is_some() {
                    return None;
                }
                let aname = self.design.interner.resolve(*attr);
                if let Expr::Name(sym) = self.hir().expr(*prefix).kind
                    && let Some(&(left, _dir_to, right, _)) = self.int_arrs.get(&sym)
                {
                    let lo = left.min(right);
                    let hi = left.max(right);
                    let n = match aname {
                        "length" => hi - lo + 1,
                        "left" => left,
                        "right" => right,
                        "low" => lo,
                        "high" => hi,
                        _ => return None,
                    };
                    self.emit_const(VmVal::Int(n));
                    return Some(());
                }
                if aname == "event" {
                    if self.pkg_scope {
                        return None;
                    }
                    if let Expr::Name(sym) = self.hir().expr(*prefix).kind {
                        let sid = self.design.resolve_signal(self.inst, sym)?;
                        self.emit(Instr::SigEvent(sid));
                        return Some(());
                    }
                    return None;
                }
                if let Expr::Name(sym) = self.hir().expr(*prefix).kind
                    && !self.local_slots.contains_key(&sym)
                        && self.design.resolve_signal(self.inst, sym).is_none()
                        && self.design.array_type_bounds.contains_key(&sym)
                    {
                        return None;
                    }
                self.compile_expr(*prefix)?;
                match aname {
                    "high" => {
                        self.emit(Instr::AttrHigh);
                        Some(())
                    }
                    "low" => {
                        self.emit(Instr::AttrLow);
                        Some(())
                    }
                    "length" => {
                        self.emit(Instr::AttrLength);
                        Some(())
                    }
                    _ => None,
                }
            }
            Expr::Selected { prefix, field } => {
                let field = *field;
                if let Some(d) = self.sig_field_desc(expr_id) {
                    let idx = self.pools.sig_fields.len() as u32;
                    self.pools.sig_fields.push(d);
                    self.emit(Instr::LoadSigField(idx));
                    return Some(());
                }
                let Expr::Name(obj) = self.hir().expr(*prefix).kind else {
                    return None;
                };
                let (ty, mobj) = self.method_target(obj)?;
                if self.try_emit_method_call(ty, field, &[], mobj, true) {
                    Some(())
                } else {
                    None
                }
            }
            Expr::IndexedOrCall { prefix, args } => {
                let selected = match &self.hir().expr(*prefix).kind {
                    Expr::Selected { prefix: obj_e, field } => {
                        let field = *field;
                        match self.hir().expr(*obj_e).kind {
                            Expr::Name(obj) => Some((obj, field)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some((obj, field)) = selected {
                    let (ty, mobj) = self.method_target(obj)?;
                    let args = args.clone();
                    return if self.try_emit_method_call(ty, field, &args, mobj, true) {
                        Some(())
                    } else {
                        None
                    };
                }
                if let Expr::Attr {
                    prefix: ap,
                    attr,
                    arg: None,
                } = self.hir().expr(*prefix).kind
                    && args.len() == 1
                    && args[0].formal.is_none()
                    && let Some(actual) = args[0].actual
                    && self.try_emit_character_pos(ap, attr, actual)
                {
                    return Some(());
                }
                let Expr::Name(sym) = self.hir().expr(*prefix).kind else {
                    return None;
                };
                let fname = self.design.interner.resolve(sym);
                // W6-5c: `unsigned(rec_sig.f(h downto l))` fixes the signedness itself.
                if matches!(fname, "unsigned" | "signed" | "std_logic_vector" | "std_ulogic_vector")
                    && args.len() == 1
                    && let Some(a) = args[0].actual
                {
                    self.sig_field_vec_expr.push(a);
                }

                if (fname == "rising_edge" || fname == "falling_edge") && args.len() == 1 {
                    if self.pkg_scope {
                        return None;
                    }
                    let ae = args[0].actual?;
                    let Expr::Name(clk_sym) = self.hir().expr(ae).kind else {
                        return None;
                    };
                    let sid = self.design.resolve_signal(self.inst, clk_sym)?;
                    self.emit(if fname == "rising_edge" {
                        Instr::RisingEdge(sid)
                    } else {
                        Instr::FallingEdge(sid)
                    });
                    return Some(());
                }

                if args.len() == 1 {
                    if let Some(&(_, _, _, arr_idx)) = self.int_arrs.get(&sym) {
                        let ie = args[0].actual?;
                        let ity = self.idx_hint(ie);
                        self.compile_index_expr(sym, ie)?;
                        self.emit(Instr::LoadIntArrElem { arr: arr_idx, ity });
                        return Some(());
                    }
                    if let Some(&slot) = self.local_slots.get(&sym) {
                        self.emit(Instr::LoadLocal(slot));
                        self.compile_index_expr(sym, args[0].actual?)?;
                        self.emit(Instr::IndexDyn);
                        return Some(());
                    }
                    if self.pkg_scope && self.design.resolve_signal(self.inst, sym).is_some() {
                        return None;
                    }
                    if let Some(sid) = self.design.resolve_signal(self.inst, sym) {
                        let info = self.design.signal(sid);
                        if let ValueLayout::Array {
                            left,
                            dir,
                            elem_bytes,
                            elem,
                            ..
                        } = &info.layout
                        {
                            if matches!(**elem, ValueLayout::Logic9) && info.state_bytes <= 64 {
                                self.emit(Instr::LoadSig(sid));
                                self.compile_index_expr(sym, args[0].actual?)?;
                                self.emit(Instr::IndexDyn);
                                return Some(());
                            }
                            if let ValueLayout::Array {
                                left: el,
                                dir: ed,
                                elem: ie,
                                ..
                            } = elem.as_ref()
                                && matches!(**ie, ValueLayout::Logic9) && *elem_bytes <= 64 {
                                    let ity = self.idx_hint(args[0].actual?);
                                    self.compile_index_expr(sym, args[0].actual?)?;
                                    self.emit_load_ram(RamLoadDesc {
                                        sig: sid,
                                        left: *left,
                                        dir_to: *dir == Dir::To,
                                        elem_bytes: *elem_bytes as u16,
                                        elem_left: *el as i16,
                                        elem_dir_to: *ed == Dir::To,
                                        elem_is_scalar_logic: false,
                                        elem_signed: info.is_signed,
                                        ity,
                                    });
                                    return Some(());
                                }
                        }
                        return None;
                    }
                }

                match fname {
                    "endfile" if args.len() == 1 => {
                        let actual = args[0].actual?;
                        let Expr::Name(s) = self.hir().expr(actual).kind else {
                            return None;
                        };
                        if !self.file_formals.contains(&s) {
                            return None;
                        }
                        let idx = self.intern_file_sym(s)?;
                        self.emit(Instr::FileEndfile(idx));
                        return Some(());
                    }
                    "std_logic_vector" | "std_ulogic_vector" | "unsigned"
                    | "unresolved_unsigned" => {
                        if args.len() != 1 {
                            return None;
                        }
                        self.compile_expr(args[0].actual?)?;
                        self.emit(Instr::CastSigned(false));
                        return Some(());
                    }
                    "signed" | "unresolved_signed" => {
                        if args.len() != 1 {
                            return None;
                        }
                        self.compile_expr(args[0].actual?)?;
                        self.emit(Instr::CastSigned(true));
                        return Some(());
                    }
                    "to_x01" if args.len() == 1 && args[0].formal.is_none() => {
                        self.compile_expr(args[0].actual?)?;
                        self.emit(Instr::ToX01);
                        return Some(());
                    }
                    "to_integer" if args.len() == 1 => {
                        self.compile_expr(args[0].actual?)?;
                        self.emit(Instr::ToInt);
                        return Some(());
                    }
                    "to_unsigned" if args.len() == 2 => {
                        self.compile_expr(args[0].actual?)?;
                        self.compile_expr(args[1].actual?)?;
                        self.emit(Instr::ToUnsigned);
                        return Some(());
                    }
                    "to_signed" if args.len() == 2 => {
                        self.compile_expr(args[0].actual?)?;
                        self.compile_expr(args[1].actual?)?;
                        self.emit(Instr::ToSigned);
                        return Some(());
                    }
                    "shift_right" if args.len() == 2 => {
                        self.compile_expr(args[0].actual?)?;
                        self.compile_expr(args[1].actual?)?;
                        self.emit(Instr::ShiftRight);
                        return Some(());
                    }
                    "shift_left" if args.len() == 2 => {
                        self.compile_expr(args[0].actual?)?;
                        self.compile_expr(args[1].actual?)?;
                        self.emit(Instr::ShiftLeft);
                        return Some(());
                    }
                    "rotate_left" if args.len() == 2 => {
                        self.compile_expr(args[0].actual?)?;
                        self.compile_expr(args[1].actual?)?;
                        self.emit(Instr::RotateLeft);
                        return Some(());
                    }
                    "rotate_right" if args.len() == 2 => {
                        self.compile_expr(args[0].actual?)?;
                        self.compile_expr(args[1].actual?)?;
                        self.emit(Instr::RotateRight);
                        return Some(());
                    }
                    "resize" if args.len() == 2 => {
                        self.compile_expr(args[0].actual?)?;
                        self.compile_expr(args[1].actual?)?;
                        self.emit(Instr::Resize);
                        return Some(());
                    }
                    _ => {}
                }

                if let Some(&(fn_idx, n_params)) = self.fn_table.get(&(self.inst, sym))
                    && args.len() == n_params
                    && args.iter().all(|a| a.formal.is_none())
                {
                    for a in args {
                        self.compile_expr(a.actual?)?;
                    }
                    self.emit(Instr::CallFn {
                        fn_idx,
                        n_args: args.len() as u8,
                    });
                    return Some(());
                }
                if let Some((fn_idx, sig)) = self.resolve_sub_call(sym, args, false) {
                    if sig.params.len() > u8::MAX as usize {
                        return None;
                    }
                    if sig.uses_arrs {
                        self.emit(Instr::ArrMark);
                    }
                    for (i, a) in args.iter().enumerate() {
                        let p = sig.params.get(i)?.clone();
                        self.compile_call_arg(&p, a.actual?)?;
                    }
                    for p in sig.params.iter().skip(args.len()) {
                        let v = p.default_val?;
                        self.emit_const(v);
                    }
                    self.emit(Instr::CallFn {
                        fn_idx,
                        n_args: sig.params.len() as u8,
                    });
                    if sig.uses_arrs {
                        self.emit(Instr::ArrRelease);
                    }
                    return Some(());
                }
                if let Some(ty) = self.prot_scope.as_ref().map(|p| p.0) {
                    let args = args.clone();
                    if self.try_emit_method_call(ty, sym, &args, MethodObj::Current, true) {
                        return Some(());
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn hybrid(&self) -> bool {
        !self.interp_locals.is_empty()
    }

    /// Family of an actual, for compile-time overload resolution.
    /// `None` means unknown and disqualifies disambiguation.
    fn expr_family(&self, expr_id: ExprId) -> Option<VmFamily> {
        match &self.hir().expr(expr_id).kind {
            Expr::IntLit(_) => Some(VmFamily::Int),
            Expr::RealLit(_) => Some(VmFamily::Real),
            Expr::Paren(inner) => self.expr_family(*inner),
            Expr::CharLit(c) => vm_char_lit(*c).map(|_| VmFamily::Logic),
            Expr::Name(sym) => {
                if let Some(&slot) = self.local_slots.get(sym) {
                    return self.slot_family.get(&slot).copied();
                }
                if self.prot_scalar_field(*sym) {
                    return self.prot_field_family(*sym);
                }
                match self.design.interner.resolve(*sym) {
                    "true" | "false" => Some(VmFamily::Bool),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Pick the single compiled subprogram this call targets.
    fn resolve_sub_call(&self, sym: Symbol, args: &[Assoc], want_proc: bool) -> Option<(u16, SubSig)> {
        let table = self.sub_table?;
        if args.iter().any(|a| a.formal.is_some()) {
            return None;
        }
        let mut cands: Vec<(u16, SubSig)> = Vec::new();
        // Visible overloads of this kind and arity, compiled or not: with more than one, a
        // lone compiled candidate is not proof the call means it (`f("1")` must not bind
        // to a compiled `f(integer)` when `f(bit_vector)` stays interpreted).
        let mut visible = 0usize;
        let mut uncompiled = 0usize;
        for (_fidx, decl) in self.design.lookup_subprograms(self.inst, sym) {
            let Decl::Subprogram { kind, params, .. } = decl else {
                continue;
            };
            let is_proc = *kind == SubprogKind::Procedure;
            if is_proc != want_proc {
                continue;
            }
            let n_formals: usize = params.iter().map(|p| p.names.len()).sum();
            let n_required: usize =
                params.iter().filter(|p| p.default.is_none()).map(|p| p.names.len()).sum();
            let arity_ok = args.len() <= n_formals && args.len() >= n_required;
            if arity_ok {
                visible += 1;
            }
            let ptr = decl as *const Decl as usize;
            let Some(&(idx, ref sig)) = table.get(&ptr) else {
                if arity_ok {
                    uncompiled += 1;
                }
                continue;
            };
            if sig.is_proc != want_proc {
                continue;
            }
            if args.len() > sig.params.len() {
                continue;
            }
            if sig.params.iter().skip(args.len()).any(|p| !p.has_default) {
                continue;
            }
            cands.push((idx, sig.clone()));
        }
        if cands.len() > 1 {
            let mut fams = Vec::with_capacity(args.len());
            for a in args {
                fams.push(self.expr_family(a.actual?)?);
            }
            cands.retain(|(_, sig)| {
                fams.iter()
                    .enumerate()
                    .all(|(i, fam)| sig.params[i].family == *fam)
            });
        }
        if visible > 1 && uncompiled > 0 {
            return None;
        }
        if cands.len() == 1 { cands.pop() } else { None }
    }

    fn prot_scalar_field(&self, sym: Symbol) -> bool {
        self.prot_scope
            .as_ref()
            .is_some_and(|(_, scalars, _)| scalars.contains(&sym))
    }

    fn prot_opaque_field(&self, sym: Symbol) -> bool {
        self.prot_scope
            .as_ref()
            .is_some_and(|(_, _, opaque)| opaque.contains(&sym))
    }

    fn prot_field_family(&self, sym: Symbol) -> Option<VmFamily> {
        let ty = self.prot_scope.as_ref()?.0;
        let (_, decls) = self.design.protected_bodies.get(&ty)?;
        for d in decls {
            if let Decl::Variable { names, subtype, .. } = d
                && names.contains(&sym)
            {
                return tm_family(type_mark_name(self.design, subtype));
            }
        }
        None
    }

    fn intern_prot_field(&mut self, sym: Symbol) -> Option<u16> {
        if let Some(i) = self.pools.prot_fields.iter().position(|s| *s == sym) {
            return Some(i as u16);
        }
        let i = self.pools.prot_fields.len();
        if i > u16::MAX as usize {
            return None;
        }
        self.pools.prot_fields.push(sym);
        Some(i as u16)
    }

    /// Pick one compiled method of `type_sym`.
    fn resolve_method(
        &self,
        type_sym: Symbol,
        meth: Symbol,
        args: &[Assoc],
        want_proc: bool,
    ) -> Option<(u16, SubSig)> {
        let table = self.sub_table?;
        if args.iter().any(|a| a.formal.is_some()) {
            return None;
        }
        let (_, decls) = self.design.protected_bodies.get(&type_sym)?;
        let mut cands: Vec<(u16, SubSig)> = Vec::new();
        for decl in decls {
            let Decl::Subprogram { kind, name, .. } = decl else {
                continue;
            };
            if *name != meth {
                continue;
            }
            let is_proc = *kind == SubprogKind::Procedure;
            if is_proc != want_proc {
                continue;
            }
            let ptr = decl as *const Decl as usize;
            if self.pools.method_owner.get(&ptr).copied() != Some(type_sym) {
                continue;
            }
            let Some(&(idx, ref sig)) = table.get(&ptr) else {
                continue;
            };
            if sig.is_proc != want_proc {
                continue;
            }
            if args.len() > sig.params.len() {
                continue;
            }
            if sig.params.iter().skip(args.len()).any(|p| !p.has_default) {
                continue;
            }
            cands.push((idx, sig.clone()));
        }
        if cands.len() > 1 {
            let mut fams = Vec::with_capacity(args.len());
            for a in args {
                fams.push(self.expr_family(a.actual?)?);
            }
            cands.retain(|(_, sig)| {
                fams.iter()
                    .enumerate()
                    .all(|(i, fam)| sig.params[i].family == *fam)
            });
        }
        if cands.len() == 1 { cands.pop() } else { None }
    }

    /// Emit `CallMethod`. `want_func` selects functions (value left on the stack).
    fn try_emit_method_call(
        &mut self,
        type_sym: Symbol,
        meth: Symbol,
        args: &[Assoc],
        obj: MethodObj,
        want_func: bool,
    ) -> bool {
        let Some((fn_idx, sig)) = self.resolve_method(type_sym, meth, args, !want_func) else {
            return false;
        };
        if sig.params.len() > u8::MAX as usize || sig.is_proc == want_func {
            return false;
        }
        let mut writeback: Vec<(u8, u16)> = Vec::new();
        for (i, p) in sig.params.iter().enumerate() {
            if i >= args.len() {
                break;
            }
            if !p.mode_out {
                continue;
            }
            let Some(actual) = args[i].actual else {
                return false;
            };
            let Expr::Name(s) = self.hir().expr(actual).kind else {
                return false;
            };
            let Some(&slot) = self.local_slots.get(&s) else {
                return false;
            };
            if self.slot_family.get(&slot).copied() != Some(p.family) {
                return false;
            }
            writeback.push((i as u8, slot));
        }
        let wm = self.pools.mark();
        let code_len = self.code.len();
        let mut ok = true;
        if sig.uses_arrs {
            self.emit(Instr::ArrMark);
        }
        for (i, a) in args.iter().enumerate() {
            let Some(actual) = a.actual else {
                ok = false;
                break;
            };
            let p = sig.params[i].clone();
            if self.compile_call_arg(&p, actual).is_none() {
                ok = false;
                break;
            }
        }
        if ok {
            for p in sig.params.iter().skip(args.len()) {
                let Some(v) = p.default_val else {
                    ok = false;
                    break;
                };
                self.emit_const(v);
            }
        }
        if ok {
            let idx = self.pools.method_calls.len() as u32;
            self.pools.method_calls.push(MethodCallDesc {
                fn_idx,
                n_args: sig.params.len() as u8,
                is_func: want_func,
                obj,
                writeback,
            });
            self.emit(Instr::CallMethod(idx));
            if sig.uses_arrs {
                self.emit(Instr::ArrRelease);
            }
        } else {
            self.code.truncate(code_len);
            self.pools.rollback(wm);
        }
        ok
    }

    /// `obj.method` / `obj.method(...)` when `obj` is a protected process variable.
    fn prot_selected_call(&self, expr: ExprId) -> Option<(Symbol, Symbol, Vec<Assoc>)> {
        match &self.hir().expr(expr).kind {
            Expr::Selected { prefix, field } => {
                let Expr::Name(obj) = self.hir().expr(*prefix).kind else {
                    return None;
                };
                self.method_target(obj)?;
                Some((obj, *field, Vec::new()))
            }
            Expr::IndexedOrCall { prefix, args } => {
                let Expr::Selected { prefix: obj_e, field } = self.hir().expr(*prefix).kind else {
                    return None;
                };
                let Expr::Name(obj) = self.hir().expr(obj_e).kind else {
                    return None;
                };
                self.method_target(obj)?;
                Some((obj, field, args.clone()))
            }
            _ => None,
        }
    }

    /// `sig.f` / `sig.f.g` on a record signal whose field is a scalar, enum, std_logic or
    /// (in port maps only, where signedness cannot matter) a <=64-bit logic vector.
    fn sig_field_desc(&self, e: ExprId) -> Option<SigFieldDesc> {
        fn walk<'l>(
            c: &Compiler<'l>,
            e: ExprId,
        ) -> Option<(SigId, usize, &'l ValueLayout)> {
            match &c.hir().expr(e).kind {
                Expr::Name(sym) => {
                    if c.local_slots.contains_key(sym) || c.interp_locals.contains(sym) {
                        return None;
                    }
                    let sid = c.design.resolve_signal(c.inst, *sym)?;
                    Some((sid, 0, &c.design.signal(sid).layout))
                }
                Expr::Selected { prefix, field } => {
                    let (sid, off, lay) = walk(c, *prefix)?;
                    let ValueLayout::Record { fields } = lay else {
                        return None;
                    };
                    let fname = c.design.interner.resolve(*field);
                    let mut o = off;
                    for (n, _, fl) in fields {
                        if n.eq_ignore_ascii_case(fname) {
                            return Some((sid, o, fl));
                        }
                        o += fl.byte_size();
                    }
                    None
                }
                _ => None,
            }
        }
        if !matches!(self.hir().expr(e).kind, Expr::Selected { .. }) {
            return None;
        }
        let (sig, off, lay) = walk(self, e)?;
        let (kind, len, left, dir_to) = match lay {
            ValueLayout::Logic9 => (0u8, 1usize, 0i16, false),
            ValueLayout::Enum { variants } => {
                let k = if variants.len() == 2
                    && variants[0].eq_ignore_ascii_case("false")
                    && variants[1].eq_ignore_ascii_case("true")
                {
                    1
                } else if crate::value::is_bit_enum(variants) {
                    2
                } else {
                    3
                };
                (k, 1, 0, false)
            }
            ValueLayout::Scalar { bits: 53, .. } => return None,
            ValueLayout::Scalar { bytes, .. } => (4, *bytes, 0, false),
            ValueLayout::Array { left, dir, elem, elem_bytes: 1, .. }
                if (self.port_ctx || self.sig_field_vec_expr.contains(&e))
                    && matches!(**elem, ValueLayout::Logic9) =>
            {
                let n = lay.byte_size();
                if !(1..=64).contains(&n) {
                    return None;
                }
                (5, n, *left as i16, *dir == Dir::To)
            }
            _ => return None,
        };
        Some(SigFieldDesc { sig, off: off as u32, len: len as u32, kind, left, dir_to, assign: 0 })
    }

    /// Protected type and runtime object for `obj.method`: a protected process variable,
    /// or a uniquely named protected `shared variable` not shadowed by anything local.
    fn method_target(&self, obj: Symbol) -> Option<(Symbol, MethodObj)> {
        if let Some(&ty) = self.prot_locals.get(&obj) {
            return Some((ty, MethodObj::ProcLocal(obj)));
        }
        if self.local_slots.contains_key(&obj)
            || self.interp_locals.contains(&obj)
            || self.vm_arr_slots.contains_key(&obj)
            || self.prot_scalar_field(obj)
            || self.prot_opaque_field(obj)
        {
            return None;
        }
        let mut it = self.design.shared_vars.iter().filter(|(v, _, _)| *v == obj);
        let (_, ty, _) = it.next()?;
        if it.next().is_some() {
            return None;
        }
        Some((*ty, MethodObj::Shared(obj)))
    }

    /// Plain `name` or `name(...)` call (sibling method inside a protected body).
    fn plain_named_call(&self, expr: ExprId) -> Option<(Symbol, Vec<Assoc>)> {
        match &self.hir().expr(expr).kind {
            Expr::Name(sym) => Some((*sym, Vec::new())),
            Expr::IndexedOrCall { prefix, args } => match self.hir().expr(*prefix).kind {
                Expr::Name(sym) => Some((sym, args.clone())),
                _ => None,
            },
            _ => None,
        }
    }

    /// Emit `CallProc` when every out/inout actual is a same-family VM local.
    fn try_emit_proc_call(&mut self, sym: Symbol, args: &[Assoc]) -> bool {
        let Some((fn_idx, sig)) = self.resolve_sub_call(sym, args, true) else {
            return false;
        };
        if sig.params.len() > u8::MAX as usize {
            return false;
        }
        let mut writeback: Vec<(u8, u16)> = Vec::new();
        for (i, p) in sig.params.iter().enumerate() {
            if i >= args.len() {
                break;
            }
            if !p.mode_out {
                continue;
            }
            let Some(actual) = args[i].actual else {
                return false;
            };
            let Expr::Name(s) = self.hir().expr(actual).kind else {
                return false;
            };
            let Some(&slot) = self.local_slots.get(&s) else {
                return false;
            };
            if self.slot_family.get(&slot).copied() != Some(p.family) {
                return false;
            }
            writeback.push((i as u8, slot));
        }
        let wm = self.pools.mark();
        let code_len = self.code.len();
        let mut ok = true;
        if sig.uses_arrs {
            self.emit(Instr::ArrMark);
        }
        for (i, a) in args.iter().enumerate() {
            let Some(actual) = a.actual else {
                ok = false;
                break;
            };
            let p = sig.params[i].clone();
            if self.compile_call_arg(&p, actual).is_none() {
                ok = false;
                break;
            }
        }
        if ok {
            for p in sig.params.iter().skip(args.len()) {
                let Some(v) = p.default_val else {
                    ok = false;
                    break;
                };
                self.emit_const(v);
            }
        }
        if ok {
            let idx = self.pools.proc_calls.len() as u32;
            self.pools.proc_calls.push(ProcCallDesc {
                fn_idx,
                n_args: sig.params.len() as u8,
                writeback,
            });
            self.emit(Instr::CallProc(idx));
            if sig.uses_arrs {
                self.emit(Instr::ArrRelease);
            }
        } else {
            self.code.truncate(code_len);
            self.pools.rollback(wm);
        }
        ok
    }

    /// Binary `write`/`read` on a file formal.
    /// `None` = not this shape (fall through). `Some(false)` = shape matched but ineligible.
    fn try_emit_file_io(&mut self, cname: &str, args: &[Assoc]) -> Option<bool> {
        if cname != "write" && cname != "read" {
            return None;
        }
        if args.len() != 2 || args[0].formal.is_some() || args[1].formal.is_some() {
            return None;
        }
        let (Some(a0), Some(a1)) = (args[0].actual, args[1].actual) else {
            return None;
        };
        let Expr::Name(f) = self.hir().expr(a0).kind else {
            return None;
        };
        if !self.file_formals.contains(&f) {
            return None;
        }
        if cname == "write" {
            if let Some(e) = self.character_val_arg(a1) {
                self.compile_expr(e)?;
                self.emit(Instr::CharVal);
            } else if let Expr::Name(c) = self.hir().expr(a1).kind
                && let Some(&slot) = self.local_slots.get(&c)
                && self.slot_family.get(&slot).copied() == Some(VmFamily::Char)
            {
                self.emit(Instr::LoadLocal(slot));
            } else {
                return Some(false);
            }
            let idx = self.intern_file_sym(f)?;
            self.emit(Instr::FileWriteChar(idx));
            return Some(true);
        }
        let Expr::Name(c) = self.hir().expr(a1).kind else {
            return Some(false);
        };
        let Some(&slot) = self.local_slots.get(&c) else {
            return Some(false);
        };
        if self.slot_family.get(&slot).copied() != Some(VmFamily::Char) {
            return Some(false);
        }
        let file = self.intern_file_sym(f)?;
        self.emit(Instr::FileReadChar { file, slot });
        Some(true)
    }

    /// `character'pos` of a character local: push its code. Other shapes return false.
    fn try_emit_character_pos(&mut self, prefix: ExprId, attr: Symbol, arg: ExprId) -> bool {
        if self.design.interner.resolve(attr) != "pos" {
            return false;
        }
        let Expr::Name(ts) = self.hir().expr(prefix).kind else {
            return false;
        };
        if self.design.interner.resolve(ts) != "character" {
            return false;
        }
        let Expr::Name(c) = self.hir().expr(arg).kind else {
            return false;
        };
        let Some(&slot) = self.local_slots.get(&c) else {
            return false;
        };
        if self.slot_family.get(&slot).copied() != Some(VmFamily::Char) {
            return false;
        }
        self.emit(Instr::LoadLocal(slot));
        true
    }

    /// Inner expression of `character'val(e)` (attribute or indexed-call shape).
    fn character_val_arg(&self, expr: ExprId) -> Option<ExprId> {
        match &self.hir().expr(expr).kind {
            Expr::Attr { prefix, attr, arg } => {
                let Expr::Name(ts) = self.hir().expr(*prefix).kind else {
                    return None;
                };
                if self.design.interner.resolve(ts) != "character"
                    || self.design.interner.resolve(*attr) != "val"
                {
                    return None;
                }
                *arg
            }
            Expr::IndexedOrCall { prefix, args }
                if args.len() == 1 && args[0].formal.is_none() =>
            {
                let Expr::Attr {
                    prefix: tp,
                    attr,
                    arg: None,
                } = self.hir().expr(*prefix).kind
                else {
                    return None;
                };
                let Expr::Name(ts) = self.hir().expr(tp).kind else {
                    return None;
                };
                if self.design.interner.resolve(ts) != "character"
                    || self.design.interner.resolve(attr) != "val"
                {
                    return None;
                }
                args[0].actual
            }
            _ => None,
        }
    }

    /// File actuals pass `Null`. The name must be this subprogram's matching file formal.
    fn emit_file_actual(&mut self, actual: ExprId, param: &ParamInfo) -> Option<()> {
        let Expr::Name(s) = self.hir().expr(actual).kind else {
            return None;
        };
        if param.file_name != Some(s) || !self.file_formals.contains(&s) {
            return None;
        }
        self.emit_const(VmVal::Null);
        Some(())
    }

    fn intern_arr_sym(&mut self, sym: Symbol) -> Option<u16> {
        if let Some(i) = self.pools.arr_syms.iter().position(|s| *s == sym) {
            return u16::try_from(i).ok();
        }
        let i = self.pools.arr_syms.len();
        let idx = u16::try_from(i).ok()?;
        self.pools.arr_syms.push(sym);
        Some(idx)
    }

    fn intern_file_sym(&mut self, sym: Symbol) -> Option<u16> {
        if let Some(i) = self.pools.file_syms.iter().position(|s| *s == sym) {
            return u16::try_from(i).ok();
        }
        let i = self.pools.file_syms.len();
        let idx = u16::try_from(i).ok()?;
        self.pools.file_syms.push(sym);
        Some(idx)
    }

    /// Static bounds of an integer-element array variable (`integer_vector` or a
    /// named array whose element type is `integer`/`natural`/`positive`).
    fn static_int_array_bounds(&self, subtype: &SubtypeInd) -> Option<(i64, bool, i64)> {
        let tm_sym = *subtype.type_mark.last()?;
        let tm = self.design.interner.resolve(tm_sym);
        let elem_ok = if tm == "integer_vector" {
            true
        } else if let Some((_, elem)) = self.design.array_elem_subtypes.get(&tm_sym) {
            elem.type_mark
                .last()
                .is_some_and(|s| {
                    matches!(
                        self.design.interner.resolve(*s),
                        "integer" | "natural" | "positive"
                    )
                })
        } else {
            false
        };
        if !elem_ok {
            return None;
        }
        let idx_ty = self.design.array_index_types.get(&tm_sym).copied();
        let r = if let Some(r) = subtype.index_constraints.first().and_then(|v| v.first()) {
            r
        } else {
            &self.design.array_type_bounds.get(&tm_sym)?.1
        };
        let RangeHir::Bounds { lhs, dir, rhs, .. } = r else {
            return None;
        };
        let left = self.eval_static_discrete_bound(*lhs, idx_ty)?;
        let right = self.eval_static_discrete_bound(*rhs, idx_ty)?;
        Some((left, *dir == Dir::To, right))
    }

    /// `integer_vector` or a named array type whose element is integer/natural/positive.
    fn is_int_array_type(&self, subtype: &SubtypeInd) -> bool {
        let Some(&tm_sym) = subtype.type_mark.last() else {
            return false;
        };
        if self.design.interner.resolve(tm_sym) == "integer_vector" {
            return true;
        }
        self.design
            .array_elem_subtypes
            .get(&tm_sym)
            .is_some_and(|(_, elem)| {
                elem.type_mark.last().is_some_and(|s| {
                    matches!(
                        self.design.interner.resolve(*s),
                        "integer" | "natural" | "positive"
                    )
                })
            })
    }

    /// Integer array type with no fixed bounds of its own (formal takes the actual's bounds).
    fn is_unconstrained_int_array(&self, subtype: &SubtypeInd) -> bool {
        subtype.range.is_none()
            && self.is_int_array_type(subtype)
            && subtype
                .type_mark
                .last()
                .is_some_and(|s| !self.design.array_type_bounds.contains_key(s))
    }

    /// Native-array expression forms; `None` = not a native-array expression.
    /// `real` literals, `real(x)` / `integer(real)` conversions and one-argument
    /// `ieee.math_real` functions inside compiled subprograms. `None` = not handled here.
    fn try_compile_real_expr(&mut self, expr_id: ExprId) -> Option<Option<()>> {
        match &self.hir().expr(expr_id).kind {
            Expr::RealLit(r) => {
                self.emit_const(VmVal::Real(r.to_bits()));
                Some(Some(()))
            }
            Expr::Name(sym) => {
                let v = self.builtin_math_const(*sym)?;
                self.emit_const(VmVal::Real(v.to_bits()));
                Some(Some(()))
            }
            Expr::IndexedOrCall { prefix, args } => {
                let Expr::Name(sym) = self.hir().expr(*prefix).kind else {
                    return None;
                };
                if args.len() != 1 || args[0].formal.is_some() || self.local_slots.contains_key(&sym)
                {
                    return None;
                }
                let a = args[0].actual?;
                let name = self.design.interner.resolve(sym);
                let user_sub = self
                    .design
                    .lookup_subprograms(self.inst, sym)
                    .iter()
                    .any(|(_, d)| matches!(d, Decl::Subprogram { body: Some(_), .. }));
                if user_sub {
                    return None;
                }
                if name == "real" {
                    return Some(self.compile_expr(a).map(|()| { self.emit(Instr::ToReal); }));
                }
                if matches!(name, "integer" | "natural" | "positive") && self.is_real_expr(a) {
                    return Some(self.compile_expr(a).map(|()| { self.emit(Instr::RealToInt); }));
                }
                if let Some(k) = real_fn_code(name)
                    && self.is_real_expr(a)
                {
                    return Some(self.compile_expr(a).map(|()| { self.emit(Instr::RealFn(k)); }));
                }
                None
            }
            _ => None,
        }
    }

    /// `ieee.math_real` constants the interpreter supplies as built-ins (same values as
    /// `EvalCtx`), when nothing local or user-declared shadows the name.
    fn builtin_math_const(&self, sym: Symbol) -> Option<f64> {
        use std::f64::consts as k;
        let v = match self.design.interner.resolve(sym) {
            "math_e" => k::E,
            "math_1_over_e" => 1.0 / k::E,
            "math_pi" => k::PI,
            "math_2_pi" => k::TAU,
            "math_1_over_pi" => k::FRAC_1_PI,
            "math_pi_over_2" => k::FRAC_PI_2,
            "math_pi_over_4" => k::FRAC_PI_4,
            "math_sqrt_2" => k::SQRT_2,
            "math_1_over_sqrt_2" => k::FRAC_1_SQRT_2,
            "math_log_of_2" => k::LN_2,
            "math_log_of_10" => k::LN_10,
            _ => return None,
        };
        if self.local_slots.contains_key(&sym)
            || self.prot_scalar_field(sym)
            || self.prot_opaque_field(sym)
            || self.design.resolve_const(self.inst, sym).is_some()
        {
            return None;
        }
        Some(v)
    }

    fn time_slot_of(&self, e: ExprId) -> Option<u16> {
        match &self.hir().expr(e).kind {
            Expr::Name(sym) => self
                .local_slots
                .get(sym)
                .copied()
                .filter(|s| self.time_slots.contains(s)),
            Expr::Paren(i) => self.time_slot_of(*i),
            _ => None,
        }
    }

    fn touches_time_slot(&self, e: ExprId) -> bool {
        match &self.hir().expr(e).kind {
            Expr::Name(_) => self.time_slot_of(e).is_some(),
            Expr::IndexedOrCall { prefix, .. }
            | Expr::Slice { prefix, .. }
            | Expr::Selected { prefix, .. }
            | Expr::Attr { prefix, .. } => self.touches_time_slot(*prefix),
            Expr::Paren(i) => self.touches_time_slot(*i),
            _ => false,
        }
    }

    /// The expression's base object (through indexing, slices, attributes and field
    /// selection) is an opaque by-reference formal, which only the interpreter may read.
    fn touches_opaque_slot(&self, e: ExprId) -> bool {
        match &self.hir().expr(e).kind {
            Expr::Name(sym) => self
                .local_slots
                .get(sym)
                .is_some_and(|s| self.slot_family.get(s) == Some(&VmFamily::Opaque)),
            Expr::IndexedOrCall { prefix, .. }
            | Expr::Slice { prefix, .. }
            | Expr::Selected { prefix, .. } => self.touches_opaque_slot(*prefix),
            Expr::Attr { prefix, .. } => self.touches_opaque_slot(*prefix),
            Expr::Paren(i) => self.touches_opaque_slot(*i),
            _ => false,
        }
    }

    /// Conservative static "this expression is `real`" check.
    fn is_real_expr(&self, e: ExprId) -> bool {
        match &self.hir().expr(e).kind {
            Expr::RealLit(_) => true,
            Expr::Paren(i) => self.is_real_expr(*i),
            Expr::Unary { op, rhs } => {
                matches!(op, UnaryOp::Plus | UnaryOp::Minus | UnaryOp::Abs) && self.is_real_expr(*rhs)
            }
            Expr::Binary { op, lhs, rhs } => {
                matches!(
                    op,
                    BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div
                ) && self.is_real_expr(*lhs)
                    && self.is_real_expr(*rhs)
            }
            Expr::Name(sym) => {
                if let Some(slot) = self.local_slots.get(sym) {
                    return self.slot_family.get(slot) == Some(&VmFamily::Real);
                }
                matches!(
                    self.design.resolve_const(self.inst, *sym),
                    Some(ConstVal::Real(_))
                ) || self.builtin_math_const(*sym).is_some()
            }
            Expr::IndexedOrCall { prefix, args } if args.len() == 1 => {
                let Expr::Name(sym) = self.hir().expr(*prefix).kind else {
                    return false;
                };
                let name = self.design.interner.resolve(sym);
                name == "real" || real_fn_code(name).is_some()
            }
            _ => false,
        }
    }

    fn try_compile_vm_arr_expr(&mut self, expr_id: ExprId) -> Option<Option<()>> {
        if self.vm_arr_slots.is_empty() {
            return None;
        }
        match &self.hir().expr(expr_id).kind {
            Expr::Name(sym) if self.vm_arr_slots.contains_key(sym) => Some(None),
            Expr::IndexedOrCall { prefix, args } => {
                let Expr::Name(sym) = self.hir().expr(*prefix).kind else {
                    return None;
                };
                let &slot = self.vm_arr_slots.get(&sym)?;
                if args.len() != 1 || args[0].formal.is_some() {
                    return Some(None);
                }
                let Some(a) = args[0].actual else {
                    return Some(None);
                };
                let Some(name) = self.intern_arr_sym(sym) else {
                    return Some(None);
                };
                let ity = self.idx_hint(a);
                if self.compile_expr(a).is_none() {
                    return Some(None);
                }
                self.emit(Instr::ArrLoad { slot, name, ity });
                Some(Some(()))
            }
            Expr::Attr { prefix, attr, arg } => {
                let Expr::Name(sym) = self.hir().expr(*prefix).kind else {
                    return None;
                };
                let &slot = self.vm_arr_slots.get(&sym)?;
                if arg.is_some() {
                    return Some(None);
                }
                let kind = match self.design.interner.resolve(*attr) {
                    "left" => 0,
                    "right" => 1,
                    "low" => 2,
                    "high" => 3,
                    "length" => 4,
                    _ => return Some(None),
                };
                self.emit(Instr::ArrAttr { slot, kind });
                Some(Some(()))
            }
            _ => None,
        }
    }

    /// `a'range` / `a'reverse_range` on a native array: `(slot, reverse)`.
    fn vm_arr_range(&self, expr: ExprId) -> Option<(u16, bool)> {
        let Expr::Attr { prefix, attr, arg: None } = &self.hir().expr(expr).kind else {
            return None;
        };
        let Expr::Name(sym) = self.hir().expr(*prefix).kind else {
            return None;
        };
        let &slot = self.vm_arr_slots.get(&sym)?;
        match self.design.interner.resolve(*attr) {
            "range" => Some((slot, false)),
            "reverse_range" => Some((slot, true)),
            _ => None,
        }
    }

    /// Actual for an `IntArr` formal: a native array (pass the handle), a `to` process
    /// integer-array local (copied), or a positional integer aggregate.
    fn emit_arr_actual(&mut self, actual: ExprId) -> Option<()> {
        match &self.hir().expr(actual).kind {
            Expr::Paren(inner) => {
                let inner = *inner;
                self.emit_arr_actual(inner)
            }
            Expr::Name(sym) => {
                let sym = *sym;
                if let Some(&slot) = self.vm_arr_slots.get(&sym) {
                    self.emit(Instr::LoadLocal(slot));
                    return Some(());
                }
                let &(_, dir_to, _, idx) = self.int_arrs.get(&sym)?;
                if !dir_to {
                    return None;
                }
                self.emit(Instr::ArrFromProcLocal(idx));
                Some(())
            }
            Expr::Aggregate(elems) => {
                let elems = elems.clone();
                if elems.is_empty() || elems.len() > u8::MAX as usize {
                    return None;
                }
                for e in &elems {
                    if !e.choices.is_empty() {
                        return None;
                    }
                    if !matches!(self.hir().expr(e.value).kind, Expr::IntLit(_))
                        && self.expr_family(e.value) != Some(VmFamily::Int)
                    {
                        return None;
                    }
                    self.compile_expr(e.value)?;
                }
                self.emit(Instr::ArrFromStack(elems.len() as u8));
                Some(())
            }
            _ => None,
        }
    }

    fn compile_call_arg(&mut self, p: &ParamInfo, actual: ExprId) -> Option<()> {
        match p.family {
            VmFamily::File => self.emit_file_actual(actual, p),
            VmFamily::IntArr => self.emit_arr_actual(actual),
            VmFamily::Opaque => None,
            _ => self.compile_expr(actual),
        }
    }

    fn record_int_arrs(&mut self, names: &[Symbol], subtype: &SubtypeInd) {
        let Some((left, dir_to, right)) = self.static_int_array_bounds(subtype) else {
            return;
        };
        for &n in names {
            let Some(idx) = self.intern_arr_sym(n) else {
                continue;
            };
            self.int_arrs.insert(n, (left, dir_to, right, idx));
        }
    }

    /// `a'range` / `a'reverse_range` when `a` is a recorded integer array.
    /// Returns `(start, step_up, end)` already reversed for `reverse_range`.
    fn int_arr_attr_range(&self, expr: ExprId) -> Option<(i64, bool, i64)> {
        let (prefix, attr, arg) = match &self.hir().expr(expr).kind {
            Expr::Attr { prefix, attr, arg } => (*prefix, *attr, *arg),
            _ => return None,
        };
        if arg.is_some() {
            return None;
        }
        let Expr::Name(sym) = self.hir().expr(prefix).kind else {
            return None;
        };
        let (left, dir_to, right, _) = *self.int_arrs.get(&sym)?;
        match self.design.interner.resolve(attr) {
            "range" => Some((left, dir_to, right)),
            "reverse_range" => Some((right, !dir_to, left)),
            _ => None,
        }
    }

    fn mark_interp_names(&mut self, names: &[Symbol]) -> bool {
        for &n in names {
            if shadows_outer(self.design, self.inst, n) {
                return false;
            }
        }
        for &n in names {
            self.interp_locals.insert(n);
        }
        true
    }

    fn emit_interp_stmt(&mut self, stmt: &SeqStmt) {
        let mut names = HashSet::new();
        collect_stmt_names(self.hir(), stmt, &mut names);
        let slots: Vec<(u16, Symbol)> = self
            .local_slots
            .iter()
            .filter(|&(&sym, _)| names.contains(&sym))
            .map(|(&sym, &slot)| (slot, sym))
            .collect();
        let idx = self.pools.interp_stmts.len() as u32;
        let sub_ctx = if self.compiling_subprog {
            Some((self.file_idx, self.inst))
        } else {
            None
        };
        self.pools.interp_stmts.push(InterpStmtDesc {
            stmt: stmt.clone(),
            slots,
            sub_ctx,
            expr: None,
        });
        self.emit(Instr::InterpStmt(idx));
    }

    /// A statement may run through `InterpStmt` when it cannot suspend and its
    /// `next`/`exit` stay inside a VM loop (so the interpreter returns `Done`).
    fn stmt_is_interp_safe(&self, stmt: &SeqStmt, loop_depth: usize) -> bool {
        match stmt {
            SeqStmt::Wait { .. }
            | SeqStmt::Return { .. }
            | SeqStmt::Force { .. }
            | SeqStmt::Release { .. } => false,
            SeqStmt::Next { label, .. } | SeqStmt::Exit { label, .. } => {
                label.is_none() && loop_depth > 0
            }
            SeqStmt::Call { expr, .. } => {
                let callee = match &self.hir().expr(*expr).kind {
                    Expr::Name(sym) => *sym,
                    Expr::Selected { field, .. } => *field,
                    Expr::IndexedOrCall { prefix, .. } => match self.hir().expr(*prefix).kind {
                        Expr::Name(s) | Expr::Selected { field: s, .. } => s,
                        _ => return false,
                    },
                    _ => return false,
                };
                let cname = self.design.interner.resolve(callee);
                // `stop`/`finish` end the run (`state.stopped`); they never suspend.
                if cname == "stop" || cname == "finish" {
                    return true;
                }
                if call_is_vm_safe(self.design, self.inst, self.hir(), *expr) {
                    return true;
                }
                protected_method_obj(self.hir(), *expr)
                    .is_some_and(|obj| self.interp_locals.contains(&obj))
            }
            SeqStmt::If {
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                self.stmts_interp_safe(then_stmts, loop_depth)
                    && elsifs
                        .iter()
                        .all(|(_, b)| self.stmts_interp_safe(b, loop_depth))
                    && self.stmts_interp_safe(else_stmts, loop_depth)
            }
            SeqStmt::Case { alts, .. } => alts
                .iter()
                .all(|(_, b)| self.stmts_interp_safe(b, loop_depth)),
            SeqStmt::Loop { body, .. } => self.stmts_interp_safe(body, loop_depth + 1),
            SeqStmt::VarAssign { .. }
            | SeqStmt::SigAssign { .. }
            | SeqStmt::Assert { .. }
            | SeqStmt::Report { .. }
            | SeqStmt::Null { .. } => true,
        }
    }

    /// Cold statement of a package subprogram the interpreter may run inside the VM frame:
    /// it cannot suspend or return, `next`/`exit` stay inside a VM loop, and it touches no
    /// vector or integer-array slot (those do not round-trip exactly).
    fn sub_cold_ok(&self, stmt: &SeqStmt, loop_depth: usize) -> bool {
        let mut names = HashSet::new();
        collect_stmt_names(self.hir(), stmt, &mut names);
        if names.iter().any(|n| {
            self.vm_arr_slots.contains_key(n)
                || self
                    .local_slots
                    .get(n)
                    .is_some_and(|s| self.local_vec_widths.contains_key(s))
        }) {
            return false;
        }
        self.sub_stmt_no_suspend(stmt, loop_depth)
    }

    fn sub_stmt_no_suspend(&self, stmt: &SeqStmt, loop_depth: usize) -> bool {
        match stmt {
            SeqStmt::Wait { .. }
            | SeqStmt::Return { .. }
            | SeqStmt::Force { .. }
            | SeqStmt::Release { .. } => false,
            SeqStmt::Next { label, .. } | SeqStmt::Exit { label, .. } => {
                label.is_none() && loop_depth > 0
            }
            SeqStmt::Call { expr, .. } => {
                if protected_method_obj(self.hir(), *expr).is_some() {
                    // Protected methods cannot contain `wait`.
                    return true;
                }
                if call_is_vm_safe(self.design, self.inst, self.hir(), *expr) {
                    return true;
                }
                let callee = match &self.hir().expr(*expr).kind {
                    Expr::Name(s) => Some(*s),
                    Expr::IndexedOrCall { prefix, .. } => match self.hir().expr(*prefix).kind {
                        Expr::Name(s) => Some(s),
                        _ => None,
                    },
                    _ => None,
                };
                callee.is_some_and(|s| procs_never_wait(self, s, 4))
            }
            SeqStmt::If {
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                then_stmts.iter().all(|s| self.sub_stmt_no_suspend(s, loop_depth))
                    && elsifs
                        .iter()
                        .all(|(_, b)| b.iter().all(|s| self.sub_stmt_no_suspend(s, loop_depth)))
                    && else_stmts.iter().all(|s| self.sub_stmt_no_suspend(s, loop_depth))
            }
            SeqStmt::Case { alts, .. } => alts
                .iter()
                .all(|(_, b)| b.iter().all(|s| self.sub_stmt_no_suspend(s, loop_depth))),
            SeqStmt::Loop { body, .. } => {
                body.iter().all(|s| self.sub_stmt_no_suspend(s, loop_depth + 1))
            }
            SeqStmt::VarAssign { .. }
            | SeqStmt::SigAssign { .. }
            | SeqStmt::Assert { .. }
            | SeqStmt::Report { .. }
            | SeqStmt::Null { .. } => true,
        }
    }

    /// A procedure call statement the interpreter may run (and suspend in) for a compiled
    /// wait-driven process. Vector slots are excluded: syncing them back through
    /// `simval_to_vmval_opt` would turn 'Z'/'U'/... into 'X'.
    fn interp_call_wait_ok(&self, stmt: &SeqStmt) -> bool {
        let SeqStmt::Call { .. } = stmt else {
            return false;
        };
        let mut names = HashSet::new();
        collect_stmt_names(self.hir(), stmt, &mut names);
        if names.iter().any(|n| self.vm_arr_slots.contains_key(n)) {
            return false;
        }
        let has_vec = names.iter().any(|n| {
            self.local_slots
                .get(n)
                .is_some_and(|s| self.local_vec_widths.contains_key(s))
        });
        if !has_vec {
            return true;
        }
        // W6-4b: vector actuals sync exactly since W6-2, but the call can leave
        // U/Z/W/L/H/- in the slot. Only the 9-state lift compile allows it, and it
        // marks the result so every instruction must pass `instr_is_l9_exact_wait`.
        if L9_LIFT.with(|f| f.get()) {
            L9_LIFTED_ANY.with(|f| f.set(true));
            return true;
        }
        false
    }

    fn stmts_interp_safe(&self, stmts: &[SeqStmt], loop_depth: usize) -> bool {
        stmts
            .iter()
            .all(|s| self.stmt_is_interp_safe(s, loop_depth))
    }

    fn compile_branch_stmts(&mut self, stmts: &[SeqStmt]) -> Option<()> {
        let saved = std::mem::replace(&mut self.cold_ok, true);
        let r = self.compile_seq_stmts(stmts);
        self.cold_ok = saved;
        r
    }

    fn compile_seq_stmts(&mut self, stmts: &[SeqStmt]) -> Option<()> {
        let wait_calls = self.allow_wait && !self.compiling_subprog;
        let sub_cold = self.cold_ok && self.compiling_subprog && self.prot_scope.is_none();
        if !self.hybrid() && !wait_calls && !sub_cold {
            for s in stmts {
                if self.compile_seq_stmt(s).is_none() {
                    vm_why(self.design, s);
                    return None;
                }
            }
            return Some(());
        }
        for s in stmts {
            let code_len = self.code.len();
            let wm = self.pools.mark();
            let slots = self.local_slots.clone();
            let widths = self.local_vec_widths.clone();
            let unsigned = self.unsigned_locals.clone();
            let n_locals = self.n_locals;
            let saved_loop_len = self.loop_stack.len();
            let loop_lens: Vec<(usize, usize)> = self
                .loop_stack
                .iter()
                .map(|(n, e)| (n.len(), e.len()))
                .collect();
            if self.compile_seq_stmt(s).is_none() {
                self.code.truncate(code_len);
                self.pools.rollback(wm);
                self.local_slots = slots;
                self.local_vec_widths = widths;
                self.unsigned_locals = unsigned;
                self.n_locals = n_locals;
                self.loop_stack.truncate(saved_loop_len);
                for (i, (nl, el)) in loop_lens.into_iter().enumerate() {
                    self.loop_stack[i].0.truncate(nl);
                    self.loop_stack[i].1.truncate(el);
                }
                if self.hybrid() && self.stmt_is_interp_safe(s, self.loop_stack.len()) {
                    self.emit_interp_stmt(s);
                } else if sub_cold && self.sub_cold_ok(s, self.loop_stack.len()) {
                    self.emit_interp_stmt(s);
                    if let Some(Instr::InterpStmt(i)) = self.code.last().copied() {
                        *self.code.last_mut()? = Instr::SubInterpStmt(i);
                    }
                } else if wait_calls && self.interp_call_wait_ok(s) {
                    self.emit_interp_stmt(s);
                    if let Some(Instr::InterpStmt(i)) = self.code.last().copied() {
                        *self.code.last_mut()? = Instr::InterpCallWait(i);
                    }
                } else {
                    vm_why(self.design, s);
                    return None;
                }
            }
        }
        Some(())
    }

    fn compile_seq_stmt(&mut self, stmt: &SeqStmt) -> Option<()> {
        match stmt {
            SeqStmt::Null { .. } => Some(()),
            SeqStmt::Return { expr: Some(e), .. } => {
                self.compile_expr(*e)?;
                self.emit(Instr::ReturnVal);
                Some(())
            }
            SeqStmt::Return { expr: None, .. } => {
                self.emit(Instr::ReturnVoid);
                Some(())
            }
            SeqStmt::VarAssign {
                target,
                value,
                cond_else,
                span,
            } => {
                if !cond_else.is_empty() {
                    return None;
                }
                self.emit_cov_stmt(*span);
                let vspan = self.hir().expr(*value).span;
                self.span_marks.push((self.code.len() as u32, vspan));
                match &self.hir().expr(*target).kind {
                    Expr::Name(sym) => {
                        let sym = *sym;
                        if let Some(&slot) = self.local_slots.get(&sym) {
                            if self.time_slots.contains(&slot) {
                                if let Some(src) = self.time_slot_of(*value) {
                                    self.emit(Instr::LoadLocal(src));
                                } else {
                                    let fs = self.eval_static_time_fs(*value)?;
                                    self.emit_const(VmVal::Int(i64::try_from(fs).ok()?));
                                }
                                self.emit(Instr::StoreLocal(slot));
                                return Some(());
                            }
                            if matches!(
                                self.slot_family.get(&slot),
                                Some(
                                    VmFamily::Char
                                        | VmFamily::File
                                        | VmFamily::IntArr
                                        | VmFamily::Opaque
                                )
                            ) {
                                return None;
                            }
                            self.compile_scalar_ctx_expr(*value)?;
                            self.emit(Instr::StoreLocal(slot));
                            return Some(());
                        }
                        if let Some(&(_, _, _, arr_idx)) = self.int_arrs.get(&sym) {
                            let fill = others_only_aggregate(self.hir(), *value)?;
                            self.compile_expr(fill)?;
                            self.emit(Instr::FillIntArr(arr_idx));
                            return Some(());
                        }
                        if self.prot_scalar_field(sym) {
                            let idx = self.intern_prot_field(sym)?;
                            self.compile_expr(*value)?;
                            self.emit(Instr::StoreField(idx));
                            return Some(());
                        }
                        None
                    }
                    Expr::IndexedOrCall { prefix, args } if args.len() == 1 => {
                        let Expr::Name(sym) = self.hir().expr(*prefix).kind else {
                            return None;
                        };
                        if let Some(&slot) = self.vm_arr_slots.get(&sym) {
                            let name = self.intern_arr_sym(sym)?;
                            let ity = self.idx_hint(args[0].actual?);
                            self.compile_index_expr(sym, args[0].actual?)?;
                            self.compile_expr(*value)?;
                            self.emit(Instr::ArrStore { slot, name, ity });
                            return Some(());
                        }
                        if let Some(&(_, _, _, arr_idx)) = self.int_arrs.get(&sym) {
                            let ity = self.idx_hint(args[0].actual?);
                            self.compile_index_expr(sym, args[0].actual?)?;
                            self.compile_expr(*value)?;
                            self.emit(Instr::StoreIntArrElem { arr: arr_idx, ity });
                            return Some(());
                        }
                        let &slot = self.local_slots.get(&sym)?;
                        let ity = self.idx_hint(args[0].actual?);
                        self.compile_index_expr(sym, args[0].actual?)?;
                        self.compile_expr(*value)?;
                        self.emit(Instr::StoreLocalIdx { slot, ity });
                        Some(())
                    }
                    // (a) static slice target on a Vec64 local (subprogram or process).
                    Expr::Slice {
                        prefix,
                        range: RangeHir::Bounds { lhs, dir, rhs, .. },
                    } => {
                        let Expr::Name(sym) = self.hir().expr(*prefix).kind else {
                            return None;
                        };
                        let &slot = self.local_slots.get(&sym)?;
                        if !self.local_vec_widths.contains_key(&slot)
                            || self.slot_family.contains_key(&slot)
                        {
                            return None;
                        }
                        let l = self.eval_static_int(*lhs)?;
                        let r = self.eval_static_int(*rhs)?;
                        let (dir_to, lhs_e, rhs_e) = (*dir == Dir::To, l as i16, r as i16);
                        self.emit(Instr::LoadLocal(slot));
                        self.compile_expr(*value)?;
                        self.emit(Instr::InsertSliceConst {
                            left: lhs_e,
                            dir_to,
                            right: rhs_e,
                        });
                        self.emit(Instr::StoreLocal(slot));
                        Some(())
                    }
                    _ => None,
                }
            }
            SeqStmt::SigAssign {
                target,
                waveforms,
                span,
            } => {
                self.emit_cov_stmt(*span);
                self.compile_sig_assign(*target, waveforms, *span)
            }
            SeqStmt::If {
                cond,
                then_stmts,
                elsifs,
                else_stmts,
                span,
            } => {
                use crate::coverage::BranchKind;
                self.emit_cov_stmt(*span);
                let cond_span = self.hir().expr(*cond).span;
                let true_span = if cond_span != Span::DUMMY {
                    cond_span
                } else {
                    *span
                };
                let mut end_jumps = Vec::new();
                let mut jf = if let Some((sig, rising)) = self.match_edge_expr(*cond) {
                    if rising {
                        self.emit(Instr::RisingEdgeJumpIfFalse { sig, target: 0 })
                    } else {
                        self.emit(Instr::FallingEdgeJumpIfFalse { sig, target: 0 })
                    }
                } else {
                    self.compile_scalar_ctx_expr(*cond)?;
                    self.emit(Instr::JumpIfFalse(0))
                };
                self.emit_cov_branch(true_span, BranchKind::IfTrue);
                self.compile_branch_stmts(then_stmts)?;
                if !elsifs.is_empty() || !else_stmts.is_empty() || self.cov.is_some() {
                    end_jumps.push(self.emit(Instr::Jump(0)));
                }
                for (ec, eb) in elsifs {
                    let here = self.code.len();
                    self.patch_jump(jf, here);
                    self.compile_scalar_ctx_expr(*ec)?;
                    jf = self.emit(Instr::JumpIfFalse(0));
                    let ec_span = self.hir().expr(*ec).span;
                    let bspan = if ec_span != Span::DUMMY { ec_span } else { *span };
                    self.emit_cov_branch(bspan, BranchKind::Elsif);
                    self.compile_branch_stmts(eb)?;
                    end_jumps.push(self.emit(Instr::Jump(0)));
                }
                let else_pc = self.code.len();
                self.patch_jump(jf, else_pc);
                if !else_stmts.is_empty() {
                    let es = seq_stmt_span(&else_stmts[0]);
                    let bspan = if es != Span::DUMMY { es } else { *span };
                    self.emit_cov_branch(bspan, BranchKind::Else);
                    self.compile_branch_stmts(else_stmts)?;
                } else {
                    self.emit_cov_branch(true_span, BranchKind::IfFalse);
                }
                let end_pc = self.code.len();
                for j in end_jumps {
                    self.patch_jump(j, end_pc);
                }
                Some(())
            }
            SeqStmt::Case {
                selector,
                alts,
                matching,
                span,
            } => {
                if *matching {
                    return None;
                }
                use crate::coverage::BranchKind;
                self.emit_cov_stmt(*span);
                // A string-literal choice means an array selector: not a VM scalar.
                let scalar_sel = alts.iter().all(|(cs, _)| {
                    cs.iter().all(|c| match c {
                        Choice::Expr(e) => !matches!(
                            self.hir().expr(*e).kind,
                            Expr::StringLit(_) | Expr::BitStringLit(_)
                        ),
                        _ => true,
                    })
                });
                if scalar_sel {
                    self.compile_scalar_ctx_expr(*selector)?;
                } else {
                    self.compile_expr(*selector)?;
                }
                // Try O(1) dense JumpTable when >= 4 arms and all choices fit a <= 256-entry table!
                if self.cov.is_none()
                    && alts.len() >= 4
                    && self.pools.jump_tables.len() < u16::MAX as usize
                {
                    let saved_code = self.code.len();
                    let saved_wm = self.pools.mark();
                    if let Some(table_ok) = self.try_compile_case_jump_table(alts) {
                        return Some(table_ok);
                    }
                    self.code.truncate(saved_code);
                    self.pools.rollback(saved_wm);
                }
                let mut end_jumps = Vec::new();
                for (choices, body) in alts {
                    let alt_span = body
                        .first()
                        .map(seq_stmt_span)
                        .filter(|s| *s != Span::DUMMY)
                        .unwrap_or(*span);
                    if choices.iter().any(|c| matches!(c, Choice::Others)) {
                        self.emit(Instr::Pop);
                        self.emit_cov_branch(alt_span, BranchKind::CaseAlt);
                        self.compile_seq_stmts(body)?;
                        end_jumps.push(self.emit(Instr::Jump(0)));
                        continue;
                    }
                    let mut body_jumps = Vec::new();
                    for ch in choices {
                        let Choice::Expr(ce) = ch else {
                            return None;
                        };
                        let cval = self.eval_choice_const(*ce)?;
                        self.emit_case_eq_const(cval);
                        body_jumps.push(self.emit(Instr::JumpIfTrue(0)));
                    }
                    let skip_body = self.emit(Instr::Jump(0));
                    let body_pc = self.code.len();
                    for bj in body_jumps {
                        self.patch_jump(bj, body_pc);
                    }
                    self.emit(Instr::Pop);
                    self.emit_cov_branch(alt_span, BranchKind::CaseAlt);
                    self.compile_seq_stmts(body)?;
                    end_jumps.push(self.emit(Instr::Jump(0)));
                    let next_pc = self.code.len();
                    self.patch_jump(skip_body, next_pc);
                }
                self.emit(Instr::Pop);
                let end_pc = self.code.len();
                for j in end_jumps {
                    self.patch_jump(j, end_pc);
                }
                Some(())
            }
            SeqStmt::Loop {
                kind: LoopKind::For { var, range },
                body,
                ..
            } => {
                let (start_e, step_up, end_e) = match range {
                    RangeHir::Bounds { lhs, dir, rhs, .. } => {
                        (Some(*lhs), *dir == Dir::To, Some(*rhs))
                    }
                    RangeHir::Attr { expr, .. } if self.vm_arr_range(*expr).is_some() => {
                        let (slot, reverse) = self.vm_arr_range(*expr)?;
                        let (first, last) = if reverse { (1, 0) } else { (0, 1) };
                        let var_slot = self.alloc_for_var(*var)?;
                        self.slot_family.insert(var_slot, VmFamily::Int);
                        self.loop_var_ranges.remove(&var_slot);
                        let end_slot = self.alloc_slot(None);
                        self.emit(Instr::ArrAttr { slot, kind: first });
                        self.emit(Instr::StoreLocal(var_slot));
                        self.emit(Instr::ArrAttr { slot, kind: last });
                        self.emit(Instr::StoreLocal(end_slot));
                        let dir_to = !reverse;
                        let init_chk = self.emit(Instr::ForInitCheck {
                            slot: var_slot,
                            end_slot,
                            step_up: dir_to,
                            exit_pc: 0,
                        });
                        let loop_start = self.code.len();
                        self.loop_stack.push((Vec::new(), Vec::new()));
                        self.compile_for_body(*var, body)?;
                        let (next_patches, exit_patches) = self.loop_stack.pop().unwrap();
                        let step_pc = self.code.len();
                        for np in next_patches {
                            self.patch_jump(np, step_pc);
                        }
                        let step_chk = self.emit(Instr::ForStepOrJump {
                            slot: var_slot,
                            end_slot,
                            step_up: dir_to,
                            exit_pc: 0,
                        });
                        self.emit(Instr::Jump(loop_start as u32));
                        let exit_pc = self.code.len();
                        self.patch_jump(init_chk, exit_pc);
                        self.patch_jump(step_chk, exit_pc);
                        for ep in exit_patches {
                            self.patch_jump(ep, exit_pc);
                        }
                        return Some(());
                    }
                    RangeHir::Attr { expr, .. } => {
                        let (left, dir_to, right) = self.int_arr_attr_range(*expr)?;
                        self.emit_const(VmVal::Int(left));
                        let var_slot = self.alloc_for_var(*var)?;
                        self.loop_var_ranges.insert(var_slot, (left.min(right), left.max(right)));
                        self.slot_family.insert(var_slot, VmFamily::Int);
                        let end_slot = self.alloc_slot(None);
                        self.emit(Instr::StoreLocal(var_slot));
                        self.emit_const(VmVal::Int(right));
                        self.emit(Instr::StoreLocal(end_slot));
                        let init_chk = self.emit(Instr::ForInitCheck {
                            slot: var_slot,
                            end_slot,
                            step_up: dir_to,
                            exit_pc: 0,
                        });
                        let loop_start = self.code.len();
                        self.loop_stack.push((Vec::new(), Vec::new()));
                        self.compile_for_body(*var, body)?;
                        let (next_patches, exit_patches) = self.loop_stack.pop().unwrap();
                        let step_pc = self.code.len();
                        for np in next_patches {
                            self.patch_jump(np, step_pc);
                        }
                        let step_chk = self.emit(Instr::ForStepOrJump {
                            slot: var_slot,
                            end_slot,
                            step_up: dir_to,
                            exit_pc: 0,
                        });
                        self.emit(Instr::Jump(loop_start as u32));
                        let exit_pc = self.code.len();
                        self.patch_jump(init_chk, exit_pc);
                        self.patch_jump(step_chk, exit_pc);
                        for ep in exit_patches {
                            self.patch_jump(ep, exit_pc);
                        }
                        return Some(());
                    }
                    _ => return None,
                };
                let var_slot = self.alloc_for_var(*var)?;
                self.slot_family.insert(var_slot, VmFamily::Int);
                match (
                    start_e.and_then(|s| self.eval_static_int(s)),
                    end_e.and_then(|s| self.eval_static_int(s)),
                ) {
                    (Some(a), Some(b)) => {
                        self.loop_var_ranges.insert(var_slot, (a.min(b), a.max(b)));
                    }
                    _ => {
                        self.loop_var_ranges.remove(&var_slot);
                    }
                }
                let end_slot = self.alloc_slot(None);
                self.compile_expr(start_e?)?;
                self.emit(Instr::StoreLocal(var_slot));
                self.compile_expr(end_e?)?;
                self.emit(Instr::StoreLocal(end_slot));
                let init_chk = self.emit(Instr::ForInitCheck {
                    slot: var_slot,
                    end_slot,
                    step_up,
                    exit_pc: 0,
                });
                let loop_start = self.code.len();
                self.loop_stack.push((Vec::new(), Vec::new()));
                self.compile_for_body(*var, body)?;
                let (next_patches, exit_patches) = self.loop_stack.pop().unwrap();
                let step_pc = self.code.len();
                for np in next_patches {
                    self.patch_jump(np, step_pc);
                }
                let step_chk = self.emit(Instr::ForStepOrJump {
                    slot: var_slot,
                    end_slot,
                    step_up,
                    exit_pc: 0,
                });
                self.emit(Instr::Jump(loop_start as u32));
                let exit_pc = self.code.len();
                self.patch_jump(init_chk, exit_pc);
                self.patch_jump(step_chk, exit_pc);
                for ep in exit_patches {
                    self.patch_jump(ep, exit_pc);
                }
                Some(())
            }
            SeqStmt::Loop {
                kind: LoopKind::While(cond),
                body,
                ..
            } => {
                let loop_start = self.code.len();
                self.compile_scalar_ctx_expr(*cond)?;
                let exit_chk = self.emit(Instr::JumpIfFalse(0));
                self.loop_stack.push((Vec::new(), Vec::new()));
                self.compile_seq_stmts(body)?;
                let (next_patches, exit_patches) = self.loop_stack.pop().unwrap();
                for np in next_patches {
                    self.patch_jump(np, loop_start);
                }
                self.emit(Instr::Jump(loop_start as u32));
                let exit_pc = self.code.len();
                self.patch_jump(exit_chk, exit_pc);
                for ep in exit_patches {
                    self.patch_jump(ep, exit_pc);
                }
                Some(())
            }
            SeqStmt::Loop {
                kind: LoopKind::Infinite,
                body,
                ..
            } => {
                let loop_start = self.code.len();
                self.loop_stack.push((Vec::new(), Vec::new()));
                self.compile_seq_stmts(body)?;
                let (next_patches, exit_patches) = self.loop_stack.pop().unwrap();
                for np in next_patches {
                    self.patch_jump(np, loop_start);
                }
                self.emit(Instr::Jump(loop_start as u32));
                let exit_pc = self.code.len();
                for ep in exit_patches {
                    self.patch_jump(ep, exit_pc);
                }
                Some(())
            }
            SeqStmt::Exit { label, when, .. } => {
                if label.is_some() || self.loop_stack.is_empty() {
                    return None;
                }
                let j = if let Some(w) = when {
                    self.compile_scalar_ctx_expr(*w)?;
                    self.emit(Instr::JumpIfTrue(0))
                } else {
                    self.emit(Instr::Jump(0))
                };
                self.loop_stack.last_mut().unwrap().1.push(j);
                Some(())
            }
            SeqStmt::Next { label, when, .. } => {
                if label.is_some() || self.loop_stack.is_empty() {
                    return None;
                }
                let j = if let Some(w) = when {
                    self.compile_scalar_ctx_expr(*w)?;
                    self.emit(Instr::JumpIfTrue(0))
                } else {
                    self.emit(Instr::Jump(0))
                };
                self.loop_stack.last_mut().unwrap().0.push(j);
                Some(())
            }
            SeqStmt::Wait {
                on,
                until,
                for_expr,
                ..
            } => {
                if !self.allow_wait {
                    return None;
                }
                if on.is_empty() && until.is_none() && for_expr.is_none() {
                    self.emit(Instr::WaitForever);
                    return Some(());
                }
                if !on.is_empty() && until.is_none() && for_expr.is_none() {
                    // `wait on s1, s2;` over whole signal names.
                    let mut set = Vec::new();
                    for &e in on {
                        let sid = wait_on_scalar_sig(self.design, self.inst, self.hir(), e)?;
                        if !set.contains(&sid) {
                            set.push(sid);
                        }
                    }
                    let idx = self.pools.wait_sets.len() as u32;
                    self.pools.wait_sets.push(set);
                    self.emit(Instr::WaitOnSigs(idx));
                    return Some(());
                }
                if on.is_empty() && until.is_none()
                    && let Some(fe) = for_expr {
                        if let Some(ts) = self.time_slot_of(*fe) {
                            self.emit(Instr::LoadLocal(ts));
                            self.emit(Instr::WaitForDyn);
                            return Some(());
                        }
                        let dur = self.eval_static_time_fs(*fe)?;
                        self.emit_wait_for(dur);
                        return Some(());
                    }
                if on.is_empty() && for_expr.is_none()
                    && let Some(ue) = until
                        && let Some((sig, rising)) = self.match_edge_expr(*ue) {
                            self.emit(Instr::WaitOnEdge { sig, rising });
                            return Some(());
                        }
                None
            }
            SeqStmt::Report { msg, severity, .. } => {
                if self.hybrid() {
                    return None;
                }
                // ReportEval evaluates in the process scope, which cannot see a compiled
                // subprogram's frame: only literal messages are safe there.
                if self.compiling_subprog
                    && (!matches!(self.hir().expr(*msg).kind, Expr::StringLit(_))
                        || severity.is_some_and(|se| {
                            !matches!(self.hir().expr(se).kind, Expr::Name(_))
                        }))
                {
                    return None;
                }
                self.emit_report_eval(*msg, *severity);
                Some(())
            }
            SeqStmt::Assert {
                cond,
                report,
                severity,
                ..
            } => {
                let msg = match report {
                    None => "Assertion violation".to_owned(),
                    Some(re) => match &self.hir().expr(*re).kind {
                        Expr::StringLit(s) => s.clone(),
                        _ => return None,
                    },
                };
                let sev: u8 = match severity {
                    Some(se) => match self.hir().expr(*se).kind {
                        Expr::Name(sym) => {
                            let n = self.design.interner.resolve(sym);
                            if n.eq_ignore_ascii_case("note") {
                                0
                            } else if n.eq_ignore_ascii_case("warning") {
                                1
                            } else if n.eq_ignore_ascii_case("error") {
                                2
                            } else if n.eq_ignore_ascii_case("failure") {
                                3
                            } else {
                                return None;
                            }
                        }
                        _ => return None,
                    },
                    None => 2,
                };
                self.compile_expr(*cond)?;
                let msg_idx = self.intern_string(msg)?;
                self.emit(Instr::AssertMsg { msg_idx, sev });
                Some(())
            }
            SeqStmt::Call { expr, .. } => {
                // Compile `std.env.stop` / `std.env.finish` directly to `Instr::StopSim`!
                let (callee, args_opt) = match &self.hir().expr(*expr).kind {
                    Expr::Name(sym) => (*sym, None),
                    Expr::Selected { field, .. } => (*field, None),
                    Expr::IndexedOrCall { prefix, args } => {
                        let c = match self.hir().expr(*prefix).kind {
                            Expr::Name(s) | Expr::Selected { field: s, .. } => s,
                            _ => return None,
                        };
                        (c, Some(args.as_slice()))
                    }
                    _ => return None,
                };
                let cname = self.design.interner.resolve(callee);
                if cname == "stop" || cname == "finish" {
                    let code = args_opt
                        .and_then(|a| a.first())
                        .and_then(|a| a.actual)
                        .and_then(|e| self.eval_static_int(e))
                        .unwrap_or(0) as i32;
                    self.emit(Instr::StopSim(code));
                    return Some(());
                }
                let no_args: [Assoc; 0] = [];
                let call_args = args_opt.unwrap_or(&no_args);
                if let Some(emitted) = self.try_emit_file_io(cname, call_args) {
                    return if emitted { Some(()) } else { None };
                }
                if self.try_emit_proc_call(callee, call_args) {
                    return Some(());
                }
                if let Some((obj, meth, margs)) = self.prot_selected_call(*expr)
                    && let Some((ty, mobj)) = self.method_target(obj)
                    && self.try_emit_method_call(ty, meth, &margs, mobj, false)
                {
                    return Some(());
                }
                if let Some(ty) = self.prot_scope.as_ref().map(|p| p.0)
                    && let Some((meth, margs)) = self.plain_named_call(*expr)
                    && self.try_emit_method_call(ty, meth, &margs, MethodObj::Current, false)
                {
                    return Some(());
                }
                // A compiled frame has no interpreter activation. Leave the
                // subprogram uncompiled so the caller uses `CallInterpProc`.
                if self.compiling_subprog {
                    return None;
                }
                if self.hybrid() {
                    return None;
                }
                if call_is_vm_safe(self.design, self.inst, self.hir(), *expr) {
                    self.emit(Instr::CallInterpProc(*expr));
                    return Some(());
                }
                None
            }
            _ => None,
        }
    }

    fn try_compile_case_jump_table(
        &mut self,
        alts: &[(Vec<Choice>, Vec<SeqStmt>)],
    ) -> Option<()> {
        // Validate every non-`others` choice evaluates to a static integer/enum/small-vector key
        let mut arm_keys: Vec<Option<Vec<i64>>> = Vec::with_capacity(alts.len());
        let mut min_k = i64::MAX;
        let mut max_k = i64::MIN;
        for (choices, _) in alts {
            if choices.iter().any(|c| matches!(c, Choice::Others)) {
                arm_keys.push(None);
                continue;
            }
            let mut keys = Vec::new();
            for ch in choices {
                let Choice::Expr(ce) = ch else {
                    return None;
                };
                let cv = self.eval_choice_const(*ce)?;
                let k = cv.to_int()?;
                min_k = min_k.min(k);
                max_k = max_k.max(k);
                keys.push(k);
            }
            arm_keys.push(Some(keys));
        }
        if min_k > max_k || (max_k - min_k) > 255 {
            return None;
        }
        let span = (max_k - min_k + 1) as usize;
        let table_idx = self.pools.jump_tables.len() as u16;
        self.pools.jump_tables.push(JumpTable {
            min_val: min_k,
            targets: vec![0u32; span],
            default_pc: 0,
        });
        self.emit(Instr::JumpTable(table_idx));

        let mut end_jumps = Vec::with_capacity(alts.len());
        let mut default_pc: Option<u32> = None;
        let mut arm_pcs = Vec::with_capacity(alts.len());
        for (i, (_, body)) in alts.iter().enumerate() {
            let bpc = self.code.len() as u32;
            arm_pcs.push(bpc);
            if arm_keys[i].is_none() {
                default_pc = Some(bpc);
            }
            self.compile_seq_stmts(body)?;
            end_jumps.push(self.emit(Instr::Jump(0)));
        }
        let end_pc = self.code.len() as u32;
        for j in end_jumps {
            self.patch_jump(j, end_pc as usize);
        }
        let def = default_pc.unwrap_or(end_pc);
        let jt = &mut self.pools.jump_tables[table_idx as usize];
        jt.default_pc = def;
        jt.targets.fill(def);
        for (i, keys_opt) in arm_keys.into_iter().enumerate() {
            if let Some(keys) = keys_opt {
                for k in keys {
                    jt.targets[(k - min_k) as usize] = arm_pcs[i];
                }
            }
        }
        Some(())
    }

    fn eval_choice_const(&self, expr_id: ExprId) -> Option<VmVal> {
        match &self.hir().expr(expr_id).kind {
            Expr::IntLit(n) => Some(VmVal::Int(*n)),
            Expr::CharLit(c) => vm_char_lit(*c).map(VmVal::Logic),
            Expr::StringLit(s) => VmVal::from_bin_str(s),
            Expr::BitStringLit(s) => simval_to_vmval(&parse_bit_string_literal(s)),
            Expr::Name(sym) => {
                if let Some((idx, _)) = self.design.resolve_enum(self.inst, *sym) {
                    return Some(VmVal::Enum(*idx as u32));
                }
                if let Some(cv) = self.design.resolve_const(self.inst, *sym) {
                    return const_to_vmval(cv);
                }
                None
            }
            _ => None,
        }
    }

    fn compile_sig_assign(
        &mut self,
        target: ExprId,
        waveforms: &[CondWaveform],
        span: Span,
    ) -> Option<()> {
        if self.pkg_scope {
            return None;
        }
        if let Expr::IndexedOrCall { prefix, args } = &self.hir().expr(target).kind {
            if waveforms.len() != 1 || waveforms[0].cond.is_some() || waveforms[0].after.is_some() {
                return None;
            }
            let Expr::Name(sym) = self.hir().expr(*prefix).kind else {
                return None;
            };
            let sid = self.design.resolve_signal(self.inst, sym)?;
            let info = self.design.signal(sid);
            let ValueLayout::Array {
                left,
                dir,
                elem_bytes,
                elem,
                ..
            } = &info.layout
            else {
                return None;
            };
            let elem_is_logic9 = matches!(**elem, ValueLayout::Logic9);
            if *elem_bytes > 64
                || (!elem_is_logic9
                    && !matches!(elem.as_ref(), ValueLayout::Array { elem: ie, .. } if matches!(**ie, ValueLayout::Logic9)))
            {
                return None;
            }
            let ity = self.idx_hint(args.first()?.actual?);
            self.compile_index_expr(sym, args.first()?.actual?)?;
            self.compile_expr(waveforms[0].value?)?;
            let assign = self.lookup_assign(sid, span);
            self.emit_store_ram(RamStoreDesc {
                sig: sid,
                left: *left,
                dir_to: *dir == Dir::To,
                elem_bytes: *elem_bytes as u16,
                elem_is_logic9,
                assign,
                ity,
            });
            return Some(());
        }

        if matches!(self.hir().expr(target).kind, Expr::Selected { .. }) {
            return self.compile_sig_field_store(target, waveforms, span);
        }
        let Expr::Name(sym) = self.hir().expr(target).kind else {
            return None;
        };
        let sid = self.design.resolve_signal(self.inst, sym)?;
        if !self.sig_fits_vm(sid) {
            return None;
        }
        let assign = self.lookup_assign(sid, span);
        let mut end_jumps = Vec::new();
        let char_ctx = char_ctx_of_layout(&self.design.signal(sid).layout);
        for wf in waveforms {
            if !wf.extra_elems.is_empty() || !matches!(wf.delay_mode, DelayMode::Inertial) {
                return None;
            }
            let val_e = wf.value?;
            let delay_fs = match wf.after {
                Some(ae) => self.eval_static_time_fs(ae)?,
                None => 0,
            };
            if let Some(c) = wf.cond {
                self.compile_expr(c)?;
                let jf = self.emit(Instr::JumpIfFalse(0));
                self.compile_expr_char_ctx(val_e, char_ctx, false)?;
                self.emit_store_sig(sid, delay_fs, assign, self.hir().expr(val_e).span);
                end_jumps.push(self.emit(Instr::Jump(0)));
                let next_pc = self.code.len();
                self.patch_jump(jf, next_pc);
            } else {
                self.sig_field_vec_expr.push(val_e);
                let r = self.compile_expr_char_ctx(val_e, char_ctx, false);
                self.sig_field_vec_expr.clear();
                r?;
                self.emit_store_sig(sid, delay_fs, assign, self.hir().expr(val_e).span);
            }
        }
        let end_pc = self.code.len();
        for j in end_jumps {
            self.patch_jump(j, end_pc);
        }
        Some(())
    }
}

/// `tm_family` plus `real`, for compiled-subprogram formals, locals and results.
/// Index error text for a VM element access (`ity` from `Compiler::idx_hint`).
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn vm_index_error(
    design: &ElaboratedDesign,
    prog: &CompiledProgram,
    pid: ProcId,
    ity: u16,
    arr: Option<Symbol>,
    idx: i64,
    left: i64,
    dir_to: bool,
    len: usize,
) -> String {
    let idx_ty = (ity != u16::MAX).then(|| prog.strings[ity as usize].clone());
    crate::eval::index_error_text(design, pid, idx_ty, arr, idx, left, dir_to, len)
}

/// Out-of-range RAM-signal element access: reports the index error and returns `true`,
/// or `false` when the access is silently ignored (zero-width, non-null signal).
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn vm_ram_oob_cold(
    state: &mut SimState,
    design: &ElaboratedDesign,
    prog: &CompiledProgram,
    pid: ProcId,
    desc_idx: u32,
    store: bool,
    has_bytes: bool,
    idx: i64,
) -> bool {
    let (sig, ity) = if store {
        let d = &prog.ram_stores[desc_idx as usize];
        (d.sig, d.ity)
    } else {
        let d = &prog.ram_loads[desc_idx as usize];
        (d.sig, d.ity)
    };
    if !has_bytes && !sig_is_null_array(design, sig) {
        return false;
    }
    let msg = vm_sig_index_error(design, prog, pid, ity, sig, idx);
    state.report_runtime_error(msg);
    true
}

/// Out-of-range `StoreLocalIdx` into a local bit vector (`cur` = the local's value).
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn vm_local_vec_oob_cold(
    state: &mut SimState,
    design: &ElaboratedDesign,
    prog: &CompiledProgram,
    compiled: &CompiledProc,
    pid: ProcId,
    instr: Instr,
    idx: i64,
    cur: VmVal,
) {
    let Instr::StoreLocalIdx { slot, ity } = instr else { return };
    let VmVal::Vec64 { len, left, dir_to, .. } = cur else { return };
    let nm = compiled.local_names.iter().find(|(s, _)| *s == slot).map(|&(_, n)| n);
    let msg = vm_index_error(design, prog, pid, ity, nm, idx, left as i64, dir_to, len as usize);
    state.report_runtime_error(msg);
}

/// Out-of-range `LoadIntArrElem` / `StoreIntArrElem`.
#[cold]
#[inline(never)]
fn vm_int_arr_oob_cold(
    state: &mut SimState,
    design: &ElaboratedDesign,
    prog: &CompiledProgram,
    pid: ProcId,
    ity: u16,
    sym: Symbol,
    index: i64,
) -> Option<VmVal> {
    let msg = vm_int_arr_index_error(design, prog, state, pid, ity, sym, index);
    state.report_runtime_error(msg);
    state.stopped = true;
    state.exit_code = 1;
    None
}

/// Out-of-range `ArrLoad` / `ArrStore` on VM array handle `h`.
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn vm_arr_oob_cold(
    state: &mut SimState,
    design: &ElaboratedDesign,
    prog: &CompiledProgram,
    pid: ProcId,
    name: u16,
    ity: u16,
    idx: i64,
    h: u32,
) -> Option<VmVal> {
    let a = &state.vm_arrs[h as usize];
    let (al, n) = (a.left, a.data.len());
    let msg = vm_index_error(design, prog, pid, ity, Some(prog.arr_syms[name as usize]), idx, al, true, n);
    state.report_runtime_error(msg);
    None
}

/// Array signal declared with a null range (every element access is an index error).
#[cold]
fn sig_is_null_array(design: &ElaboratedDesign, sig: SigId) -> bool {
    match &design.signal(sig).layout {
        ValueLayout::Array { left, dir, right, .. } => {
            if *dir == Dir::To { right < left } else { right > left }
        }
        _ => false,
    }
}

#[cold]
#[inline(never)]
fn vm_sig_index_error(
    design: &ElaboratedDesign,
    prog: &CompiledProgram,
    pid: ProcId,
    ity: u16,
    sig: SigId,
    idx: i64,
) -> String {
    let info = design.signal(sig);
    let leaf = design.interner.lookup_vhdl(crate::state::path_leaf(&info.path));
    let (left, dir_to, len) = match &info.layout {
        ValueLayout::Array { left, dir, right, .. } => {
            let n = if *dir == Dir::To { *right - *left + 1 } else { *left - *right + 1 };
            (*left, *dir == Dir::To, n.max(0) as usize)
        }
        _ => (0, true, 0),
    };
    vm_index_error(design, prog, pid, ity, leaf, idx, left, dir_to, len)
}

#[cold]
#[inline(never)]
fn vm_int_arr_index_error(
    design: &ElaboratedDesign,
    prog: &CompiledProgram,
    state: &SimState,
    pid: ProcId,
    ity: u16,
    sym: Symbol,
    idx: i64,
) -> String {
    let (left, dir_to, len) = match state.procs[pid.0 as usize].locals.get(&sym) {
        Some(crate::value::SimVal::Array { elems, left, dir, .. }) => {
            (*left, *dir == Dir::To, elems.len())
        }
        _ => (0, true, 0),
    };
    vm_index_error(design, prog, pid, ity, Some(sym), idx, left, dir_to, len)
}

/// `character'val(n)` out of range; the span is known when this is the process body's code.
#[cold]
#[inline(never)]
fn vm_char_val_error(state: &mut SimState, compiled: &CompiledProc, code: &[Instr], n: i64, pc: usize) {
    let span = if std::ptr::eq(code, compiled.code.as_slice()) {
        compiled.span_at(pc)
    } else {
        forkline_base::Span::DUMMY
    };
    state.report_runtime_error_at(crate::eval::character_val_range_msg(n), span);
}

/// NVC wording for a process-level local range error, with the assignment's value span.
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn vm_local_range_error(
    state: &mut SimState,
    design: &ElaboratedDesign,
    compiled: &CompiledProc,
    slot: u16,
    n: i64,
    lo: i64,
    hi: i64,
    pc: usize,
) {
    let msg = match compiled.local_range_names.get(slot as usize).copied().flatten() {
        Some((ty, name, is_time)) => {
            let f = |v: i64| if is_time { crate::state::fmt_time_nvc(v) } else { v.to_string() };
            crate::state::fmt_range_violation(
                &f(n),
                design.interner.resolve(ty),
                &f(lo),
                &f(hi),
                "variable",
                design.interner.resolve(name),
            )
        }
        None => format!("value {n} outside of range {lo} to {hi}"),
    };
    state.report_runtime_error_at(msg, compiled.span_at(pc));
}

#[cold]
#[inline(never)]
fn range_violation_cold(
    state: &mut SimState,
    design: &ElaboratedDesign,
    n: i64,
    d: &RangeCheckDesc,
) {
    let ty = design.interner.resolve(d.ty);
    let nm = design.interner.resolve(d.name);
    state.report_runtime_error(crate::state::fmt_range_violation(
        &n.to_string(),
        ty,
        &d.lo.to_string(),
        &d.hi.to_string(),
        "variable",
        nm,
    ));
}

fn sub_family(tm: &str) -> Option<VmFamily> {
    if tm == "real" {
        return Some(VmFamily::Real);
    }
    tm_family(tm)
}

/// One-argument `ieee.math_real` functions the VM evaluates natively. Same f64 ops as
/// `EvalCtx` (bit-exact).
fn real_fn_code(name: &str) -> Option<u8> {
    Some(match name {
        "sqrt" => 0,
        "exp" => 1,
        "log" => 2,
        "log10" => 3,
        "sin" => 4,
        "cos" => 5,
        "tan" => 6,
        "arcsin" => 7,
        "arccos" => 8,
        "arctan" => 9,
        "sinh" => 10,
        "cosh" => 11,
        "cbrt" => 12,
        "log2" => 13,
        _ => return None,
    })
}

fn real_fn_apply(k: u8, x: f64) -> f64 {
    match k {
        0 => x.sqrt(),
        1 => x.exp(),
        2 => x.ln(),
        3 => x.log10(),
        4 => x.sin(),
        5 => x.cos(),
        6 => x.tan(),
        7 => x.asin(),
        8 => x.acos(),
        9 => x.atan(),
        10 => x.sinh(),
        11 => x.cosh(),
        12 => x.cbrt(),
        _ => x.log2(),
    }
}

/// Every visible procedure named `sym` has a body with no `wait`, checked through plain
/// calls up to `depth` levels (protected-method calls never wait).
fn procs_never_wait(c: &Compiler<'_>, sym: Symbol, depth: usize) -> bool {
    let name = c.design.interner.resolve(sym);
    if name == "stop" || name == "finish" {
        return true;
    }
    let subs = c.design.lookup_subprograms(c.inst, sym);
    if subs.is_empty() {
        return false;
    }
    subs.iter().all(|(fidx, d)| match d {
        Decl::Subprogram { body: Some(b), .. } => !body_may_wait(c, *fidx, b, depth),
        _ => false,
    })
}

fn body_may_wait(c: &Compiler<'_>, fidx: usize, stmts: &[SeqStmt], depth: usize) -> bool {
    let hir = &c.design.hir_files[fidx];
    stmts.iter().any(|s| match s {
        SeqStmt::Wait { .. } => true,
        SeqStmt::If { then_stmts, elsifs, else_stmts, .. } => {
            body_may_wait(c, fidx, then_stmts, depth)
                || elsifs.iter().any(|(_, b)| body_may_wait(c, fidx, b, depth))
                || body_may_wait(c, fidx, else_stmts, depth)
        }
        SeqStmt::Case { alts, .. } => alts.iter().any(|(_, b)| body_may_wait(c, fidx, b, depth)),
        SeqStmt::Loop { body, .. } => body_may_wait(c, fidx, body, depth),
        SeqStmt::Call { expr, .. } => {
            if protected_method_obj(hir, *expr).is_some() {
                return false;
            }
            let callee = match &hir.expr(*expr).kind {
                Expr::Name(s) => Some(*s),
                Expr::IndexedOrCall { prefix, .. } => match hir.expr(*prefix).kind {
                    Expr::Name(s) => Some(s),
                    _ => None,
                },
                _ => None,
            };
            match callee {
                None => true,
                Some(s) => depth == 0 || !procs_never_wait(c, s, depth - 1),
            }
        }
        _ => false,
    })
}

fn tm_family(tm: &str) -> Option<VmFamily> {
    match tm {
        "integer" | "natural" | "positive" => Some(VmFamily::Int),
        "boolean" => Some(VmFamily::Bool),
        "std_logic" | "std_ulogic" | "bit" => Some(VmFamily::Logic),
        _ => None,
    }
}

fn type_mark_name<'a>(design: &'a ElaboratedDesign, subtype: &SubtypeInd) -> &'a str {
    subtype
        .type_mark
        .last()
        .map(|&s| design.interner.resolve(s))
        .unwrap_or("")
}

fn literal_default(design: &ElaboratedDesign, hir: &FileHir, expr_id: ExprId) -> Option<VmVal> {
    match &hir.expr(expr_id).kind {
        Expr::IntLit(n) => Some(VmVal::Int(*n)),
        Expr::Paren(inner) => literal_default(design, hir, *inner),
        Expr::Name(sym) => match design.interner.resolve(*sym) {
            "true" => Some(VmVal::Bool(true)),
            "false" => Some(VmVal::Bool(false)),
            _ => None,
        },
        _ => None,
    }
}

/// Integer default: low bound when 0 is outside the range, otherwise 0.
fn scalar_int_default(c: &Compiler, tm: &str, subtype: &SubtypeInd) -> Option<i64> {
    let scalar_range = if let Some(RangeHir::Bounds { lhs, rhs, .. }) = subtype.range {
        let l = c.eval_static_int(lhs)?;
        let r = c.eval_static_int(rhs)?;
        Some((l.min(r), l.max(r)))
    } else {
        match tm {
            "natural" => Some((0, i32::MAX as i64)),
            "positive" => Some((1, i32::MAX as i64)),
            "integer" => Some((i32::MIN as i64, i32::MAX as i64)),
            _ => None,
        }
    };
    Some(match scalar_range {
        Some((lo, hi)) if 0 < lo || 0 > hi => lo,
        _ => 0,
    })
}

struct SubCand<'d> {
    ptr: usize,
    inst: InstId,
    file_idx: usize,
    pkg: bool,
    decl: &'d Decl,
    prot: Option<(Symbol, Vec<Symbol>, Vec<Symbol>)>,
}

fn gather_sub_cands(design: &ElaboratedDesign) -> Vec<SubCand<'_>> {
    let mut out = Vec::new();
    let fallback_inst = design.instances.first().map(|i| i.id);
    for list in design.pkg_subprograms.values() {
        for (fidx, decl) in list {
            let Some(inst) = fallback_inst else {
                continue;
            };
            out.push(SubCand {
                ptr: decl as *const Decl as usize,
                inst,
                file_idx: *fidx,
                pkg: true,
                decl,
                prot: None,
            });
        }
    }
    for inst in &design.instances {
        for list in inst.local_funcs.values() {
            for (fidx, decl) in list {
                out.push(SubCand {
                    ptr: decl as *const Decl as usize,
                    inst: inst.id,
                    file_idx: *fidx,
                    pkg: false,
                    decl,
                    prot: None,
                });
            }
        }
    }
    out
}

fn compile_subprogram_table(
    design: &ElaboratedDesign,
    funcs: &mut Vec<CompiledFn>,
    fn_table: &HashMap<(InstId, Symbol), (u16, usize)>,
    assign_lookup: &HashMap<(ProcId, SigId, Span), u32>,
    is_multi_driver: &[bool],
    pools: &mut CompilePools,
    sub_by_body: &mut HashMap<BodyKey, BridgeSub>,
) -> SubTable {
    let mut cands = gather_sub_cands(design);
    if let Some(inst) = design.instances.first().map(|i| i.id) {
        for (type_sym, (fidx, decls)) in &design.protected_bodies {
            let mut scalars = Vec::new();
            let mut opaque = Vec::new();
            for d in decls {
                if let Decl::Variable { names, subtype, .. } = d {
                    let tm = type_mark_name(design, subtype);
                    if tm_family(tm).is_some() {
                        scalars.extend(names.iter().copied());
                    } else {
                        opaque.extend(names.iter().copied());
                    }
                }
            }
            let scope = (*type_sym, scalars, opaque);
            for d in decls {
                let Decl::Subprogram { body: Some(_), .. } = d else {
                    continue;
                };
                let ptr = d as *const Decl as usize;
                pools.method_owner.insert(ptr, *type_sym);
                cands.push(SubCand {
                    ptr,
                    inst,
                    file_idx: *fidx,
                    pkg: true,
                    decl: d,
                    prot: Some(scope.clone()),
                });
            }
        }
    }
    let mut sub_table: SubTable = HashMap::new();
    let mut ambiguous: HashSet<BodyKey> = HashSet::new();
    for _pass in 0..6 {
        let snap = sub_table.clone();
        let mut added = false;
        for cand in &cands {
            if sub_table.contains_key(&cand.ptr) || funcs.len() >= u16::MAX as usize {
                continue;
            }
            let Some((cf, sig)) = compile_subprogram(
                design,
                cand,
                fn_table,
                &snap,
                assign_lookup,
                is_multi_driver,
                pools,
            ) else {
                continue;
            };
            let idx = funcs.len() as u16;
            let mut cf = cf;
            cf.label = crate::state::subprogram_decl_frame_label(design, cand.decl);
            funcs.push(cf);
            if cand.pkg {
                record_bridge_sub(design, cand.decl, idx, &sig, sub_by_body, &mut ambiguous);
                if cand.prot.is_some()
                    && let Decl::Subprogram { body: Some(b), .. } = cand.decl
                    && let Some(k) = body_bridge_key(b)
                    && let Some(bs) = sub_by_body.get_mut(&k)
                {
                    bs.is_method = true;
                }
            }
            sub_table.insert(cand.ptr, (idx, sig));
            added = true;
        }
        if !added {
            break;
        }
    }
    for k in &ambiguous {
        sub_by_body.remove(k);
    }
    sub_table
}

/// Records a compiled package subprogram for the interpreter bridge. Bodies whose key
/// is shared by two compiled entries (e.g. one generic package instantiated twice) are
/// dropped so the interpreter keeps running them itself.
fn record_bridge_sub(
    design: &ElaboratedDesign,
    decl: &Decl,
    fn_idx: u16,
    sig: &SubSig,
    sub_by_body: &mut HashMap<BodyKey, BridgeSub>,
    ambiguous: &mut HashSet<BodyKey>,
) {
    let Decl::Subprogram {
        params,
        ret,
        body: Some(stmts),
        ..
    } = decl
    else {
        return;
    };
    let Some(key) = body_bridge_key(stmts) else {
        return;
    };
    let names: Vec<Symbol> = params.iter().flat_map(|p| p.names.iter().copied()).collect();
    if names.len() != sig.params.len() {
        return;
    }
    let ret_family = if sig.is_proc {
        0
    } else {
        let Some(tm) = ret
            .as_ref()
            .and_then(|r| r.last())
            .map(|&s| design.interner.resolve(s))
        else {
            return;
        };
        let Some(f) = sub_family(tm) else {
            return;
        };
        family_code(f)
    };
    let bs = BridgeSub {
        fn_idx,
        is_proc: sig.is_proc,
        ret_family,
        params: names
            .iter()
            .zip(&sig.params)
            .map(|(&name, pi)| BridgeParam {
                name,
                family: family_code(pi.family),
                mode_out: pi.mode_out,
            })
            .collect(),
        is_method: false,
    };
    if sub_by_body.insert(key, bs).is_some() {
        ambiguous.insert(key);
    }
}

/// Runs one compiled subprogram from the interpreter (bridge). Returns the function
/// result (if any) and the final parameter slots (for out/inout writeback).
pub(crate) fn run_compiled_sub(
    prog: &CompiledProgram,
    fn_idx: u16,
    args: &[VmVal],
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    quiet: bool,
) -> (Option<VmVal>, Vec<VmVal>) {
    l9_enter(state, false);
    let r = run_compiled_sub_inner(prog, fn_idx, args, pid, design, state, quiet);
    state.vm_exec_depth -= 1;
    r
}

fn run_compiled_sub_inner(
    prog: &CompiledProgram,
    fn_idx: u16,
    args: &[VmVal],
    pid: ProcId,
    design: &ElaboratedDesign,
    state: &mut SimState,
    quiet: bool,
) -> (Option<VmVal>, Vec<VmVal>) {
    let cf = &prog.funcs[fn_idx as usize];
    let mut locals = vec![VmVal::Null; cf.n_locals.max(args.len())];
    locals[..args.len()].copy_from_slice(args);
    let mut stack = Vec::with_capacity(16);
    let mut bail = 1u8;
    let arr_mark = state.vm_arrs.len();
    let marks_mark = state.vm_arr_marks.len();
    let ret = exec_code(
        prog,
        &prog.bridge_proc,
        &cf.code,
        pid,
        design,
        state,
        &mut stack,
        &mut locals,
        0,
        0,
        None,
        &mut bail,
        quiet,
    );
    state.vm_arrs.truncate(arr_mark);
    state.vm_arr_marks.truncate(marks_mark);
    locals.truncate(args.len());
    (ret, locals)
}

#[allow(clippy::too_many_arguments)]
fn compile_subprogram(
    design: &ElaboratedDesign,
    cand: &SubCand<'_>,
    fn_table: &HashMap<(InstId, Symbol), (u16, usize)>,
    sub_table: &SubTable,
    assign_lookup: &HashMap<(ProcId, SigId, Span), u32>,
    is_multi_driver: &[bool],
    pools: &mut CompilePools,
) -> Option<(CompiledFn, SubSig)> {
    let saved_wm = pools.mark();
    let mut c = Compiler::new(
        design,
        ProcId(0),
        cand.inst,
        cand.file_idx,
        fn_table,
        assign_lookup,
        is_multi_driver,
        pools,
    );
    c.sub_table = Some(sub_table);
    c.pkg_scope = cand.pkg;
    c.prot_scope = cand.prot.clone();
    c.compiling_subprog = true;
    let built = compile_subprogram_with(&mut c, cand.decl);
    if built.is_none() {
        c.pools.rollback(saved_wm);
    }
    built
}

fn compile_subprogram_with(c: &mut Compiler, decl: &Decl) -> Option<(CompiledFn, SubSig)> {
    let Decl::Subprogram {
        kind,
        generics,
        params,
        ret,
        decls,
        body: Some(stmts),
        ..
    } = decl
    else {
        return None;
    };
    if !generics.is_empty() {
        return None;
    }
    let is_proc = *kind == SubprogKind::Procedure;
    if !is_proc {
        let ret_syms = ret.as_ref()?;
        let last = *ret_syms.last()?;
        let tm = c.design.interner.resolve(last).to_owned();
        sub_family(&tm)?;
    }
    let mut param_infos = Vec::new();
    let mut param_ranges = Vec::new();
    for p in params {
        if !matches!(p.iface_kind, InterfaceKind::Object) {
            return None;
        }
        if p.class == ObjectClass::File {
            if matches!(p.mode, None | Some(PortMode::In)) {
                for &pn in &p.names {
                    let slot = c.alloc_slot(Some(pn));
                    c.slot_family.insert(slot, VmFamily::File);
                    param_infos.push(ParamInfo {
                        mode_out: false,
                        family: VmFamily::File,
                        has_default: false,
                        default_val: None,
                        file_name: Some(pn),
                    });
                    param_ranges.push(None);
                    c.file_formals.insert(pn);
                }
                continue;
            }
            return None;
        }
        if matches!(p.class, ObjectClass::Signal) {
            return None;
        }
        if !p.subtype.index_constraints.is_empty() {
            return None;
        }
        if matches!(p.mode, None | Some(PortMode::In))
            && p.default.is_none()
            && c.is_unconstrained_int_array(&p.subtype)
        {
            for &pn in &p.names {
                let slot = c.alloc_slot(Some(pn));
                c.slot_family.insert(slot, VmFamily::IntArr);
                c.vm_arr_slots.insert(pn, slot);
                c.intern_arr_sym(pn)?;
                param_infos.push(ParamInfo {
                    mode_out: false,
                    family: VmFamily::IntArr,
                    has_default: false,
                    default_val: None,
                    file_name: None,
                });
                param_ranges.push(None);
            }
            continue;
        }
        let tm = type_mark_name(c.design, &p.subtype).to_owned();
        let family = match sub_family(&tm) {
            Some(f) => f,
            None if matches!(p.mode, None | Some(PortMode::In))
                && c.prot_scope.is_none()
                && !p
                    .subtype
                    .type_mark
                    .last()
                    .is_some_and(|t| c.design.protected_bodies.contains_key(t)) =>
            {
                VmFamily::Opaque
            }
            None => return None,
        };
        let default_val = if family == VmFamily::Opaque {
            None
        } else if let Some(e) = p.default {
            let hir = &c.design.hir_files[c.file_idx];
            Some(literal_default(c.design, hir, e)?)
        } else {
            None
        };
        let mode_out = matches!(
            p.mode,
            Some(PortMode::Out | PortMode::InOut | PortMode::Buffer)
        );
        let info = ParamInfo {
            mode_out,
            family,
            has_default: default_val.is_some(),
            default_val,
            file_name: None,
        };
        for &pn in &p.names {
            let slot = c.alloc_slot(Some(pn));
            c.slot_family.insert(slot, family);
            param_infos.push(info.clone());
            param_ranges.push(None);
        }
    }
    let n_params = param_ranges.len();
    for d in decls {
        match d {
            Decl::Variable {
                shared: false,
                names,
                subtype,
                init,
                ..
            } => {
                if !subtype.index_constraints.is_empty() && c.is_int_array_type(subtype) {
                    // Native integer-array local with (possibly dynamic) `to` bounds.
                    if subtype.index_constraints.len() != 1 || subtype.index_constraints[0].len() != 1 {
                        return None;
                    }
                    let RangeHir::Bounds { lhs, dir: Dir::To, rhs, .. } = subtype.index_constraints[0][0]
                    else {
                        return None;
                    };
                    let fill = match init {
                        None => None,
                        Some(ie) => Some(others_only_aggregate(c.hir(), *ie)?),
                    };
                    for &n in names {
                        c.compile_expr(lhs)?;
                        c.compile_expr(rhs)?;
                        let slot = c.alloc_slot(Some(n));
                        c.slot_family.insert(slot, VmFamily::IntArr);
                        c.intern_arr_sym(n)?;
                        c.emit(Instr::ArrNew(slot));
                        if let Some(fe) = fill {
                            c.compile_expr(fe)?;
                            c.emit(Instr::ArrFill(slot));
                        }
                        c.vm_arr_slots.insert(n, slot);
                    }
                    continue;
                }
                if !subtype.index_constraints.is_empty() {
                    // (a) proven 0/1-only std_logic_vector locals (<= 64 bits) become Vec64 slots.
                    let tm = type_mark_name(c.design, subtype).to_owned();
                    if init.is_some() || !matches!(tm.as_str(), "std_logic_vector" | "std_ulogic_vector")
                    {
                        return None;
                    }
                    let r = subtype.index_constraints.first().and_then(|v| v.first())?;
                    if subtype.index_constraints.len() != 1
                        || subtype.index_constraints[0].len() != 1
                    {
                        return None;
                    }
                    let RangeHir::Bounds { lhs, dir, rhs, .. } = r else {
                        return None;
                    };
                    let l = c.eval_static_int(*lhs)?;
                    let rv = c.eval_static_int(*rhs)?;
                    let len = if *dir == Dir::To { rv - l + 1 } else { l - rv + 1 };
                    if !(1..=64).contains(&len) {
                        return None;
                    }
                    let (lo, hi) = (l.min(rv), l.max(rv));
                    for &n in names {
                        if !slv_local_proven_01(c, n, lo, hi, decls, stmts) {
                            return None;
                        }
                    }
                    for &n in names {
                        let slot = c.alloc_slot(Some(n));
                        c.local_vec_widths.insert(slot, len as usize);
                        c.emit_const(VmVal::Vec64 { w9: 0,
                            val: 0,
                            xmask: mask_bits(len as u8),
                            len: len as u8,
                            left: l as i16,
                            dir_to: *dir == Dir::To,
                            signed: false,
                        });
                        c.emit(Instr::StoreLocal(slot));
                    }
                    continue;
                }
                let tm = type_mark_name(c.design, subtype).to_owned();
                let family = if tm == "character" {
                    VmFamily::Char
                } else {
                    sub_family(&tm)?
                };
                if family == VmFamily::Char && init.is_some() {
                    return None;
                }
                let def = match family {
                    VmFamily::Int => VmVal::Int(scalar_int_default(c, &tm, subtype)?),
                    VmFamily::Bool => VmVal::Bool(false),
                    VmFamily::Logic => VmVal::Logic(Logic9::U),
                    VmFamily::Char => VmVal::Int(0),
                    VmFamily::Real => VmVal::Real(0f64.to_bits()),
                    VmFamily::File | VmFamily::IntArr | VmFamily::Opaque => return None,
                };
                let sub_range = if family == VmFamily::Int
                    && matches!(tm.as_str(), "integer" | "natural" | "positive")
                {
                    if let Some(RangeHir::Bounds { lhs, rhs, .. }) = subtype.range {
                        let l = c.eval_static_int(lhs)?;
                        let r = c.eval_static_int(rhs)?;
                        Some((l.min(r), l.max(r)))
                    } else {
                        match tm.as_str() {
                            "natural" => Some((0, i32::MAX as i64)),
                            "positive" => Some((1, i32::MAX as i64)),
                            _ => None,
                        }
                    }
                } else {
                    None
                };
                for &n in names {
                    let slot = c.alloc_slot(Some(n));
                    c.slot_family.insert(slot, family);
                    c.emit_const(def);
                    c.emit(Instr::StoreLocal(slot));
                    if let Some((lo, hi)) = sub_range
                        && let Some(&ts) = subtype.type_mark.last()
                    {
                        let ri = c.pools.range_checks.len() as u32;
                        c.pools.range_checks.push(RangeCheckDesc { lo, hi, ty: ts, name: n });
                        c.ranged_slots.insert(slot, ri);
                    }
                    if let Some(ie) = init {
                        c.compile_expr(*ie)?;
                        c.emit(Instr::StoreLocal(slot));
                    }
                }
            }
            Decl::Constant {
                names,
                subtype,
                init,
                ..
            } => {
                if !subtype.index_constraints.is_empty() {
                    return None;
                }
                let tm = type_mark_name(c.design, subtype).to_owned();
                let family = sub_family(&tm)?;
                let ie = (*init)?;
                for &n in names {
                    let slot = c.alloc_slot(Some(n));
                    c.slot_family.insert(slot, family);
                    c.compile_expr(ie)?;
                    c.emit(Instr::StoreLocal(slot));
                }
            }
            _ => return None,
        }
    }
    c.compile_seq_stmts(stmts)?;
    let sig = SubSig {
        is_proc,
        params: param_infos,
        uses_arrs: !c.vm_arr_slots.is_empty(),
    };
    Some((
        CompiledFn {
            code: {
                let mut code = std::mem::take(&mut c.code);
                fuse_superinstrs(&mut code);
                code
            },
            n_params,
            n_locals: c.n_locals,
            param_ranges,
            label: String::new(),
            op_spans: std::mem::take(&mut c.op_spans),
        },
        sig,
    ))
}

/// Proof for (a): local `sym` (a `std_logic_vector(lo..hi)`, no initializer) only ever
/// holds `'0'`/`'1'`. Every bit is written before any read, by top-level straight-line
/// assignments of the whole vector or static slices, and every write anywhere in the body
/// comes from `to_signed`/`to_unsigned` (optionally under a type conversion). The vector
/// may never be passed to a procedure (it could be an `out` actual) or read by a later
/// declaration. Anything unproven keeps the 9-state interpreter path.
fn slv_local_proven_01(
    c: &Compiler,
    sym: Symbol,
    lo: i64,
    hi: i64,
    decls: &[Decl],
    stmts: &[SeqStmt],
) -> bool {
    let hir = c.hir();
    for d in decls {
        let init = match d {
            Decl::Variable { init, .. } | Decl::Constant { init, .. } => *init,
            Decl::Subprogram { .. } | Decl::Alias { .. } => return false,
            _ => None,
        };
        if let Some(e) = init {
            let mut names = HashSet::new();
            collect_expr_names(hir, e, &mut names);
            if names.contains(&sym) {
                return false;
            }
        }
    }
    let width = (hi - lo + 1) as u32;
    let full: u64 = if width == 64 { u64::MAX } else { (1u64 << width) - 1 };
    let mut covered: u64 = 0;
    for (i, st) in stmts.iter().enumerate() {
        if covered == full {
            return stmts[i..].iter().all(|s| slv_writes_ok(c, sym, lo, hi, s));
        }
        let mut names = HashSet::new();
        collect_stmt_names(hir, st, &mut names);
        if !names.contains(&sym) {
            continue;
        }
        let SeqStmt::VarAssign {
            target,
            value,
            cond_else,
            ..
        } = st
        else {
            return false;
        };
        if !cond_else.is_empty() || !is_01_source(c, *value) {
            return false;
        }
        let mut vnames = HashSet::new();
        collect_expr_names(hir, *value, &mut vnames);
        if vnames.contains(&sym) {
            return false;
        }
        let Some((a, b)) = slv_target_range(c, sym, lo, hi, *target) else {
            return false;
        };
        for idx in a..=b {
            covered |= 1u64 << (idx - lo);
        }
    }
    true
}

/// Static index range `(a, b)` (a <= b, inside `lo..hi`) written by `target` when it is
/// `sym` or a static slice of `sym`.
fn slv_target_range(c: &Compiler, sym: Symbol, lo: i64, hi: i64, target: ExprId) -> Option<(i64, i64)> {
    match &c.hir().expr(target).kind {
        Expr::Name(n) if *n == sym => Some((lo, hi)),
        Expr::Paren(inner) => slv_target_range(c, sym, lo, hi, *inner),
        Expr::Slice {
            prefix,
            range: RangeHir::Bounds { lhs, rhs, .. },
        } => {
            let Expr::Name(n) = c.hir().expr(*prefix).kind else {
                return None;
            };
            if n != sym {
                return None;
            }
            let x = c.eval_static_int(*lhs)?;
            let y = c.eval_static_int(*rhs)?;
            let (a, b) = (x.min(y), x.max(y));
            (a >= lo && b <= hi).then_some((a, b))
        }
        _ => None,
    }
}

/// True when a procedure actual could be an `out`/`inout` view of `sym`: the name
/// itself, an index or slice of it, or a type conversion of one of those.
fn slv_actual_may_alias(c: &Compiler, sym: Symbol, e: ExprId) -> bool {
    let hir = c.hir();
    match &hir.expr(e).kind {
        Expr::Name(n) => *n == sym,
        Expr::Paren(inner) => slv_actual_may_alias(c, sym, *inner),
        Expr::Slice { prefix, .. } => slv_actual_may_alias(c, sym, *prefix),
        Expr::IndexedOrCall { prefix, args } => {
            if slv_actual_may_alias(c, sym, *prefix) {
                return true;
            }
            let Expr::Name(f) = hir.expr(*prefix).kind else {
                return true;
            };
            if matches!(
                c.design.interner.resolve(f),
                "std_logic_vector" | "std_ulogic_vector" | "unsigned" | "signed"
            ) {
                return args
                    .iter()
                    .any(|a| a.actual.is_some_and(|x| slv_actual_may_alias(c, sym, x)));
            }
            false
        }
        _ => false,
    }
}

fn is_01_source(c: &Compiler, e: ExprId) -> bool {
    let hir = c.hir();
    match &hir.expr(e).kind {
        Expr::Paren(inner) => is_01_source(c, *inner),
        Expr::IndexedOrCall { prefix, args } => {
            let Expr::Name(f) = hir.expr(*prefix).kind else {
                return false;
            };
            match c.design.interner.resolve(f) {
                "to_signed" | "to_unsigned" => true,
                "std_logic_vector" | "std_ulogic_vector" | "unsigned" | "signed" => {
                    args.len() == 1
                        && args[0].formal.is_none()
                        && args[0].actual.is_some_and(|a| is_01_source(c, a))
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// After full coverage: every write to `sym` (at any depth) must be a whole/static-slice
/// assignment from a 0/1 source, and `sym` may not appear in a procedure call.
fn slv_writes_ok(c: &Compiler, sym: Symbol, lo: i64, hi: i64, st: &SeqStmt) -> bool {
    let hir = c.hir();
    let mentions = |s: &SeqStmt| {
        let mut names = HashSet::new();
        collect_stmt_names(hir, s, &mut names);
        names.contains(&sym)
    };
    match st {
        SeqStmt::VarAssign {
            target,
            value,
            cond_else,
            ..
        } => {
            let mut tnames = HashSet::new();
            collect_expr_names(hir, *target, &mut tnames);
            if !tnames.contains(&sym) {
                return true;
            }
            cond_else.is_empty()
                && is_01_source(c, *value)
                && slv_target_range(c, sym, lo, hi, *target).is_some()
        }
        SeqStmt::Call { expr, .. } => {
            if !mentions(st) {
                return true;
            }
            let Expr::IndexedOrCall { args, .. } = &hir.expr(*expr).kind else {
                return false;
            };
            args.iter()
                .all(|a| a.actual.is_none_or(|e| !slv_actual_may_alias(c, sym, e)))
        }
        SeqStmt::If {
            then_stmts,
            elsifs,
            else_stmts,
            ..
        } => {
            then_stmts.iter().all(|s| slv_writes_ok(c, sym, lo, hi, s))
                && elsifs
                    .iter()
                    .all(|(_, b)| b.iter().all(|s| slv_writes_ok(c, sym, lo, hi, s)))
                && else_stmts.iter().all(|s| slv_writes_ok(c, sym, lo, hi, s))
        }
        SeqStmt::Case { alts, .. } => alts
            .iter()
            .all(|(_, b)| b.iter().all(|s| slv_writes_ok(c, sym, lo, hi, s))),
        SeqStmt::Loop { body, .. } => body.iter().all(|s| slv_writes_ok(c, sym, lo, hi, s)),
        SeqStmt::SigAssign { .. }
        | SeqStmt::Force { .. }
        | SeqStmt::Release { .. }
        | SeqStmt::Wait { .. }
        | SeqStmt::Assert { .. }
        | SeqStmt::Report { .. }
        | SeqStmt::Return { .. }
        | SeqStmt::Next { .. }
        | SeqStmt::Exit { .. }
        | SeqStmt::Null { .. } => true,
    }
}

#[allow(clippy::too_many_arguments)]
fn compile_function(
    design: &ElaboratedDesign,
    inst: InstId,
    file_idx: usize,
    params: &[InterfaceDecl],
    decls: &[Decl],
    body: &[SeqStmt],
    fn_table: &HashMap<(InstId, Symbol), (u16, usize)>,
    assign_lookup: &HashMap<(ProcId, SigId, Span), u32>,
    is_multi_driver: &[bool],
    pools: &mut CompilePools,
) -> Option<CompiledFn> {
    let saved_wm = pools.mark();
    let mut c = Compiler::new(
        design,
        ProcId(0),
        inst,
        file_idx,
        fn_table,
        assign_lookup,
        is_multi_driver,
        pools,
    );
    let mut param_ranges = Vec::new();
    for p in params {
        let p_tm = p
            .subtype
            .type_mark
            .last()
            .map(|&s| design.interner.resolve(s))
            .unwrap_or("");
        let range = p
            .subtype
            .index_constraints
            .first()
            .and_then(|v| v.first())
            .and_then(|r| {
                if let RangeHir::Bounds { lhs, dir, rhs, .. } = r {
                    Some((
                        c.eval_static_int(*lhs)? as i16,
                        *dir == Dir::To,
                        c.eval_static_int(*rhs)? as i16,
                    ))
                } else {
                    None
                }
            });
        let p_vec_w = if let Some((l, d_to, r)) = range {
            Some(if d_to {
                (r as i32 - l as i32 + 1).max(0) as usize
            } else {
                (l as i32 - r as i32 + 1).max(0) as usize
            })
        } else if matches!(p_tm, "std_logic" | "std_ulogic" | "bit") {
            Some(1)
        } else {
            None
        };
        for &pn in &p.names {
            let slot = c.alloc_slot(Some(pn));
            if let Some(w) = p_vec_w {
                c.local_vec_widths.insert(slot, w);
            }
            if matches!(p_tm, "unsigned" | "u_unsigned" | "unresolved_unsigned") {
                c.unsigned_locals.insert(pn);
            }
            param_ranges.push(range);
        }
    }
    let n_params = param_ranges.len();

    for d in decls {
        match d {
            Decl::Variable {
                names,
                subtype,
                init,
                ..
            } => {
                if init.is_some() {
                    return None;
                }
                let tm = subtype
                    .type_mark
                    .last()
                    .map(|&s| design.interner.resolve(s))
                    .unwrap_or("");
                let signed = tm == "signed";
                let first_r = subtype.index_constraints.first().and_then(|v| v.first())?;
                if let RangeHir::Attr { expr, .. } = first_r
                    && let Expr::Attr { prefix, attr, .. } = c.hir().expr(*expr).kind
                        && design.interner.resolve(attr) == "range"
                            && let Expr::Name(ref_sym) = c.hir().expr(prefix).kind {
                                let &ref_slot = c.local_slots.get(&ref_sym)?;
                                let ref_w = c.local_vec_widths.get(&ref_slot).copied();
                                for &n in names {
                                    let slot = c.alloc_slot(Some(n));
                                    if let Some(w) = ref_w {
                                        c.local_vec_widths.insert(slot, w);
                                    }
                                    if matches!(tm, "unsigned" | "u_unsigned" | "unresolved_unsigned") {
                                        c.unsigned_locals.insert(n);
                                    }
                                    c.emit(Instr::InitVecFromRange {
                                        slot,
                                        ref_slot,
                                        signed,
                                    });
                                }
                                continue;
                            }
                return None;
            }
            _ => return None,
        }
    }

    if c.compile_seq_stmts(body).is_none() {
        c.pools.rollback(saved_wm);
        return None;
    }
    Some(CompiledFn {
        code: {
            let mut code = c.code;
            fuse_superinstrs(&mut code);
            code
        },
        n_params,
        n_locals: c.n_locals,
        param_ranges,
        label: String::new(),
        op_spans: c.op_spans,
    })
}

fn shadows_outer(design: &ElaboratedDesign, inst: InstId, sym: Symbol) -> bool {
    design.resolve_signal(inst, sym).is_some()
        || design.resolve_const(inst, sym).is_some()
        || design.resolve_enum(inst, sym).is_some()
        || !design.lookup_subprograms(inst, sym).is_empty()
}

fn is_vm_local_tm(tm: &str) -> bool {
    matches!(
        tm,
        "integer"
            | "natural"
            | "positive"
            | "boolean"
            | "std_logic"
            | "std_ulogic"
            | "bit"
            | "std_logic_vector"
            | "std_ulogic_vector"
            | "unsigned"
            | "signed"
    )
}

/// `FORKLINE_NO_L9_LIFT=1` disables the W6-4 vector-local lift (A/B and bisecting).
fn l9_lift_disabled() -> bool {
    static OFF: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *OFF.get_or_init(|| std::env::var_os("FORKLINE_NO_L9_LIFT").is_some())
}

fn is_logic_vec_tm(tm: &str) -> bool {
    matches!(
        tm,
        "std_logic_vector" | "std_ulogic_vector" | "unsigned" | "signed"
    )
}

fn vec_range_fits_vm(c: &Compiler, subtype: &SubtypeInd) -> bool {
    let Some(r) = subtype.index_constraints.first().and_then(|v| v.first()) else {
        return false;
    };
    let RangeHir::Bounds { lhs, dir, rhs, .. } = r else {
        return false;
    };
    let Some(l) = c.eval_static_int(*lhs) else {
        return false;
    };
    let Some(rv) = c.eval_static_int(*rhs) else {
        return false;
    };
    let len = if *dir == Dir::To {
        (rv - l + 1).max(0) as usize
    } else {
        (l - rv + 1).max(0) as usize
    };
    len <= 64
}

/// Wait-driven decls that must be interpreter-backed on their own: constants,
/// type marks the VM cannot hold, and logic vectors whose length is not static
/// or is wider than 64. `std_logic_vector` locals that *do* fit `Vec64` are
/// not included here; hybrid processes route those separately so 'Z' survives.
fn decl_forces_interp(c: &Compiler, d: &Decl) -> bool {
    if !c.allow_wait {
        return false;
    }
    match d {
        Decl::Constant { .. } => true,
        Decl::Variable {
            shared: false,
            subtype,
            ..
        } => {
            let tm = subtype
                .type_mark
                .last()
                .map(|&s| c.design.interner.resolve(s))
                .unwrap_or("");
            !is_vm_local_tm(tm) || (is_logic_vec_tm(tm) && !vec_range_fits_vm(c, subtype))
        }
        _ => false,
    }
}

/// A wait-driven `time` local with no initializer: candidate for a native `Int` fs slot.
fn is_native_time_decl(c: &Compiler, d: &Decl) -> bool {
    c.allow_wait
        && matches!(d, Decl::Variable { shared: false, subtype, init: None, .. }
            if subtype.index_constraints.is_empty() && subtype.range.is_none()
                && subtype.type_mark.len() == 1
                && c.design.interner.resolve(subtype.type_mark[0]) == "time")
}

/// `Some(false)` when `expr` is a logic-vector literal `Vec64` cannot hold
/// (`'Z','U','W','L','H','-'`). Other expressions are `None` (not a literal).
fn logic_vec_lit_fits_vm(c: &Compiler, expr_id: ExprId) -> Option<bool> {
    match &c.hir().expr(expr_id).kind {
        Expr::StringLit(s) => Some(VmVal::from_bin_str(s).is_some()),
        Expr::BitStringLit(s) => Some(simval_to_vmval(&parse_bit_string_literal(s)).is_some()),
        _ => None,
    }
}

/// `obj.method(...)` / `obj.method` whose prefix is a bare name.
fn protected_method_obj(hir: &FileHir, expr: ExprId) -> Option<Symbol> {
    match &hir.expr(expr).kind {
        Expr::IndexedOrCall { prefix, .. } => match &hir.expr(*prefix).kind {
            Expr::Selected { prefix: obj, .. } => match hir.expr(*obj).kind {
                Expr::Name(sym) => Some(sym),
                _ => None,
            },
            _ => None,
        },
        Expr::Selected { prefix, .. } => match hir.expr(*prefix).kind {
            Expr::Name(sym) => Some(sym),
            _ => None,
        },
        _ => None,
    }
}

/// Aggregate that is exactly `(others => e)`.
fn others_only_aggregate(hir: &FileHir, expr: ExprId) -> Option<ExprId> {
    let Expr::Aggregate(elems) = &hir.expr(expr).kind else {
        return None;
    };
    if elems.len() != 1 {
        return None;
    }
    let el = &elems[0];
    if el.choices.len() == 1 && matches!(el.choices[0], Choice::Others) {
        Some(el.value)
    } else {
        None
    }
}

/// `FORKLINE_VM_WHY=1`: print the span of each statement that made a compile fail.
fn vm_why(design: &ElaboratedDesign, stmt: &SeqStmt) {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if !*ON.get_or_init(|| std::env::var_os("FORKLINE_VM_WHY").is_some()) {
        return;
    }
    let sp = seq_stmt_span(stmt);
    // Name the design unit that holds the statement; the kernel has no file paths.
    let mut unit = String::from("?");
    for hir in &design.hir_files {
        if hir.file != sp.file {
            continue;
        }
        for u in &hir.units {
            if u.span.start <= sp.start && sp.end <= u.span.end {
                let r = |s: Symbol| design.interner.resolve(s).to_owned();
                unit = match &u.unit {
                    UnitKind::Entity(e) => format!("entity {}", r(e.name)),
                    UnitKind::Arch(a) => format!(
                        "architecture {} of {}",
                        r(a.name),
                        a.entity.last().map(|&s| r(s)).unwrap_or_default()
                    ),
                    UnitKind::Package(pk) => format!("package {}", r(pk.name)),
                    UnitKind::PackageBody(pb) => format!("package body {}", r(pb.name)),
                    _ => "other unit".to_owned(),
                };
                let off = sp.start - u.span.start;
                eprintln!(
                    "forkline vm-why: {unit} (file={:?}) bytes {}..{} (unit offset +{off})",
                    sp.file, sp.start, sp.end
                );
                return;
            }
        }
    }
    eprintln!("forkline vm-why: {unit} (file={:?}) bytes {}..{}", sp.file, sp.start, sp.end);
}

fn seq_stmt_span(stmt: &SeqStmt) -> Span {
    match stmt {
        SeqStmt::Wait { span, .. }
        | SeqStmt::SigAssign { span, .. }
        | SeqStmt::VarAssign { span, .. }
        | SeqStmt::Force { span, .. }
        | SeqStmt::Release { span, .. }
        | SeqStmt::If { span, .. }
        | SeqStmt::Case { span, .. }
        | SeqStmt::Loop { span, .. }
        | SeqStmt::Exit { span, .. }
        | SeqStmt::Next { span, .. }
        | SeqStmt::Return { span, .. }
        | SeqStmt::Assert { span, .. }
        | SeqStmt::Report { span, .. }
        | SeqStmt::Call { span, .. }
        | SeqStmt::Null { span } => *span,
    }
}

#[allow(clippy::too_many_arguments)]
fn compile_seq_proc(
    design: &ElaboratedDesign,
    proc: ProcId,
    inst: InstId,
    file_idx: usize,
    decls: &[Decl],
    body: &[SeqStmt],
    is_wait_driven: bool,
    fn_table: &HashMap<(InstId, Symbol), (u16, usize)>,
    assign_lookup: &HashMap<(ProcId, SigId, Span), u32>,
    cov: Option<&crate::coverage::CoveragePlan>,
    is_multi_driver: &[bool],
    pools: &mut CompilePools,
    sub_table: &SubTable,
) -> Option<CompiledProc> {
    let saved_wm = pools.mark();
    let mut c = Compiler::new(
        design,
        proc,
        inst,
        file_idx,
        fn_table,
        assign_lookup,
        is_multi_driver,
        pools,
    );
    c.sub_table = Some(sub_table);
    c.cov = cov;
    c.allow_wait = is_wait_driven;

    // `Vec64` only stores 0/1/X. Once any decl forces hybrid mode, interpreted
    // statements write locals back through `simval_to_vmval_opt`, which turns
    // 'Z','U','W','L','H','-' into 'X'. Keep those vectors in the interpreter.
    let will_hybrid = c.allow_wait
        && decls
            .iter()
            .any(|d| decl_forces_interp(&c, d) && !is_native_time_decl(&c, d));
    // W6-4: with exact 9-state sync, vector locals may stay in VM slots (the caller
    // keeps the result only if every instruction is 9-state exact).
    let lift = L9_LIFT.with(|f| f.get());
    let slv_interp = will_hybrid && !lift;
    // Native time slots only when no interpreted statement could read them.
    let native_time = !will_hybrid;

    let mut has_persistent_locals = false;
    let mut local_ranges: Vec<Option<(i64, i64)>> = Vec::new();
    let mut local_vec_lens: Vec<Option<u8>> = Vec::new();
    let mut local_range_names: Vec<Option<(Symbol, Symbol, bool)>> = Vec::new();
    for d in decls {
        match d {
            Decl::Variable {
                shared: false,
                names,
                subtype,
                init,
                ..
            } => {
                has_persistent_locals = true;
                let tm = subtype
                    .type_mark
                    .last()
                    .map(|&s| design.interner.resolve(s))
                    .unwrap_or("");
                if native_time && is_native_time_decl(&c, d) {
                    has_persistent_locals = true;
                    for &n in names {
                        let slot = c.alloc_slot(Some(n));
                        c.time_slots.insert(slot);
                        let sidx = slot as usize;
                        if local_ranges.len() <= sidx {
                            local_ranges.resize(sidx + 1, None);
                        }
                        if local_vec_lens.len() <= sidx {
                            local_vec_lens.resize(sidx + 1, None);
                        }
                        c.emit_const(VmVal::Int(0));
                        c.emit(Instr::StoreLocal(slot));
                    }
                    continue;
                }
                if will_hybrid && lift && is_logic_vec_tm(tm) && !decl_forces_interp(&c, d) {
                    L9_LIFTED_ANY.with(|f| f.set(true));
                }
                if decl_forces_interp(&c, d) || (slv_interp && is_logic_vec_tm(tm)) {
                    // A metalogic vector initializer used to fail `compile_expr` and
                    // drop the whole process onto EvalCtx. Keep that: once the
                    // process compiles, VM scalar `?<` collapses 'U' to 'X'.
                    if slv_interp && is_logic_vec_tm(tm)
                        && let Some(ie) = init
                        && logic_vec_lit_fits_vm(&c, *ie) == Some(false)
                    {
                        c.pools.rollback(saved_wm);
                        return None;
                    }
                    if !c.mark_interp_names(names) {
                        c.pools.rollback(saved_wm);
                        return None;
                    }
                    c.record_int_arrs(names, subtype);
                    if let Some(&ts) = subtype.type_mark.last()
                        && design.protected_bodies.contains_key(&ts)
                    {
                        for &n in names {
                            c.prot_locals.insert(n, ts);
                        }
                    }
                    continue;
                }
                let scalar_range = if matches!(tm, "integer" | "natural" | "positive") {
                    if let Some(RangeHir::Bounds { lhs, rhs, .. }) = subtype.range {
                        let l = c.eval_static_int(lhs)?;
                        let r = c.eval_static_int(rhs)?;
                        Some((l.min(r), l.max(r)))
                    } else {
                        match tm {
                            "natural" => Some((0, i32::MAX as i64)),
                            "positive" => Some((1, i32::MAX as i64)),
                            "integer" => Some((i32::MIN as i64, i32::MAX as i64)),
                            _ => None,
                        }
                    }
                } else {
                    None
                };
                let mut vec_len_opt: Option<u8> = None;
                let mut static_bit_w: Option<usize> = None;
                let default_val = match tm {
                    "integer" | "natural" | "positive" => {
                        // Wait-driven hybrid procs share the kernel's T'left default
                        // (`integer` → `i32::MIN`). Sensitivity procs keep the historical 0.
                        let def = if c.allow_wait && tm == "integer" && subtype.range.is_none() {
                            i32::MIN as i64
                        } else {
                            match scalar_range {
                                Some((lo, hi)) if 0 < lo || 0 > hi => lo,
                                _ => 0,
                            }
                        };
                        VmVal::Int(def)
                    }
                    "boolean" => VmVal::Bool(false),
                    "std_logic" | "std_ulogic" | "bit" => {
                        static_bit_w = Some(1);
                        if c.allow_wait && tm == "bit" {
                            VmVal::Logic(Logic9::Zero)
                        } else {
                            VmVal::Logic(Logic9::U)
                        }
                    }
                    "std_logic_vector" | "std_ulogic_vector" | "unsigned" | "signed" => {
                        let signed = tm == "signed";
                        let r = subtype.index_constraints.first().and_then(|v| v.first())?;
                        let RangeHir::Bounds { lhs, dir, rhs, .. } = r else {
                            c.pools.rollback(saved_wm);
                            return None;
                        };
                        let l = c.eval_static_int(*lhs)?;
                        let rv = c.eval_static_int(*rhs)?;
                        let len = if *dir == Dir::To {
                            (rv - l + 1).max(0) as usize
                        } else {
                            (l - rv + 1).max(0) as usize
                        };
                        if len > 64 {
                            c.pools.rollback(saved_wm);
                            return None;
                        }
                        vec_len_opt = Some(len as u8);
                        static_bit_w = Some(len);
                        VmVal::Vec64 { w9: 0,
                            val: 0,
                            xmask: mask_bits(len as u8),
                            len: len as u8,
                            left: l as i16,
                            dir_to: *dir == Dir::To,
                            signed,
                        }
                    }
                    _ => {
                        c.pools.rollback(saved_wm);
                        return None;
                    }
                };
                for &n in names {
                    let slot = c.alloc_slot(Some(n));
                    if let Some(fam) = tm_family(tm) {
                        c.slot_family.insert(slot, fam);
                    }
                    if let Some(w) = static_bit_w {
                        c.local_vec_widths.insert(slot, w);
                    }
                    if matches!(tm, "unsigned" | "u_unsigned" | "unresolved_unsigned") {
                        c.unsigned_locals.insert(n);
                    }
                    let sidx = slot as usize;
                    if local_ranges.len() <= sidx {
                        local_ranges.resize(sidx + 1, None);
                    }
                    if local_vec_lens.len() <= sidx {
                        local_vec_lens.resize(sidx + 1, None);
                    }
                    local_ranges[sidx] = scalar_range;
                    if scalar_range.is_some()
                        && let Some(&ts) = subtype.type_mark.last()
                    {
                        if local_range_names.len() <= sidx {
                            local_range_names.resize(sidx + 1, None);
                        }
                        local_range_names[sidx] = Some((ts, n, false));
                    }
                    local_vec_lens[sidx] = vec_len_opt;
                    // Always seed the typed default first so `(others => ...)` initializers
                    // know the variable's width, range, direction, and signedness!
                    c.emit_const(default_val);
                    c.emit(Instr::StoreLocal(slot));
                    if lift && init.is_none() && vec_len_opt.is_some() {
                        // Exact default 'U' lanes (the typed default above holds 'X').
                        c.emit_const(VmVal::OthersLogic(Logic9::U));
                        c.emit(Instr::StoreLocal(slot));
                    }
                    if let Some(ie) = init {
                        if c.compile_expr(*ie).is_none() {
                            c.pools.rollback(saved_wm);
                            return None;
                        }
                        c.emit(Instr::StoreLocal(slot));
                    }
                }
            }
            Decl::Constant { names, .. } if decl_forces_interp(&c, d) => {
                if !c.mark_interp_names(names) {
                    c.pools.rollback(saved_wm);
                    return None;
                }
                has_persistent_locals = true;
                continue;
            }
            _ => {
                c.pools.rollback(saved_wm);
                return None;
            }
        }
    }

    let body_start_pc = c.code.len() as u32;
    if c.compile_seq_stmts(body).is_none() {
        c.pools.rollback(saved_wm);
        return None;
    }
    let has_report_eval = c
        .code
        .iter()
        .any(|i| {
            matches!(
                i,
                Instr::ReportEval(_)
                    | Instr::CallInterpProc(_)
                    | Instr::InterpStmt(_)
                    | Instr::InterpExpr(_)
                    | Instr::InterpCallWait(_)
            )
        });
    if has_report_eval && !c.time_slots.is_empty() {
        // Interpreter syncs would see the fs count as an integer, not a time.
        c.pools.rollback(saved_wm);
        return None;
    }
    let local_names: Vec<(u16, Symbol)> = if has_report_eval {
        c.local_slots
            .iter()
            .map(|(&sym, &slot)| (slot, sym))
            .collect()
    } else {
        Vec::new()
    };
    Some(
        CompiledProc::from_parts(
            design,
            c.code,
            c.n_locals,
            is_wait_driven,
            has_persistent_locals,
            body_start_pc,
            local_names,
        )
        .with_local_bounds(local_ranges, local_vec_lens)
        .with_diag(local_range_names, std::mem::take(&mut c.span_marks))
        .with_op_spans(std::mem::take(&mut c.op_spans)),
    )
}

#[allow(clippy::too_many_arguments)]
fn compile_conc_sig_assign(
    design: &ElaboratedDesign,
    proc: ProcId,
    inst: InstId,
    file_idx: usize,
    span: Span,
    target: ExprId,
    waveforms: &[CondWaveform],
    fn_table: &HashMap<(InstId, Symbol), (u16, usize)>,
    assign_lookup: &HashMap<(ProcId, SigId, Span), u32>,
    is_multi_driver: &[bool],
    pools: &mut CompilePools,
    sub_table: &SubTable,
) -> Option<CompiledProc> {
    let saved_wm = pools.mark();
    let mut c = Compiler::new(
        design,
        proc,
        inst,
        file_idx,
        fn_table,
        assign_lookup,
        is_multi_driver,
        pools,
    );
    c.sub_table = Some(sub_table);
    if c.compile_sig_assign(target, waveforms, span).is_none() {
        c.pools.rollback(saved_wm);
        return None;
    }
    Some(CompiledProc::from_parts(
        design,
        c.code,
        c.n_locals,
        false,
        false,
        0,
        Vec::new(),
    ))
}

#[allow(clippy::too_many_arguments)]
fn compile_conc_selected(
    design: &ElaboratedDesign,
    proc: ProcId,
    inst: InstId,
    file_idx: usize,
    span: Span,
    selector: ExprId,
    target: ExprId,
    alts: &[SelectedWaveform],
    fn_table: &HashMap<(InstId, Symbol), (u16, usize)>,
    assign_lookup: &HashMap<(ProcId, SigId, Span), u32>,
    is_multi_driver: &[bool],
    pools: &mut CompilePools,
    sub_table: &SubTable,
) -> Option<CompiledProc> {
    let saved_wm = pools.mark();
    let mut c = Compiler::new(
        design,
        proc,
        inst,
        file_idx,
        fn_table,
        assign_lookup,
        is_multi_driver,
        pools,
    );
    c.sub_table = Some(sub_table);
    let Expr::Name(sym) = c.hir().expr(target).kind else {
        c.pools.rollback(saved_wm);
        return None;
    };
    let Some(sid) = design.resolve_signal(inst, sym) else {
        c.pools.rollback(saved_wm);
        return None;
    };
    if !c.sig_fits_vm(sid) {
        c.pools.rollback(saved_wm);
        return None;
    }
    if c.compile_expr(selector).is_none() {
        c.pools.rollback(saved_wm);
        return None;
    }
    let assign = c.lookup_assign(sid, span);
    let mut end_jumps = Vec::new();
    for alt in alts {
        let Some(val_e) = alt.value else {
            c.pools.rollback(saved_wm);
            return None;
        };
        if alt.choices.iter().any(|ch| matches!(ch, Choice::Others)) {
            c.emit(Instr::Pop);
            if c.compile_expr(val_e).is_none() {
                c.pools.rollback(saved_wm);
                return None;
            }
            c.emit_store_sig(sid, 0, assign, c.hir().expr(val_e).span);
            end_jumps.push(c.emit(Instr::Jump(0)));
            continue;
        }
        let mut body_jumps = Vec::new();
        for ch in &alt.choices {
            let Choice::Expr(ce) = ch else {
                c.pools.rollback(saved_wm);
                return None;
            };
            let Some(cv) = c.eval_choice_const(*ce) else {
                c.pools.rollback(saved_wm);
                return None;
            };
            c.emit_case_eq_const(cv);
            body_jumps.push(c.emit(Instr::JumpIfTrue(0)));
        }
        let skip = c.emit(Instr::Jump(0));
        let bpc = c.code.len();
        for bj in body_jumps {
            c.patch_jump(bj, bpc);
        }
        c.emit(Instr::Pop);
        if c.compile_expr(val_e).is_none() {
            c.pools.rollback(saved_wm);
            return None;
        }
        c.emit_store_sig(sid, 0, assign, c.hir().expr(val_e).span);
        end_jumps.push(c.emit(Instr::Jump(0)));
        let npc = c.code.len();
        c.patch_jump(skip, npc);
    }
    c.emit(Instr::Pop);
    let end_pc = c.code.len();
    for j in end_jumps {
        c.patch_jump(j, end_pc);
    }
    Some(CompiledProc::from_parts(
        design,
        c.code,
        c.n_locals,
        false,
        false,
        0,
        Vec::new(),
    ))
}

#[allow(clippy::too_many_arguments)]
fn compile_port_assign(
    design: &ElaboratedDesign,
    proc: ProcId,
    dst_sig: SigId,
    src_inst: InstId,
    src_file_idx: usize,
    src_expr: ExprId,
    fn_table: &HashMap<(InstId, Symbol), (u16, usize)>,
    assign_lookup: &HashMap<(ProcId, SigId, Span), u32>,
    port_assign_lookup: &HashMap<(ProcId, SigId), u32>,
    is_multi_driver: &[bool],
    pools: &mut CompilePools,
    sub_table: &SubTable,
) -> Option<CompiledProc> {
    let saved_wm = pools.mark();
    let mut c = Compiler::new(
        design,
        proc,
        src_inst,
        src_file_idx,
        fn_table,
        assign_lookup,
        is_multi_driver,
        pools,
    );
    c.sub_table = Some(sub_table);
    c.port_ctx = true;
    if !c.sig_fits_vm(dst_sig) || c.compile_expr(src_expr).is_none() {
        c.pools.rollback(saved_wm);
        return None;
    }
    let assign = port_assign_lookup
        .get(&(proc, dst_sig))
        .copied()
        .unwrap_or(crate::provenance::NO_ASSIGN);
    c.emit_store_sig(dst_sig, 0, assign, c.hir().expr(src_expr).span);
    Some(CompiledProc::from_parts(
        design,
        c.code,
        c.n_locals,
        false,
        false,
        0,
        Vec::new(),
    ))
}

// =============================================================================
// 64-bit native CPU operators on 24-byte Copy VmVal
// =============================================================================

fn const_to_vmval(cv: &ConstVal) -> Option<VmVal> {
    match cv {
        ConstVal::Int(n) => Some(VmVal::Int(*n)),
        ConstVal::Real(r) => Some(VmVal::Real(r.to_bits())),
        ConstVal::Bool(b) => Some(VmVal::Bool(*b)),
        ConstVal::Enum { idx, .. } => Some(VmVal::Enum(*idx as u32)),
        ConstVal::Bits(s) => crate::value::SimVal::from_bin_str(s, false)
            .and_then(|sv| simval_to_vmval(&sv)),
        ConstVal::Logic(c) => vm_char_lit(*c).map(VmVal::Logic),
        _ => None,
    }
}

fn simval_to_vmval(sv: &crate::value::SimVal) -> Option<VmVal> {
    match sv {
        crate::value::SimVal::Logic(l) => Some(VmVal::Logic(*l)),
        crate::value::SimVal::Bool(b) => Some(VmVal::Bool(*b)),
        crate::value::SimVal::Int(n) => Some(VmVal::Int(*n)),
        crate::value::SimVal::Enum(idx, _) => Some(VmVal::Enum(*idx as u32)),
        crate::value::SimVal::LogicVec {
            bits,
            left,
            dir,
            signed,
            ..
        } if bits.len() <= 64 => {
            let mut val = 0u64;
            let mut xmask = 0u64;
            for &b in bits.iter() {
                val <<= 1;
                xmask <<= 1;
                match b {
                    Logic9::Zero => {}
                    Logic9::One => val |= 1,
                    Logic9::X => xmask |= 1,
                    _ => return None,
                }
            }
            Some(VmVal::Vec64 { w9: 0,
                val,
                xmask,
                len: bits.len() as u8,
                left: *left as i16,
                dir_to: *dir == Dir::To,
                signed: *signed,
            })
        }
        _ => None,
    }
}

#[inline(always)]
fn vm_unary(op: UnaryOp, rv: VmVal) -> VmVal {
    match (op, rv) {
        (UnaryOp::Plus, v) => v,
        (UnaryOp::Minus, VmVal::Int(n)) => VmVal::Int(n.wrapping_neg()),
        (
            UnaryOp::Minus,
            VmVal::Vec64 { w9: _,
                val,
                xmask,
                len,
                left,
                dir_to,
                signed,
            },
        ) => {
            let m = mask_bits(len);
            let (nv, nx) = if xmask != 0 {
                (0, m)
            } else {
                (val.wrapping_neg() & m, 0)
            };
            VmVal::Vec64 { w9: 0,
                val: nv,
                xmask: nx,
                len,
                left,
                dir_to,
                signed,
            }
        }
        (UnaryOp::Abs, VmVal::Int(n)) => VmVal::Int(n.wrapping_abs()),
        (UnaryOp::Minus, VmVal::Real(b)) => VmVal::Real((-f64::from_bits(b)).to_bits()),
        (UnaryOp::Abs, VmVal::Real(b)) => VmVal::Real(f64::from_bits(b).abs().to_bits()),
        (
            UnaryOp::Abs,
            VmVal::Vec64 { w9: _,
                val,
                xmask,
                len,
                left,
                dir_to,
                signed,
            },
        ) => {
            let m = mask_bits(len);
            let (nv, nx) = if xmask != 0 {
                (0, m)
            } else if signed && len > 0 && ((val >> (len - 1)) & 1) != 0 {
                (val.wrapping_neg() & m, 0)
            } else {
                (val & m, 0)
            };
            VmVal::Vec64 { w9: 0,
                val: nv,
                xmask: nx,
                len,
                left,
                dir_to,
                signed,
            }
        }
        (UnaryOp::Not, VmVal::Bool(b)) => VmVal::Bool(!b),
        (UnaryOp::Not, VmVal::Logic(l)) => VmVal::Logic(l.not()),
        (
            UnaryOp::Not,
            VmVal::Vec64 { w9: _,
                val,
                xmask,
                len,
                left,
                dir_to,
                signed,
            },
        ) => {
            let m = mask_bits(len);
            VmVal::Vec64 { w9: 0,
                val: (!val) & (!xmask) & m,
                xmask,
                len,
                left,
                dir_to,
                signed,
            }
        }
        (UnaryOp::RedXor, VmVal::Vec64 { val, xmask, len, .. }) => {
            let m = mask_bits(len);
            if (xmask & m) != 0 {
                VmVal::Logic(Logic9::X)
            } else if (val & m).count_ones() & 1 != 0 {
                VmVal::Logic(Logic9::One)
            } else {
                VmVal::Logic(Logic9::Zero)
            }
        }
        (UnaryOp::RedXnor, VmVal::Vec64 { val, xmask, len, .. }) => {
            let m = mask_bits(len);
            if (xmask & m) != 0 {
                VmVal::Logic(Logic9::X)
            } else if (val & m).count_ones() & 1 != 0 {
                VmVal::Logic(Logic9::Zero)
            } else {
                VmVal::Logic(Logic9::One)
            }
        }
        (UnaryOp::RedAnd, VmVal::Vec64 { val, xmask, len, .. }) => {
            let m = mask_bits(len);
            if ((!val) & (!xmask) & m) != 0 {
                VmVal::Logic(Logic9::Zero)
            } else if (xmask & m) != 0 {
                VmVal::Logic(Logic9::X)
            } else {
                VmVal::Logic(Logic9::One)
            }
        }
        (UnaryOp::RedNand, VmVal::Vec64 { val, xmask, len, .. }) => {
            let m = mask_bits(len);
            if ((!val) & (!xmask) & m) != 0 {
                VmVal::Logic(Logic9::One)
            } else if (xmask & m) != 0 {
                VmVal::Logic(Logic9::X)
            } else {
                VmVal::Logic(Logic9::Zero)
            }
        }
        (UnaryOp::RedOr, VmVal::Vec64 { val, xmask, len, .. }) => {
            let m = mask_bits(len);
            if (val & m) != 0 {
                VmVal::Logic(Logic9::One)
            } else if (xmask & m) != 0 {
                VmVal::Logic(Logic9::X)
            } else {
                VmVal::Logic(Logic9::Zero)
            }
        }
        (UnaryOp::RedNor, VmVal::Vec64 { val, xmask, len, .. }) => {
            let m = mask_bits(len);
            if (val & m) != 0 {
                VmVal::Logic(Logic9::Zero)
            } else if (xmask & m) != 0 {
                VmVal::Logic(Logic9::X)
            } else {
                VmVal::Logic(Logic9::One)
            }
        }
        (UnaryOp::Cond, v) => VmVal::Bool(v.to_bool()),
        (_, v) => v,
    }
}

#[inline(always)]
fn vm_values_equal(a: VmVal, b: VmVal) -> bool {
    match (a, b) {
        (VmVal::Logic(x), VmVal::Logic(y)) => x == y,
        (VmVal::Bool(x), VmVal::Bool(y)) => x == y,
        (VmVal::Int(x), VmVal::Int(y)) => x == y,
        (VmVal::Real(x), VmVal::Real(y)) => f64::from_bits(x) == f64::from_bits(y),
        (VmVal::Enum(x), VmVal::Enum(y)) => x == y,
        (
            VmVal::Vec64 {
                val: av,
                xmask: ax,
                len: al,
                ..
            },
            VmVal::Vec64 {
                val: bv,
                xmask: bx,
                len: bl,
                ..
            },
        ) => al == bl && ax == bx && av == bv,
        (VmVal::Vec64 { .. }, VmVal::Int(n)) | (VmVal::Int(n), VmVal::Vec64 { .. }) => {
            let v = if matches!(a, VmVal::Vec64 { .. }) { a } else { b };
            v.to_int() == Some(n)
        }
        _ => a == b,
    }
}

#[inline(always)]
fn logic_to_bit(l: Logic9) -> (u64, u64) {
    match l {
        Logic9::Zero | Logic9::L => (0, 0),
        Logic9::One | Logic9::H => (1, 0),
        _ => (0, 1),
    }
}

#[inline(always)]
fn vm_shift_rotate(op: BinaryOp, lv: VmVal, rv: VmVal) -> VmVal {
    let VmVal::Vec64 { w9: _,
        val,
        xmask,
        len,
        left,
        dir_to,
        signed,
    } = lv
    else {
        return lv;
    };
    let m = mask_bits(len);
    let Some(n) = rv.to_int() else {
        return VmVal::Vec64 { w9: 0,
            val: 0,
            xmask: m,
            len,
            left,
            dir_to,
            signed,
        };
    };
    let av = val & m;
    let ax = xmask & m;
    if len == 0 || n == 0 {
        return VmVal::Vec64 { w9: 0,
            val: av,
            xmask: ax,
            len,
            left,
            dir_to,
            signed,
        };
    }
    let (eff_op, k) = if n < 0 {
        let rev = match op {
            BinaryOp::Sll => BinaryOp::Srl,
            BinaryOp::Srl => BinaryOp::Sll,
            BinaryOp::Sla => BinaryOp::Sra,
            BinaryOp::Sra => BinaryOp::Sla,
            BinaryOp::Rol => BinaryOp::Ror,
            BinaryOp::Ror => BinaryOp::Rol,
            other => other,
        };
        (rev, n.unsigned_abs())
    } else {
        (op, n as u64)
    };
    let (nv, nx) = match eff_op {
        BinaryOp::Sll => {
            if k >= len as u64 {
                (0, 0)
            } else {
                let sh = k as u32;
                (
                    av.checked_shl(sh).unwrap_or(0) & m,
                    ax.checked_shl(sh).unwrap_or(0) & m,
                )
            }
        }
        BinaryOp::Srl => {
            if k >= len as u64 {
                (0, 0)
            } else {
                let sh = k as u32;
                (
                    av.checked_shr(sh).unwrap_or(0),
                    ax.checked_shr(sh).unwrap_or(0),
                )
            }
        }
        BinaryOp::Sla => {
            // IEEE 1076-2008: numeric_std `signed` `sla` fills '0' (SHIFT_LEFT);
            // `bit_vector`/`std_logic_vector` replicates original rightmost bit (LSB, bit 0).
            let fv = if signed { 0 } else { av & 1 };
            let fx = if signed { 0 } else { ax & 1 };
            if k >= len as u64 {
                (if fv != 0 { m } else { 0 }, if fx != 0 { m } else { 0 })
            } else {
                let sh = k as u32;
                let fill_m = mask_bits(k as u8);
                (
                    ((av << sh) | if fv != 0 { fill_m } else { 0 }) & m,
                    ((ax << sh) | if fx != 0 { fill_m } else { 0 }) & m,
                )
            }
        }
        BinaryOp::Sra => {
            // Replicate original leftmost bit (MSB, bit len - 1) into vacated left positions.
            let msb = (len - 1) as u32;
            let fv = (av >> msb) & 1;
            let fx = (ax >> msb) & 1;
            if k >= len as u64 {
                (if fv != 0 { m } else { 0 }, if fx != 0 { m } else { 0 })
            } else {
                let sh = k as u32;
                let top_m = m & !mask_bits(len - k as u8);
                (
                    (av >> sh) | if fv != 0 { top_m } else { 0 },
                    (ax >> sh) | if fx != 0 { top_m } else { 0 },
                )
            }
        }
        BinaryOp::Rol => {
            let r = (k % (len as u64)) as u32;
            if r == 0 {
                (av, ax)
            } else {
                let comp = len as u32 - r;
                (
                    ((av << r) | (av >> comp)) & m,
                    ((ax << r) | (ax >> comp)) & m,
                )
            }
        }
        BinaryOp::Ror => {
            let r = (k % (len as u64)) as u32;
            if r == 0 {
                (av, ax)
            } else {
                let comp = len as u32 - r;
                (
                    ((av >> r) | (av << comp)) & m,
                    ((ax >> r) | (ax << comp)) & m,
                )
            }
        }
        _ => (av, ax),
    };
    VmVal::Vec64 { w9: 0,
        val: nv,
        xmask: nx,
        len,
        left,
        dir_to,
        signed,
    }
}

/// Expand a scalar `Logic9` fill value into `(val, xmask)` bitmasks of width `len`.
#[inline(always)]
fn vm_fill_logic_bits(bit: Logic9, len: u8) -> (u64, u64) {
    let m = mask_bits(len);
    match bit {
        Logic9::Zero | Logic9::L => (0, 0),
        Logic9::One | Logic9::H => (m, 0),
        _ => (0, m),
    }
}

/// Element-wise IEEE 1164 bitwise binary operator over 64-bit packed `(val, xmask)` vectors.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn vm_vec64_bitwise(
    op: BinaryOp,
    av: u64,
    ax: u64,
    bv: u64,
    bx: u64,
    len: u8,
    left: i16,
    dir_to: bool,
    signed: bool,
) -> VmVal {
    let m = mask_bits(len);
    let (nv, nx) = match op {
        BinaryOp::And => {
            let zero_a = (!av) & (!ax) & m;
            let zero_b = (!bv) & (!bx) & m;
            let x = (ax | bx) & !(zero_a | zero_b) & m;
            ((av & bv) & !x & m, x)
        }
        BinaryOp::Or => {
            let x = (ax | bx) & !(av | bv) & m;
            ((av | bv) & !x & m, x)
        }
        BinaryOp::Xor => {
            let x = (ax | bx) & m;
            ((av ^ bv) & !x & m, x)
        }
        BinaryOp::Nand => {
            let zero_a = (!av) & (!ax) & m;
            let zero_b = (!bv) & (!bx) & m;
            let x = (ax | bx) & !(zero_a | zero_b) & m;
            ((!(av & bv)) & !x & m, x)
        }
        BinaryOp::Nor => {
            let x = (ax | bx) & !(av | bv) & m;
            ((!(av | bv)) & !x & m, x)
        }
        BinaryOp::Xnor => {
            let x = (ax | bx) & m;
            ((!(av ^ bv)) & !x & m, x)
        }
        _ => (0, m),
    };
    VmVal::Vec64 { w9: 0,
        val: nv,
        xmask: nx,
        len,
        left,
        dir_to,
        signed,
    }
}

/// `LoadField` semantics (cache first, then the interpreter's field map).
#[inline(always)]
fn vm_load_field(prog: &CompiledProgram, state: &mut SimState, idx: u16) -> Option<VmVal> {
    let Some(&oid) = state.vm_obj_stack.last() else {
        state.report_runtime_error("bytecode VM: protected object not found");
        return None;
    };
    let Some(obj) = state.protected.get_mut(oid) else {
        state.report_runtime_error("bytecode VM: protected object not found");
        return None;
    };
    let i = idx as usize;
    if let Some(&(v, _, _)) = obj.vm_fields.get(i)
        && v != VmVal::Null
    {
        return Some(v);
    }
    let sym = prog.prot_fields[i];
    let Some(v) = obj.fields.get(&sym).and_then(simval_to_vmval_opt) else {
        state.report_runtime_error("bytecode VM: protected field unreadable");
        return None;
    };
    if obj.vm_fields.len() <= i {
        obj.vm_fields.resize(i + 1, (VmVal::Null, sym, false));
    }
    obj.vm_fields[i] = (v, sym, false);
    Some(v)
}

#[cold]
#[inline(never)]
fn numeric_std_cmp_warn_vm(state: &mut SimState, op: BinaryOp, lv: VmVal, rv: VmVal) {
    if !matches!(
        op,
        BinaryOp::Eq
            | BinaryOp::Neq
            | BinaryOp::Lt
            | BinaryOp::Le
            | BinaryOp::Gt
            | BinaryOp::Ge
    ) {
        return;
    }
    let is_null = |v: VmVal| matches!(v, VmVal::Vec64 { len: 0, .. });
    let is_meta = |v: VmVal| match v {
        VmVal::Vec64 { xmask, len, .. } if len > 0 => (xmask & mask_bits(len)) != 0,
        _ => false,
    };
    let vecish = matches!(lv, VmVal::Vec64 { .. }) || matches!(rv, VmVal::Vec64 { .. });
    if !vecish {
        return;
    }
    let null = is_null(lv) || is_null(rv);
    let meta = !null && (is_meta(lv) || is_meta(rv));
    if !null && !meta {
        return;
    }
    let kind = if null { "null argument" } else { "metavalue" };
    state.report_warning(format!(
        "NUMERIC_STD.{}: {kind} detected, returning FALSE",
        op.operator_symbol()
    ));
}

/// `exec_binary` failed: report an integer overflow with NVC wording and the
/// expression snippet from the compile-time `op_spans` table. Never re-runs the
/// process: a fallback would repeat side effects (file writes, etc.) the VM already did.
#[cold]
#[inline(never)]
fn vm_binary_fail_cold(
    state: &mut SimState,
    prog: &CompiledProgram,
    compiled: &CompiledProc,
    code: &[Instr],
    pc: usize,
) {
    let Some((op, a, b)) = state.vm_int_overflow.take() else { return };
    let msg = crate::eval::int_op_error_msg(op, a, b);
    let span = op_span_at(prog, compiled, code, pc);
    if span == forkline_base::Span::DUMMY {
        state.report_runtime_error(msg);
    } else {
        state.report_runtime_error_at(msg, span);
    }
}

/// Span of the binary expression that overflowed at `pc`. Fused heads keep the
/// original `Binary` at `pc + 2`, which is where the compiler recorded the span.
fn op_span_at(
    prog: &CompiledProgram,
    compiled: &CompiledProc,
    code: &[Instr],
    pc: usize,
) -> forkline_base::Span {
    let spans = if std::ptr::eq(code, compiled.code.as_slice()) {
        compiled.op_spans.as_slice()
    } else {
        prog.funcs
            .iter()
            .find(|f| std::ptr::eq(code, f.code.as_slice()))
            .map(|f| f.op_spans.as_slice())
            .unwrap_or(&[])
    };
    let key = match code.get(pc) {
        Some(Instr::BinLC { .. } | Instr::BinLL { .. } | Instr::BinFC { .. } | Instr::BinLCS { .. }) => {
            pc as u32 + 2
        }
        _ => pc as u32,
    };
    match spans.binary_search_by_key(&key, |(p, _)| *p) {
        Ok(i) => spans[i].1,
        Err(_) => forkline_base::Span::DUMMY,
    }
}

/// One `Binary` step: strict-mode checks, an `Int`/`Int` fast path, then `vm_binary`.
/// `None` means a runtime error was reported, or an overflow is pending in
/// `state.vm_int_overflow` for `vm_binary_fail_cold` to report with a snippet.
#[inline(always)]
fn exec_binary(state: &mut SimState, op: BinaryOp, lv: VmVal, rv: VmVal) -> Option<VmVal> {
    if state.strict_runtime {
        let is_div0 = matches!(op, BinaryOp::Div | BinaryOp::Rem | BinaryOp::Mod)
            && !matches!(lv, VmVal::Vec64 { len: 0, .. })
            && match rv {
                VmVal::Int(0) => true,
                VmVal::Real(b) => op == BinaryOp::Div && f64::from_bits(b) == 0.0,
                VmVal::Vec64 {
                    val, xmask, len, ..
                } if len > 0 => {
                    let m = mask_bits(len);
                    (xmask & m) == 0 && (val & m) == 0
                }
                _ => false,
            };
        if is_div0 {
            state.report_runtime_error("division or modulo by zero");
            return None;
        } else if let (VmVal::Int(a), VmVal::Int(b)) = (lv, rv)
            && crate::eval::check_i32_binary(op, a, b).is_none() {
                state.vm_int_overflow = Some((op, a, b));
                return None;
            }
    }
    let r = match (lv, rv) {
        (VmVal::Int(a), VmVal::Int(b)) => match int_binary_fast(op, a, b) {
            Some(v) => v,
            None => vm_binary(op, lv, rv),
        },
        _ => {
            if state.numeric_std_warn {
                numeric_std_cmp_warn_vm(state, op, lv, rv);
            }
            if state.l9_live || op == BinaryOp::Concat {
                l9_binary_maybe(state, op, lv, rv)
            } else {
                vm_binary(op, lv, rv)
            }
        }
    };
    if r == VmVal::Null
        && (matches!(lv, VmVal::Real(_) | VmVal::Ext(_))
            || matches!(rv, VmVal::Real(_) | VmVal::Ext(_)))
    {
        state.report_runtime_error(format!(
            "bytecode VM: unsupported operation {} on real/by-reference operands",
            op.operator_symbol()
        ));
        return None;
    }
    Some(r)
}

/// `Int` op `Int` results identical to `vm_binary` for the common operators.
#[inline(always)]
fn int_binary_fast(op: BinaryOp, a: i64, b: i64) -> Option<VmVal> {
    Some(match op {
        BinaryOp::Add => VmVal::Int(a.wrapping_add(b)),
        BinaryOp::Sub => VmVal::Int(a.wrapping_sub(b)),
        BinaryOp::Mul => VmVal::Int(a.wrapping_mul(b)),
        BinaryOp::Div if b != 0 => VmVal::Int(a.wrapping_div(b)),
        BinaryOp::Rem if b != 0 => VmVal::Int(a.wrapping_rem(b)),
        BinaryOp::Mod if b != 0 => {
            let r = a.wrapping_rem(b);
            VmVal::Int(if r != 0 && ((r < 0) != (b < 0)) { r.wrapping_add(b) } else { r })
        }
        BinaryOp::Eq => VmVal::Bool(a == b),
        BinaryOp::Neq => VmVal::Bool(a != b),
        BinaryOp::Lt => VmVal::Bool(a < b),
        BinaryOp::Le => VmVal::Bool(a <= b),
        BinaryOp::Gt => VmVal::Bool(a > b),
        BinaryOp::Ge => VmVal::Bool(a >= b),
        _ => return None,
    })
}

/// Peephole: mark `LoadLocal; PushConst; Binary` and `LoadLocal; LoadLocal; Binary`
/// runs with a fused head instruction. The tail instructions are kept in place.
pub(crate) fn fuse_superinstrs(code: &mut [Instr]) {
    if std::env::var_os("FORKLINE_NO_FUSE").is_some() {
        return;
    }
    let mut i = 0;
    while i + 2 < code.len() {
        if i + 3 < code.len()
            && let (Instr::LoadLocal(slot), Instr::PushConst(cidx), Instr::Binary(op), Instr::StoreLocal(dst)) =
                (code[i], code[i + 1], code[i + 2], code[i + 3])
        {
            code[i] = Instr::BinLCS { slot, dst, cidx, op };
            i += 4;
            continue;
        }
        match (code[i], code[i + 1], code[i + 2]) {
            (Instr::LoadField(field), Instr::PushConst(cidx), Instr::Binary(op)) => {
                code[i] = Instr::BinFC { field, cidx, op };
                i += 3;
            }
            (Instr::LoadLocal(slot), Instr::PushConst(cidx), Instr::Binary(op)) => {
                code[i] = Instr::BinLC { slot, cidx, op };
                i += 3;
            }
            (Instr::LoadLocal(a), Instr::LoadLocal(b), Instr::Binary(op)) => {
                code[i] = Instr::BinLL { a, b, op };
                i += 3;
            }
            _ => i += 1,
        }
    }
}

#[inline(always)]
fn vm_binary(op: BinaryOp, lv: VmVal, rv: VmVal) -> VmVal {
    if let (VmVal::Real(ab), VmVal::Real(bb)) = (lv, rv) {
        let (a, b) = (f64::from_bits(ab), f64::from_bits(bb));
        let r = |x: f64| VmVal::Real(x.to_bits());
        return match op {
            BinaryOp::Add => r(a + b),
            BinaryOp::Sub => r(a - b),
            BinaryOp::Mul => r(a * b),
            BinaryOp::Div => r(a / b),
            BinaryOp::Eq => VmVal::Bool(a == b),
            BinaryOp::Neq => VmVal::Bool(a != b),
            BinaryOp::Lt => VmVal::Bool(a < b),
            BinaryOp::Le => VmVal::Bool(a <= b),
            BinaryOp::Gt => VmVal::Bool(a > b),
            BinaryOp::Ge => VmVal::Bool(a >= b),
            _ => VmVal::Null,
        };
    }
    if matches!(lv, VmVal::Real(_) | VmVal::Ext(_)) || matches!(rv, VmVal::Real(_) | VmVal::Ext(_)) {
        // Mixed or unsupported real/by-reference operands: never guess a value.
        return VmVal::Null;
    }
    match op {
        BinaryOp::Eq => VmVal::Bool(vm_values_equal(lv, rv)),
        BinaryOp::Neq => VmVal::Bool(!vm_values_equal(lv, rv)),
        BinaryOp::QEq | BinaryOp::QNeq => {
            let eq = match (lv, rv) {
                (VmVal::Logic(a), VmVal::Logic(b)) => crate::eval::logic9_qeq(a, b),
                (
                    VmVal::Vec64 {
                        val: av,
                        xmask: ax,
                        len: al,
                        ..
                    },
                    VmVal::Vec64 {
                        val: bv,
                        xmask: bx,
                        len: bl,
                        ..
                    },
                ) => {
                    if al != bl {
                        Logic9::Zero
                    } else {
                        let m = mask_bits(al);
                        let x = (ax | bx) & m;
                        if ((av ^ bv) & !x & m) != 0 {
                            Logic9::Zero
                        } else if x != 0 {
                            Logic9::X
                        } else {
                            Logic9::One
                        }
                    }
                }
                _ => {
                    if vm_values_equal(lv, rv) {
                        Logic9::One
                    } else {
                        Logic9::Zero
                    }
                }
            };
            VmVal::Logic(if op == BinaryOp::QNeq { eq.not() } else { eq })
        }
        BinaryOp::QLt | BinaryOp::QLe | BinaryOp::QGt | BinaryOp::QGe => {
            let sign_extend_u64 = |val: u64, len: u8| -> i64 {
                let m = mask_bits(len);
                let v = val & m;
                if len == 0 || len >= 64 {
                    v as i64
                } else if (v & (1u64 << (len - 1))) != 0 {
                    (v | !m) as i64
                } else {
                    v as i64
                }
            };
            let ord = match (lv, rv) {
                (VmVal::Logic(a), VmVal::Logic(b)) => {
                    if a.is_x() || b.is_x() {
                        None
                    } else {
                        let ai = u8::from(a.to_x01() == Logic9::One);
                        let bi = u8::from(b.to_x01() == Logic9::One);
                        Some(ai.cmp(&bi))
                    }
                }
                (
                    VmVal::Vec64 {
                        val: av,
                        xmask: ax,
                        len: al,
                        signed: ls,
                        ..
                    },
                    VmVal::Vec64 {
                        val: bv,
                        xmask: bx,
                        len: bl,
                        signed: rs,
                        ..
                    },
                ) => {
                    if (ax & mask_bits(al)) != 0 || (bx & mask_bits(bl)) != 0 || al == 0 || bl == 0 {
                        None
                    } else if ls || rs {
                        Some(sign_extend_u64(av, al).cmp(&sign_extend_u64(bv, bl)))
                    } else {
                        Some((av & mask_bits(al)).cmp(&(bv & mask_bits(bl))))
                    }
                }
                _ => None,
            };
            let Some(ord) = ord else {
                return VmVal::Logic(Logic9::X);
            };
            let ok = matches!(
                (op, ord),
                (BinaryOp::QLt, std::cmp::Ordering::Less)
                    | (BinaryOp::QLe, std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
                    | (BinaryOp::QGt, std::cmp::Ordering::Greater)
                    | (BinaryOp::QGe, std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
            );
            VmVal::Logic(if ok { Logic9::One } else { Logic9::Zero })
        }
        BinaryOp::Sll
        | BinaryOp::Srl
        | BinaryOp::Sla
        | BinaryOp::Sra
        | BinaryOp::Rol
        | BinaryOp::Ror => vm_shift_rotate(op, lv, rv),
        BinaryOp::Concat => match (lv, rv) {
            (VmVal::Logic(a), VmVal::Logic(b)) => {
                let (av, ax) = logic_to_bit(a);
                let (bv, bx) = logic_to_bit(b);
                VmVal::Vec64 { w9: 0,
                    val: (av << 1) | bv,
                    xmask: (ax << 1) | bx,
                    len: 2,
                    left: 1,
                    dir_to: false,
                    signed: false,
                }
            }
            (
                VmVal::Vec64 {
                    val,
                    xmask,
                    len,
                    signed,
                    ..
                },
                VmVal::Logic(b),
            ) => {
                let (bv, bx) = logic_to_bit(b);
                let nl = len.saturating_add(1).min(64);
                let m = mask_bits(nl);
                VmVal::Vec64 { w9: 0,
                    val: (val.wrapping_shl(1) | bv) & m,
                    xmask: (xmask.wrapping_shl(1) | bx) & m,
                    len: nl,
                    left: (nl as i16 - 1).max(0),
                    dir_to: false,
                    signed,
                }
            }
            (
                VmVal::Logic(a),
                VmVal::Vec64 {
                    val,
                    xmask,
                    len,
                    signed,
                    ..
                },
            ) => {
                let (av, ax) = logic_to_bit(a);
                let nl = len.saturating_add(1).min(64);
                let m = mask_bits(nl);
                VmVal::Vec64 { w9: 0,
                    val: (av.checked_shl(len as u32).unwrap_or(0) | (val & mask_bits(len))) & m,
                    xmask: (ax.checked_shl(len as u32).unwrap_or(0) | (xmask & mask_bits(len))) & m,
                    len: nl,
                    left: (nl as i16 - 1).max(0),
                    dir_to: false,
                    signed,
                }
            }
            (
                VmVal::Vec64 {
                    val: av,
                    xmask: ax,
                    len: al,
                    signed,
                    ..
                },
                VmVal::Vec64 {
                    val: bv,
                    xmask: bx,
                    len: bl,
                    ..
                },
            ) => {
                let nl = al.saturating_add(bl).min(64);
                let m = mask_bits(nl);
                let bm = mask_bits(bl);
                VmVal::Vec64 { w9: 0,
                    val: (av.checked_shl(bl as u32).unwrap_or(0) | (bv & bm)) & m,
                    xmask: (ax.checked_shl(bl as u32).unwrap_or(0) | (bx & bm)) & m,
                    len: nl,
                    left: (nl as i16 - 1).max(0),
                    dir_to: false,
                    signed,
                }
            }
            _ => VmVal::Null,
        },
        BinaryOp::And
        | BinaryOp::Or
        | BinaryOp::Xor
        | BinaryOp::Nand
        | BinaryOp::Nor
        | BinaryOp::Xnor => match (lv, rv) {
            (VmVal::Bool(a), VmVal::Bool(b)) => VmVal::Bool(match op {
                BinaryOp::And => a && b,
                BinaryOp::Or => a || b,
                BinaryOp::Xor => a ^ b,
                BinaryOp::Nand => !(a && b),
                BinaryOp::Nor => !(a || b),
                BinaryOp::Xnor => !(a ^ b),
                _ => false,
            }),
            (VmVal::Logic(a), VmVal::Logic(b)) => VmVal::Logic(match op {
                BinaryOp::And => a.and(b),
                BinaryOp::Or => a.or(b),
                BinaryOp::Xor => a.xor(b),
                BinaryOp::Nand => a.and(b).not(),
                BinaryOp::Nor => a.or(b).not(),
                BinaryOp::Xnor => a.xor(b).not(),
                _ => Logic9::X,
            }),
            (
                VmVal::Vec64 { w9: _,
                    val: av,
                    xmask: ax,
                    len,
                    left,
                    dir_to,
                    signed,
                },
                VmVal::Vec64 {
                    val: bv,
                    xmask: bx,
                    ..
                },
            ) => vm_vec64_bitwise(op, av, ax, bv, bx, len, left, dir_to, signed),
            (
                VmVal::Vec64 { w9: _,
                    val: av,
                    xmask: ax,
                    len,
                    left,
                    dir_to,
                    signed,
                },
                VmVal::OthersLogic(bit),
            ) => {
                let (bv, bx) = vm_fill_logic_bits(bit, len);
                vm_vec64_bitwise(op, av, ax, bv, bx, len, left, dir_to, signed)
            }
            (
                VmVal::OthersLogic(bit),
                VmVal::Vec64 { w9: _,
                    val: bv,
                    xmask: bx,
                    len,
                    left,
                    dir_to,
                    signed,
                },
            ) => {
                let (av, ax) = vm_fill_logic_bits(bit, len);
                vm_vec64_bitwise(op, av, ax, bv, bx, len, left, dir_to, signed)
            }
            (
                VmVal::Logic(bit),
                VmVal::Vec64 { w9: _,
                    val: bv,
                    xmask: bx,
                    len,
                    left,
                    dir_to,
                    signed,
                },
            ) => {
                let (av, ax) = vm_fill_logic_bits(bit, len);
                vm_vec64_bitwise(op, av, ax, bv, bx, len, left, dir_to, signed)
            }
            (
                VmVal::Vec64 { w9: _,
                    val: av,
                    xmask: ax,
                    len,
                    left,
                    dir_to,
                    signed,
                },
                VmVal::Logic(bit),
            ) => {
                let (bv, bx) = vm_fill_logic_bits(bit, len);
                vm_vec64_bitwise(op, av, ax, bv, bx, len, left, dir_to, signed)
            }
            (
                VmVal::Enum(ord),
                VmVal::Vec64 { w9: _,
                    val: bv,
                    xmask: bx,
                    len,
                    left,
                    dir_to,
                    signed,
                },
            ) if ord <= 1 => {
                let bit = if ord == 1 { Logic9::One } else { Logic9::Zero };
                let (av, ax) = vm_fill_logic_bits(bit, len);
                vm_vec64_bitwise(op, av, ax, bv, bx, len, left, dir_to, signed)
            }
            (
                VmVal::Vec64 { w9: _,
                    val: av,
                    xmask: ax,
                    len,
                    left,
                    dir_to,
                    signed,
                },
                VmVal::Enum(ord),
            ) if ord <= 1 => {
                let bit = if ord == 1 { Logic9::One } else { Logic9::Zero };
                let (bv, bx) = vm_fill_logic_bits(bit, len);
                vm_vec64_bitwise(op, av, ax, bv, bx, len, left, dir_to, signed)
            }
            _ => VmVal::Bool(false),
        },
        BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
            let sign_extend_u64 = |val: u64, len: u8| -> i64 {
                let m = mask_bits(len);
                let v = val & m;
                if len == 0 || len >= 64 {
                    v as i64
                } else if (v & (1u64 << (len - 1))) != 0 {
                    (v | !m) as i64
                } else {
                    v as i64
                }
            };
            let ord = match (lv, rv) {
                (
                    VmVal::Vec64 {
                        val: av,
                        xmask: ax,
                        len: al,
                        signed: ls,
                        ..
                    },
                    VmVal::Vec64 {
                        val: bv,
                        xmask: bx,
                        len: bl,
                        signed: rs,
                        ..
                    },
                ) => {
                    if ax != 0 || bx != 0 || al == 0 || bl == 0 {
                        None
                    } else if ls || rs {
                        let a = sign_extend_u64(av, al);
                        let b = sign_extend_u64(bv, bl);
                        Some(a.cmp(&b))
                    } else {
                        Some((av & mask_bits(al)).cmp(&(bv & mask_bits(bl))))
                    }
                }
                (
                    VmVal::Vec64 {
                        val: av,
                        xmask: ax,
                        len: al,
                        signed: ls,
                        ..
                    },
                    VmVal::Int(b),
                ) => {
                    if ax != 0 || al == 0 {
                        None
                    } else if ls {
                        Some(sign_extend_u64(av, al).cmp(&b))
                    } else if b < 0 {
                        Some(std::cmp::Ordering::Greater)
                    } else {
                        Some((av & mask_bits(al)).cmp(&(b as u64)))
                    }
                }
                (
                    VmVal::Int(a),
                    VmVal::Vec64 {
                        val: bv,
                        xmask: bx,
                        len: bl,
                        signed: rs,
                        ..
                    },
                ) => {
                    if bx != 0 || bl == 0 {
                        None
                    } else if rs {
                        Some(a.cmp(&sign_extend_u64(bv, bl)))
                    } else if a < 0 {
                        Some(std::cmp::Ordering::Less)
                    } else {
                        Some((a as u64).cmp(&(bv & mask_bits(bl))))
                    }
                }
                _ => Some(lv.to_int().unwrap_or(0).cmp(&rv.to_int().unwrap_or(0))),
            };
            VmVal::Bool(matches!(
                (op, ord),
                (BinaryOp::Lt, Some(std::cmp::Ordering::Less))
                    | (BinaryOp::Le, Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal))
                    | (BinaryOp::Gt, Some(std::cmp::Ordering::Greater))
                    | (BinaryOp::Ge, Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal))
            ))
        }
        BinaryOp::Add
        | BinaryOp::Sub
        | BinaryOp::Mul
        | BinaryOp::Div
        | BinaryOp::Mod
        | BinaryOp::Rem
        | BinaryOp::Pow => {
            let vec_info = match (lv, rv) {
                (
                    VmVal::Vec64 {
                        len: al,
                        signed: ls,
                        ..
                    },
                    VmVal::Vec64 {
                        len: bl,
                        signed: rs,
                        ..
                    },
                ) => {
                    let w = match op {
                        BinaryOp::Mul => ((al as u16) + (bl as u16)).min(64) as u8,
                        BinaryOp::Div => al,
                        BinaryOp::Mod | BinaryOp::Rem => bl,
                        _ => al.max(bl),
                    };
                    Some((w, ls || rs))
                }
                (VmVal::Vec64 { len, signed, .. }, _) => {
                    let w = match op {
                        BinaryOp::Mul => ((len as u16) * 2).min(64) as u8,
                        _ => len,
                    };
                    Some((w, signed))
                }
                (_, VmVal::Vec64 { len, signed, .. }) => {
                    let w = match op {
                        BinaryOp::Mul => ((len as u16) * 2).min(64) as u8,
                        _ => len,
                    };
                    Some((w, signed))
                }
                _ => None,
            };
            let lhs_has_x = match lv {
                VmVal::Vec64 { xmask, len, .. } => (xmask & mask_bits(len)) != 0,
                VmVal::Logic(l) => l.is_x(),
                _ => false,
            };
            let rhs_has_x = match rv {
                VmVal::Vec64 { xmask, len, .. } => (xmask & mask_bits(len)) != 0,
                VmVal::Logic(l) => l.is_x(),
                _ => false,
            };
            if let Some((w, signed)) = vec_info {
                if lhs_has_x || rhs_has_x {
                    return VmVal::Vec64 { w9: 0,
                        val: 0,
                        xmask: mask_bits(w),
                        len: w,
                        left: (w as i16 - 1).max(0),
                        dir_to: false,
                        signed,
                    };
                }
                if matches!(op, BinaryOp::Div | BinaryOp::Mod | BinaryOp::Rem) {
                    let unsigned_pair = match (lv, rv) {
                        (
                            VmVal::Vec64 {
                                val: av,
                                len: al,
                                signed: false,
                                ..
                            },
                            VmVal::Vec64 {
                                val: bv,
                                len: bl,
                                signed: false,
                                ..
                            },
                        ) => Some((av & mask_bits(al), bv & mask_bits(bl))),
                        (
                            VmVal::Vec64 {
                                val: av,
                                len: al,
                                signed: false,
                                ..
                            },
                            VmVal::Int(b),
                        ) if b >= 0 => Some((av & mask_bits(al), b as u64)),
                        (
                            VmVal::Int(a),
                            VmVal::Vec64 {
                                val: bv,
                                len: bl,
                                signed: false,
                                ..
                            },
                        ) if a >= 0 => Some((a as u64, bv & mask_bits(bl))),
                        _ => None,
                    };
                    if let Some((ua, ub)) = unsigned_pair {
                        if ub == 0 {
                            return VmVal::Vec64 { w9: 0,
                                val: 0,
                                xmask: mask_bits(w),
                                len: w,
                                left: (w as i16 - 1).max(0),
                                dir_to: false,
                                signed: false,
                            };
                        }
                        let ures = if op == BinaryOp::Div {
                            ua / ub
                        } else {
                            ua % ub
                        };
                        return VmVal::vec_from_u64(ures, w, false);
                    }
                }
            }
            let a = lv.to_int().unwrap_or(0);
            let b = rv.to_int().unwrap_or(0);
            if matches!(op, BinaryOp::Div | BinaryOp::Rem | BinaryOp::Mod) && b == 0 {
                if let Some((w, signed)) = vec_info {
                    return VmVal::Vec64 { w9: 0,
                        val: 0,
                        xmask: mask_bits(w),
                        len: w,
                        left: (w as i16 - 1).max(0),
                        dir_to: false,
                        signed,
                    };
                }
                return VmVal::Int(0);
            }
            let res = match op {
                BinaryOp::Add => a.wrapping_add(b),
                BinaryOp::Sub => a.wrapping_sub(b),
                BinaryOp::Mul => a.wrapping_mul(b),
                BinaryOp::Div if b != 0 => a.wrapping_div(b),
                BinaryOp::Rem if b != 0 => a.wrapping_rem(b),
                BinaryOp::Mod if b != 0 => {
                    let r = a.wrapping_rem(b);
                    if r != 0 && ((r < 0) != (b < 0)) {
                        r.wrapping_add(b)
                    } else {
                        r
                    }
                }
                BinaryOp::Pow if b >= 0 => a.wrapping_pow(b as u32),
                _ => 0,
            };
            if let Some((len, signed)) = vec_info {
                VmVal::vec_from_u64(res as u64, len, signed)
            } else {
                VmVal::Int(res)
            }
        }
    }
}

#[inline(always)]
fn vm_index(base: VmVal, idx: i64) -> VmVal {
    if let VmVal::Vec64 {
        val,
        xmask,
        len,
        left,
        dir_to,
        ..
    } = base
    {
        let pos = if dir_to {
            idx - left as i64
        } else {
            left as i64 - idx
        };
        if pos < 0 || (pos as usize) >= len as usize {
            return VmVal::Logic(Logic9::U);
        }
        let shift = (len as usize - 1) - pos as usize;
        if ((xmask >> shift) & 1) != 0 {
            VmVal::Logic(Logic9::X)
        } else if ((val >> shift) & 1) != 0 {
            VmVal::Logic(Logic9::One)
        } else {
            VmVal::Logic(Logic9::Zero)
        }
    } else {
        base
    }
}

#[inline(always)]
/// `base(s_left dir s_right) := v` on `Vec64` values; `None` on a length or bounds mismatch.
fn vm_insert_slice(base: VmVal, v: VmVal, s_left: i16, s_dir_to: bool, s_right: i16) -> Option<VmVal> {
    let VmVal::Vec64 { w9: _,
        mut val,
        mut xmask,
        len,
        left,
        dir_to,
        signed,
    } = base
    else {
        return None;
    };
    let VmVal::Vec64 {
        val: sv,
        xmask: sx,
        len: slen,
        ..
    } = v
    else {
        return None;
    };
    let n = if s_dir_to {
        s_right as i32 - s_left as i32 + 1
    } else {
        s_left as i32 - s_right as i32 + 1
    };
    if n <= 0 || n != slen as i32 {
        return None;
    }
    let step: i32 = if s_dir_to { 1 } else { -1 };
    for k in 0..n {
        let cur = s_left as i32 + step * k;
        let pos = if dir_to {
            cur - left as i32
        } else {
            left as i32 - cur
        };
        if pos < 0 || pos >= len as i32 {
            return None;
        }
        let dst = (len as i32 - 1 - pos) as u32;
        let src = (n - 1 - k) as u32;
        let m = 1u64 << dst;
        val = (val & !m) | (((sv >> src) & 1) << dst);
        xmask = (xmask & !m) | (((sx >> src) & 1) << dst);
    }
    Some(VmVal::Vec64 { w9: 0,
        val,
        xmask,
        len,
        left,
        dir_to,
        signed,
    })
}

fn vm_slice(base: VmVal, s_left: i16, s_dir_to: bool, s_right: i16) -> VmVal {
    if let VmVal::Vec64 { w9: _,
        val,
        xmask,
        len,
        left,
        dir_to,
        signed,
    } = base
    {
        let n_bits = if s_dir_to {
            (s_right as i32 - s_left as i32 + 1).max(0) as u8
        } else {
            (s_left as i32 - s_right as i32 + 1).max(0) as u8
        };
        // Fast O(1) bit-shift extract when both base and slice are `downto` and in bounds
        if !dir_to && !s_dir_to {
            let base_right = left as i32 - len as i32 + 1;
            let shift_i = s_right as i32 - base_right;
            let slice_top = shift_i + n_bits as i32 - 1;
            if shift_i >= 0
                && (n_bits == 0 || slice_top < len as i32)
                && (shift_i as u32) < 64
            {
                let shift = shift_i as u32;
                let m = mask_bits(n_bits);
                return VmVal::Vec64 { w9: 0,
                    val: val.checked_shr(shift).unwrap_or(0) & m,
                    xmask: xmask.checked_shr(shift).unwrap_or(0) & m,
                    len: n_bits,
                    left: s_left,
                    dir_to: false,
                    signed,
                };
            }
        }
        // General fallback for mixed `to`/`downto`
        let mut nv = 0u64;
        let mut nx = 0u64;
        let step = if s_dir_to { 1i16 } else { -1i16 };
        let mut cur = s_left;
        for _ in 0..n_bits {
            nv <<= 1;
            nx <<= 1;
            let pos = if dir_to { cur - left } else { left - cur };
            if pos >= 0 && (pos as usize) < len as usize {
                let sh = (len as usize - 1) - pos as usize;
                nv |= (val >> sh) & 1;
                nx |= (xmask >> sh) & 1;
            } else {
                nx |= 1;
            }
            cur += step;
        }
        VmVal::Vec64 { w9: 0,
            val: nv,
            xmask: nx,
            len: n_bits,
            left: s_left,
            dir_to: s_dir_to,
            signed,
        }
    } else {
        base
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vmval_stays_24_bytes_with_nine_state_handle() {
        assert_eq!(std::mem::size_of::<VmVal>(), 24);
    }

    #[test]
    fn store_local_checked_fits_compact_instr() {
        // The fused checked store must not widen `Instr` (L1 density of the dispatch loop).
        let i = Instr::StoreLocalChecked { slot: u16::MAX, idx: u32::MAX };
        assert!(std::mem::size_of_val(&i) <= 12);
        assert_eq!(std::mem::size_of::<Instr>(), std::mem::size_of_val(&i));
    }

    #[test]
    fn instr_stays_compact_for_l1_density() {
        assert!(
            std::mem::size_of::<Instr>() <= 12,
            "Instr regressed to {} bytes (must stay <= 12 bytes)",
            std::mem::size_of::<Instr>()
        );
    }

    #[test]
    fn fused_heads_keep_tail_instructions_in_place() {
        let mut code = vec![
            Instr::LoadLocal(1),
            Instr::PushConst(7),
            Instr::Binary(BinaryOp::Add),
            Instr::StoreLocal(1),
            Instr::LoadLocal(2),
            Instr::LoadLocal(3),
            Instr::Binary(BinaryOp::Lt),
        ];
        let orig = code.clone();
        fuse_superinstrs(&mut code);
        // Followed by `StoreLocal`, so the four-instruction head wins.
        assert!(matches!(code[0], Instr::BinLCS { slot: 1, dst: 1, cidx: 7, op: BinaryOp::Add }));
        assert!(matches!(code[4], Instr::BinLL { a: 2, b: 3, op: BinaryOp::Lt }));
        // Jump targets inside a fused run still see the original instructions.
        assert_eq!(format!("{:?}", &code[1..4]), format!("{:?}", &orig[1..4]));
        assert_eq!(format!("{:?}", &code[5..]), format!("{:?}", &orig[5..]));
    }

    #[test]
    fn store_and_field_fusion_keep_tails() {
        let mut code = vec![
            Instr::LoadLocal(1),
            Instr::PushConst(2),
            Instr::Binary(BinaryOp::Div),
            Instr::StoreLocal(4),
            Instr::LoadField(3),
            Instr::PushConst(5),
            Instr::Binary(BinaryOp::Lt),
        ];
        let orig = code.clone();
        fuse_superinstrs(&mut code);
        assert!(matches!(code[0], Instr::BinLCS { slot: 1, dst: 4, cidx: 2, op: BinaryOp::Div }));
        assert!(matches!(code[4], Instr::BinFC { field: 3, cidx: 5, op: BinaryOp::Lt }));
        assert_eq!(format!("{:?}", &code[1..4]), format!("{:?}", &orig[1..4]));
        assert_eq!(format!("{:?}", &code[5..]), format!("{:?}", &orig[5..]));
    }

    #[test]
    fn int_fast_path_matches_generic_binary() {
        let ops = [
            BinaryOp::Add, BinaryOp::Sub, BinaryOp::Mul, BinaryOp::Div, BinaryOp::Rem,
            BinaryOp::Mod, BinaryOp::Eq, BinaryOp::Neq, BinaryOp::Lt, BinaryOp::Le,
            BinaryOp::Gt, BinaryOp::Ge,
        ];
        let vals = [-7i64, -1, 0, 1, 3, 53668, 2147483647, -2147483648];
        for op in ops {
            for &a in &vals {
                for &b in &vals {
                    if let Some(f) = int_binary_fast(op, a, b) {
                        assert_eq!(f, vm_binary(op, VmVal::Int(a), VmVal::Int(b)), "{op:?} {a} {b}");
                    }
                }
            }
        }
    }
}
