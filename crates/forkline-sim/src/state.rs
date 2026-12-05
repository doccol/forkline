use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::sync::Arc;

use forkline_base::{FastHashMap, Symbol};
use forkline_elab::{ElaboratedDesign, ProcId, SigId, SignalInfo, ValueLayout};
use forkline_hir::{Decl, ExprId, SeqStmt};

use crate::value::{Logic9, SimVal, SmallBytes, is_bit_enum, write_default_bytes};

/// Native `to`-direction integer array used by compiled subprograms.
#[derive(Clone, Debug)]
pub struct VmArr {
    pub left: i64,
    pub data: Vec<i64>,
}

/// Cached resolved subprogram body (wrapped in `Arc` to eliminate per-call AST cloning).
#[derive(Clone, Debug)]
pub struct ResolvedSubprog {
    pub file_idx: usize,
    pub params: Vec<forkline_hir::InterfaceDecl>,
    pub decls: Vec<Decl>,
    pub body: Arc<Vec<SeqStmt>>,
    pub is_nested: bool,
    pub ret_ty: Option<Vec<Symbol>>,
    /// Conservative flag: `false` guarantees this procedure cannot suspend on `wait`,
    /// allowing wait-driven processes to call it via `exec_blocking_subprogram` directly.
    pub may_wait: bool,
}

/// Reason why `Simulator::run_until` stopped advancing time.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub enum StopReason {
    #[default]
    NotRun,
    /// Clean explicit finish via `std.env.finish` / `std.env.stop(0)` or VPI finish.
    Finished,
    /// Event queue drained cleanly (all processes parked at `wait;` / idle).
    Quiescent,
    /// Hit `--stop` time ceiling while future scheduled events remain in `queue`.
    TimeLimit,
    /// Halted on assertion `severity failure`, runtime error, or non-zero `stop(code)`.
    Fatal,
}

impl StopReason {
    pub fn as_str(self) -> &'static str {
        match self {
            StopReason::NotRun => "not_run",
            StopReason::Finished => "finished",
            StopReason::Quiescent => "quiescent",
            StopReason::TimeLimit => "time_limit",
            StopReason::Fatal => "fatal",
        }
    }
}

/// Compact classification of whether a signal fits in the packed 64-bit VM slab.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum PackedKind {
    /// Wide (>64B), composite array, or record signal — stored in byte slab only.
    None = 0,
    /// Scalar 1-byte `Logic9` (exact 0..=8 byte stored in `val`).
    Logic9 = 1,
    /// 1-byte `boolean` enum (`0` or `1` stored in `val`).
    Bool = 2,
    /// 1-byte `bit` enum (`0` or `1` stored in `val`).
    BitEnum = 3,
    /// 1-byte general VHDL enum (ordinal `0..=255` stored in `val`).
    Enum = 4,
    /// <=8-byte scalar integer/time/real (raw little-endian bits stored in `val`).
    Int = 5,
    /// 1..=64-bit `Logic9` vector (`val` = 0/1 bits with bit 0 = LSB, `xmask` = X bits).
    /// Lossless whenever `!sig_has_non_01x[sig]`.
    LogicVec64 = 6,
}

/// Compact 24-byte `Copy` delta update for all <=64-bit VM signal writes (vs 104-byte `DeltaUpdate`).
#[derive(Copy, Clone, Debug)]
pub struct PackedDeltaUpdate {
    pub sig: SigId,
    pub assign: u32,
    pub val: u64,
    pub xmask: u64,
}

const fn build_packed_enc_lut() -> [u64; 256] {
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

static PACKED_ENC_LUT: [u64; 256] = build_packed_enc_lut();

#[inline]
pub fn classify_packed_kind(sig: &SignalInfo) -> PackedKind {
    match &sig.layout {
        ValueLayout::Logic9 if sig.state_bytes == 1 => PackedKind::Logic9,
        ValueLayout::Enum { variants } if sig.state_bytes == 1 => {
            if sig.is_boolean {
                PackedKind::Bool
            } else if is_bit_enum(variants) {
                PackedKind::BitEnum
            } else {
                PackedKind::Enum
            }
        }
        ValueLayout::Scalar { .. } if sig.state_bytes >= 1 && sig.state_bytes <= 8 => {
            PackedKind::Int
        }
        ValueLayout::Array { elem, .. }
            if matches!(**elem, ValueLayout::Logic9)
                && sig.state_bytes >= 1
                && sig.state_bytes <= 64 =>
        {
            PackedKind::LogicVec64
        }
        _ => PackedKind::None,
    }
}

/// Decode a raw signal byte slice into `(val, xmask, has_non_01x)`.
#[inline]
pub fn decode_packed_from_bytes(kind: PackedKind, bytes: &[u8]) -> (u64, u64, bool) {
    match kind {
        PackedKind::None => (0, 0, false),
        PackedKind::Logic9 => {
            let b = bytes.first().copied().unwrap_or(0);
            let non_01x = !matches!(b, 1..=3);
            (b as u64, 0, non_01x)
        }
        PackedKind::Bool | PackedKind::BitEnum | PackedKind::Enum => {
            (bytes.first().copied().unwrap_or(0) as u64, 0, false)
        }
        PackedKind::Int => {
            let mut arr = [0u8; 8];
            let n = bytes.len().min(8);
            arr[..n].copy_from_slice(&bytes[..n]);
            (u64::from_le_bytes(arr), 0, false)
        }
        PackedKind::LogicVec64 => {
            let mut val = 0u64;
            let mut xmask = 0u64;
            let mut non_01x = false;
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
                    let packed =
                        ((w & 0x0101_0101_0101_0101).wrapping_mul(0x0102_0408_1020_4080)) >> 56;
                    val = (val << 8) | packed;
                    xmask <<= 8;
                } else {
                    for &b in &chunk {
                        val <<= 1;
                        xmask <<= 1;
                        match b {
                            2 => {}
                            3 => val |= 1,
                            1 => xmask |= 1,
                            6 => non_01x = true,
                            7 => {
                                val |= 1;
                                non_01x = true;
                            }
                            _ => {
                                xmask |= 1;
                                non_01x = true;
                            }
                        }
                    }
                }
                i += 8;
            }
            while i < len {
                val <<= 1;
                xmask <<= 1;
                match bytes[i] {
                    2 => {}
                    3 => val |= 1,
                    1 => xmask |= 1,
                    6 => non_01x = true,
                    7 => {
                        val |= 1;
                        non_01x = true;
                    }
                    _ => {
                        xmask |= 1;
                        non_01x = true;
                    }
                }
                i += 1;
            }
            (val, xmask, non_01x)
        }
    }
}

/// Encode `(val, xmask)` back into `out` bytes according to `kind`.
#[inline]
pub fn encode_packed_to_bytes(kind: PackedKind, val: u64, xmask: u64, out: &mut [u8]) {
    match kind {
        PackedKind::None => {}
        PackedKind::Logic9 | PackedKind::Bool | PackedKind::BitEnum | PackedKind::Enum => {
            if let Some(first) = out.first_mut() {
                *first = val as u8;
            }
        }
        PackedKind::Int => {
            let b = val.to_le_bytes();
            let k = out.len().min(8);
            out[..k].copy_from_slice(&b[..k]);
        }
        PackedKind::LogicVec64 => {
            let len = out.len();
            if xmask == 0 && len <= 64 {
                let mut i = 0usize;
                while i + 8 <= len {
                    let shift = len - 8 - i;
                    let byte = ((val >> shift) & 0xFF) as usize;
                    out[i..i + 8].copy_from_slice(&PACKED_ENC_LUT[byte].to_be_bytes());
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
    }
}

/// A scheduled future event on the simulation timeline.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScheduledEvent {
    pub time_fs: u64,
    pub seq: u64,
    pub kind: EventKind,
}

impl Ord for ScheduledEvent {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.time_fs
            .cmp(&other.time_fs)
            .then_with(|| self.seq.cmp(&other.seq))
    }
}

impl PartialOrd for ScheduledEvent {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EventKind {
    SigAssign {
        sig: SigId,
        bytes: SmallBytes,
        assign: u32,
    },
    /// IEEE 1076 projected waveform tick for a specific `(sig, driver)` pair.
    WaveformTick {
        sig: SigId,
        driver: u32,
    },
    ForceRelease { sig: SigId },
    ProcWake { proc: ProcId },
}

#[derive(Clone, Debug)]
pub struct ForceEntry {
    pub bytes: SmallBytes,
    pub saved_bytes: SmallBytes,
    pub release_at_fs: Option<u64>,
    /// Optional per-byte force mask (`0xFF` = byte is forced to `bytes[i]`, `0x00` = normal driver).
    /// `None` means the entire signal is forced.
    pub mask: Option<SmallBytes>,
}

impl ForceEntry {
    /// Merge forced bytes (where `mask[i] != 0`) over `saved_bytes`, returning `Some(merged)`
    /// for bit-masked forces or `None` when the entire signal is forced.
    pub fn merge_masked(&self) -> Option<SmallBytes> {
        let mask = self.mask.as_ref()?;
        let len = self.saved_bytes.len().min(self.bytes.len()).min(mask.len());
        let mut out = SmallBytes::from_slice(&self.saved_bytes[..len]);
        for i in 0..len {
            if mask[i] != 0 {
                out[i] = self.bytes[i];
            }
        }
        Some(out)
    }
}

/// Resumable execution frame inside a wait-driven VHDL process (100% cloneable for CoW snapshots).
#[derive(Clone, Debug)]
pub enum ExecFrame {
    /// Sequence of statements inside a block; `path` locates the statement list inside the process body.
    Block { stmt_idx: usize },
    /// Inside `if` branch (0 = then, 1..=N = elsifs, N+1 = else).
    IfBranch { branch: usize, stmt_idx: usize },
    /// Inside `case` alternative `alt_idx`.
    CaseBranch { alt_idx: usize, stmt_idx: usize },
    /// Inside `loop` / `while` / `for` loop.
    Loop {
        var: Option<Symbol>,
        cur: i64,
        end: i64,
        step: i64,
        stmt_idx: usize,
    },
    /// Suspended inside a built-in `probe_pkg` polling call (`p_wait_until_eq`).
    ProbeWaitEq {
        sig: SigId,
        expected: SmallBytes,
        deadline_fs: u64,
        poll_fs: u64,
    },
    /// Suspended inside a user-defined VHDL procedure call (e.g., `drive_byte` -> `drive_dibit` -> `wait`).
    ProcCall {
        file_idx: usize,
        decls: Vec<Decl>,
        body: Arc<Vec<SeqStmt>>,
        saved_file_idx: usize,
        saved_locals: FastHashMap<Symbol, SimVal>,
        /// For lexically nested subprograms: previous bindings in the enclosing scope to restore on exit.
        nested_shadow: Option<Vec<(Symbol, Option<SimVal>)>>,
        out_writes: Vec<(Symbol, ExprId)>,
        stmt_idx: usize,
    },
}

/// Sensitivity of a `wait on` expression: a whole signal, or one subelement/field slice.
#[derive(Copy, Clone, Debug)]
pub struct WaitSense {
    pub sig: SigId,
    /// `None` = any event on `sig` wakes the wait. `Some((byte_offset, len))` wakes only
    /// when that slice actually changed in the current delta (IEEE 1076 element `'event`).
    pub slice: Option<(u32, u32)>,
}

#[derive(Clone, Debug)]
pub enum WaitCond {
    None,
    Forever,
    UntilTime(u64),
    /// Fast path for `wait until rising_edge(sig)` / `falling_edge(sig)` — O(1), zero EvalCtx!
    OnEdge {
        sig: SigId,
        rising: bool,
        timeout_fs: Option<u64>,
    },
    OnSignals {
        file_idx: usize,
        sigs: Vec<WaitSense>,
        until_expr: Option<ExprId>,
        timeout_fs: Option<u64>,
    },
}

#[derive(Clone, Debug)]
pub struct ProcRuntime {
    pub ready: bool,
    pub wait: WaitCond,
    pub stack: Vec<ExecFrame>,
    pub locals: FastHashMap<Symbol, SimVal>,
    /// Declared `(lo, hi)` integer/subtype bounds for process-level local variables.
    pub local_ranges: FastHashMap<Symbol, (i64, i64)>,
    /// Declared constrained 1D logic/bit vector length for process-level local variables.
    pub local_vec_lens: FastHashMap<Symbol, usize>,
    /// Declared `(lo, hi, type mark)` bounds for real-subtype process-level locals.
    pub real_ranges: FastHashMap<Symbol, (f64, f64, Symbol)>,
    /// Declared `(lo, hi, type mark)` in fs for process-level TIME locals whose subtype is
    /// narrower than TIME (`delay_length`, `time range ...`). Plain TIME locals are absent.
    pub time_ranges: FastHashMap<Symbol, (i64, i64, Symbol)>,
    /// Resumable bytecode VM program counter for compiled wait-driven processes.
    pub vm_pc: usize,
    /// Persistent bytecode VM local variable slots (empty for stateless RTL procs -> zero alloc).
    pub vm_locals: Vec<crate::bytecode::VmVal>,
    /// A compiled process is suspended inside an interpreted procedure call
    /// (`Instr::InterpCallWait`); `stack`/`locals` hold the interpreter frames.
    pub vm_interp_pending: bool,
}

impl ProcRuntime {
    pub fn new() -> Self {
        Self {
            ready: true,
            wait: WaitCond::None,
            stack: Vec::new(),
            locals: FastHashMap::default(),
            local_ranges: FastHashMap::default(),
            local_vec_lens: FastHashMap::default(),
            real_ranges: FastHashMap::default(),
            time_ranges: FastHashMap::default(),
            vm_pc: 0,
            vm_locals: Vec::new(),
            vm_interp_pending: false,
        }
    }
}

impl Default for ProcRuntime {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Debug, Default)]
pub struct ProbeRuntime {
    pub expect_fifo: VecDeque<String>,
    pub glob_results: Vec<(String, String)>,
    pub release_on_fail: bool,
    pub checks: usize,
    pub fault_active: bool,
    pub faults_killed: usize,
    pub faults_survived: usize,
}

/// Opt-in same-clock-edge BRAM Read-During-Write (RDW) collision perturbation state (`--rdw`).
/// Zero overhead in normal simulation when `SimState::rdw_chaos` is `None`.
#[derive(Clone, Debug)]
pub struct RdwChaosState {
    /// Repeating byte pattern substituted when a read collides with a same-clock-edge write.
    pub corrupt_seed: u8,
    /// Total colliding RAM read-during-write events observed.
    pub collisions: u64,
    /// Timestamp (`now_fs`) of the currently tracked read list.
    pub last_fs: u64,
    /// `(ram_sig, byte_offset, delta_updates_len_at_read)` recorded at `last_fs`.
    pub reads_this_ts: Vec<(SigId, usize, usize)>,
}

impl RdwChaosState {
    pub fn new(corrupt_seed: u8) -> Self {
        Self {
            corrupt_seed,
            collisions: 0,
            last_fs: u64::MAX,
            reads_this_ts: Vec::new(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct DeltaUpdate {
    pub sig: SigId,
    /// Sub-offset within `sig.state_offset` (0 for full signal write; `idx * elem_bytes` for RAM element write!).
    pub sub_offset: usize,
    pub bytes: SmallBytes,
    pub is_override: bool,
    pub assign: u32,
    pub kind: crate::provenance::WriteKind,
    /// Driving `ProcId.0` for IEEE 1164 multi-driver resolution (`u32::MAX` for external/force).
    pub driver: u32,
}

/// Runtime host-filesystem path confinement callback: `(raw_path, must_exist) -> Result<PathBuf, ErrMsg>`.
pub type PathConfineFn =
    Arc<dyn Fn(&str, bool) -> Result<std::path::PathBuf, String> + Send + Sync>;

thread_local! {
    static DEFAULT_PATH_CONFINE: std::cell::RefCell<Option<PathConfineFn>> = const { std::cell::RefCell::new(None) };
}

/// Execute `f` with a thread-local default [`PathConfineFn`] automatically inherited by every
/// [`SimState::new`] created on this thread (and propagated across CoW clones to worker threads).
pub fn with_default_path_confine<R>(
    confine: Option<PathConfineFn>,
    f: impl FnOnce() -> R,
) -> R {
    struct Guard(Option<PathConfineFn>);
    impl Drop for Guard {
        fn drop(&mut self) {
            DEFAULT_PATH_CONFINE.with(|slot| {
                *slot.borrow_mut() = self.0.take();
            });
        }
    }
    let prev = DEFAULT_PATH_CONFINE.with(|slot| std::mem::replace(&mut *slot.borrow_mut(), confine));
    let _guard = Guard(prev);
    f()
}

/// Reusable free-list of `HashMap<Symbol, SimVal>` frames for subprogram calls.
/// Cloning yields an empty pool so CoW `SimState::clone()` never duplicates scratch maps.
#[derive(Default)]
pub struct LocalsPool(pub Vec<FastHashMap<Symbol, SimVal>>);

impl Clone for LocalsPool {
    fn clone(&self) -> Self {
        Self(Vec::new())
    }
}

impl LocalsPool {
    #[inline]
    pub fn take(&mut self) -> FastHashMap<Symbol, SimVal> {
        self.0.pop().unwrap_or_default()
    }

    #[inline]
    pub fn put(&mut self, mut map: FastHashMap<Symbol, SimVal>) {
        if self.0.len() < 16 {
            map.clear();
            self.0.push(map);
        }
    }
}

/// Complete, pointer-free, flat-arena simulation state with true Copy-on-Write (`Arc`) backing
/// for large memories/BRAMs (>256 B) and a compact contiguous slab for all scalar/vector registers.
///
/// Cloning `SimState` copies only the tiny register slab (~600 B on RMII) plus O(1) `Arc` refcount
/// increments for BRAM arrays — making timeline forks nearly free.
#[derive(Clone)]
pub struct SimState {
    pub now_fs: u64,
    pub delta: u32,
    pub tick_stamp: u64,
    pub next_seq: u64,
    pub stopped: bool,
    pub stop_reason: StopReason,
    pub exit_code: i32,
    /// Flat contiguous value slab for all signals <= 256 bytes (registers, ports, wires).
    pub effective: Vec<u8>,
    /// Previous effective value slab (for O(1) `rising_edge` / `falling_edge` / `'last_value`).
    pub prev_effective: Vec<u8>,
    /// True Copy-on-Write `Arc<Vec<u8>>` storage for large signals (>256 B, e.g. BRAM `r_Mem`).
    /// Keyed by `large_slot[sig.0]`: `u32::MAX` means stored inline in `effective`.
    pub large_effective: Vec<Arc<Vec<u8>>>,
    /// Previous Copy-on-Write `Arc<Vec<u8>>` storage for large signals (>256 B, for `'last_value`).
    pub large_prev_effective: Vec<Arc<Vec<u8>>>,
    /// Per-signal inline offset in `effective` (or index into `large_effective` if `is_large`).
    pub sig_offset: Vec<usize>,
    pub sig_is_large: Vec<bool>,
    /// Packed 64-bit shadow slab for all <=64-bit signals (O(1) VM LoadSig/StoreSig/PortLink).
    pub sig_packed_kind: Vec<PackedKind>,
    pub sig_packed_val: Vec<u64>,
    pub sig_packed_xmask: Vec<u64>,
    pub sig_prev_packed_val: Vec<u64>,
    pub sig_prev_packed_xmask: Vec<u64>,
    /// Per-signal flag: true iff this `LogicVec64` signal currently contains any non-`0/1/X` byte.
    pub sig_has_non_01x: Vec<bool>,
    /// Count of `LogicVec64` signals with `sig_has_non_01x == true` (O(1) 9-state guard!).
    pub non_01x_vec_count: u32,
    /// Per-signal dirty bit: true iff `sig_packed_*` is ahead of `effective`/`prev_effective`.
    pub sig_bytes_dirty: Vec<bool>,
    /// Compact list of signals needing lazy byte sync before EvalCtx/wave/cov/snapshot reads.
    pub dirty_packed: Vec<SigId>,
    /// Compact 24-byte `Copy` pending delta updates from the bytecode VM fast path.
    pub packed_updates: Vec<PackedDeltaUpdate>,
    /// Per-signal last-changed `tick_stamp` (O(1) `sig'event` check without clearing arrays).
    pub event_tick: Vec<u64>,
    /// Byte ranges of each signal that actually changed in the current delta `(sig, offset, len)`.
    /// Cleared when `tick_stamp` advances. Used for element/field `'event` and `wait on A(i)`.
    pub event_slices: Vec<(SigId, u32, u32)>,
    /// `S'TRANSACTION` with an element/slice prefix exists for some signal (IEEE 1076
    /// §16.2.3); only then does the byte update path record active byte ranges.
    pub has_txn_slices: bool,
    /// Per signal: some `'TRANSACTION` implicit has a slice of it (empty when none).
    pub txn_slice_mark: Vec<bool>,
    /// Active byte ranges of marked signals in the current cycle `(sig, offset, len)`.
    pub txn_slices: Vec<(SigId, u32, u32)>,
    /// Byte ranges written (even if the value did not change) in the current delta.
    /// Used for `S'quiet` / `S'transaction` on subelements. Only recorded when
    /// `has_implicit_attrs` is set.
    pub active_slices: Vec<(SigId, u32, u32)>,
    /// Predictable hot-path flag: the design has implicit `'delayed`/`'stable`/`'quiet`/`'transaction`.
    pub has_implicit_attrs: bool,
    /// The running process's file imported `ieee.numeric_std` (NUMERIC_STD compare warnings).
    pub numeric_std_warn: bool,
    /// Per-signal last-transaction `tick_stamp` (O(1) `sig'active` check, IEEE 1076 §16.2).
    pub active_tick: Vec<u64>,
    /// Per-signal timestamp (fs) of last event / last transaction (`u64::MAX` = never).
    pub last_event_fs: Vec<u64>,
    pub last_active_fs: Vec<u64>,
    /// Active force overrides indexed by `SigId`.
    pub forces: Vec<Option<ForceEntry>>,
    /// Future timed event queue.
    pub queue: BinaryHeap<Reverse<ScheduledEvent>>,
    /// Pending delta-cycle signal updates (supports both full-signal and O(1) partial RAM writes!).
    pub delta_updates: Vec<DeltaUpdate>,
    /// Per-process execution state (local vars + resumable wait frames).
    pub procs: Vec<ProcRuntime>,
    /// Native `library probe` runtime state.
    pub probe: ProbeRuntime,
    /// Captured `report` / `writeline(output, ...)` lines.
    pub output_lines: Vec<String>,
    /// `(output line index, span)` for runtime errors that carry a source span; the CLI
    /// prints an NVC-style snippet after that line.
    pub error_spans: Vec<(usize, forkline_base::Span)>,
    /// NVC-style call stack for the runtime error at output line `.0`, innermost frame first
    /// (`Function F [T return R]`, ..., `Process :top:label`). Built only while unwinding from
    /// an error; never touched on a normal call.
    pub error_trace: Option<(usize, Vec<String>)>,
    /// The trace already ends with its `Process` line.
    pub error_trace_sealed: bool,
    /// NVC trace label per resolved subprogram, keyed by the address of its shared body
    /// (`ResolvedSubprog::body`); the stored `Arc` keeps that address unique. Filled when a
    /// call is first resolved; read only while unwinding from an error.
    pub frame_labels: FastHashMap<usize, (Arc<Vec<SeqStmt>>, Arc<str>)>,
    /// Set only when a signal length check fails: the record element name, or "" for the
    /// whole value. The statement uses it to place the snippet, then clears it.
    pub len_err_field: Option<String>,
    /// Count of assertion / `p_expect_eq` errors.
    pub errors: usize,
    /// Causal provenance. `None` is one pointer and records nothing (`--provenance` off).
    pub provenance: Option<Box<crate::provenance::ProvenanceState>>,
    /// Native coverage counters. `None` is one pointer and records nothing (`--cov` off).
    pub coverage: Option<Box<crate::coverage::CoverageState>>,
    /// Cloneable VHDL-2008 `access` heap arena (`new` / `.all` / `deallocate`).
    pub heap: crate::heap::AccessHeap,
    /// Cloneable VHDL-2008 `protected` object store (`shared variable` instances).
    pub protected: crate::heap::ProtectedStore,
    /// Cloneable VHDL-93 non-protected architecture `shared variable` store (e.g. FPGA BRAM arrays).
    pub arch_shared_vars: FastHashMap<(forkline_elab::InstId, Symbol), SimVal>,
    /// Cloneable VHDL `file` / `std.textio` handle table.
    pub files: crate::heap::FileTable,
    /// Native `tbf_abi_v1` (`caps = 0x1FF`) CoW runtime state.
    pub tbf: crate::tbf::TbfRuntime,
    /// Pending 1-cycle-delayed `A -> next B` obligations for native `-- psl` assertions.
    pub psl_pending_next: Vec<bool>,
    /// Hit counters for native `-- psl cover { P }` properties.
    pub psl_cover_hits: Vec<u32>,
    /// Per-driver values for multi-driver resolved signals (empty when no multi-driver signals).
    pub multi_drivers: FastHashMap<SigId, Vec<(u32, SmallBytes)>>,
    /// Driving processes per signal (`ProcId.0`, drives-whole). Filled from the plan at
    /// Simulator construction; used by `'driving` / `'driving_value`.
    pub all_drivers: Vec<Vec<(u32, bool)>>,
    /// IEEE 1076 projected output waveforms per `(sig, driver)` (flat Vec: zero SipHash overhead!).
    #[allow(clippy::type_complexity)]
    pub driver_waveforms: Vec<((SigId, u32), Vec<(u64, SmallBytes, u32)>)>,
    /// Delayed record-field (sub-offset) waveforms, same keying as `driver_waveforms`.
    /// Transactions are `(time_fs, bytes, assign, sub_offset)` and do not share the
    /// whole-signal `schedule_waveform` fast path (clk `after`).
    #[allow(clippy::type_complexity)]
    pub driver_sub_waveforms: Vec<((SigId, u32), Vec<(u64, SmallBytes, u32, u32)>)>,
    /// O(1) guard bit per `SigId` indicating whether `sig` has ever had a delayed waveform.
    pub has_waveform: Vec<bool>,
    /// Opt-in BRAM read-during-write chaos perturbation (`None` in normal simulation).
    pub rdw_chaos: Option<Box<RdwChaosState>>,
    /// Fail-loud runtime checking (division by zero, unresolved calls, delta oscillation, OOB).
    /// Defaults to `true` (opt out via `--permissive`).
    pub strict_runtime: bool,
    /// Set while the VM runs one interpreted statement as a resumable root body: the
    /// interpreter returns `Done` at the end instead of wrapping to statement 0.
    pub interp_one_shot: bool,
    /// By-reference values (`VmVal::Ext`) for opaque formals of compiled subprograms
    /// (strings, records, ...): only interpreted cold statements read them.
    pub vm_ext: Vec<SimVal>,
    /// Active subprogram call nesting depth (prevents unbounded recursion stack overflow).
    pub call_depth: u16,
    /// Current blocking subprogram for `'path_name` of formals; not a call frame.
    pub hier_sub: Option<(usize, Symbol)>,
    /// Runaway-recursion guard (see `DEFAULT_MAX_CALL_DEPTH`).
    pub max_call_depth: u16,
    /// Interpreter frame-stack cap per process wake (procedures push several frames per level).
    pub max_frame_stack: usize,
    /// Nesting of statement execution on non-process locals maps that are invisible to the
    /// access GC (protected method bodies). GC safe points require this to be 0.
    pub gc_nest: u16,
    /// Name/kind (`true` = variable, `false` = constant) of the declaration being initialized, for
    /// NVC-style `value length N does not match variable X length M` diagnostics.
    pub init_name: Option<(Symbol, bool)>,
    /// The initial value being materialized is a positional aggregate (its index bounds
    /// follow the target's, for the NVC index error): 1 = all elements literal (NVC reports an
    /// aggregate length mismatch), 2 = some element is not a literal (index error), 0 = not one.
    pub init_positional: u8,
    /// Elaboration-time initialization is running: NVC prefixes runtime errors `(init): `.
    pub in_init: bool,
    /// Integer overflow seen by the VM (`exec_binary`), reported from the cold fail path.
    pub vm_int_overflow: Option<(forkline_hir::BinaryOp, i64, i64)>,
    /// Range frames of interpreted subprograms that declare ranged locals (or are nested in a
    /// process); pushed lazily, so most calls only bump `sub_depth`.
    pub sub_frames: Vec<SubRangeFrame>,
    /// Formal array lengths from the most recent `bind_subprogram_params`, consumed when
    /// the subprogram's range frame is pushed. Unconstrained out formals inherit the actual's
    /// length so assignment checks can name the formal (bounds25).
    pub pending_param_vecs: forkline_base::FastHashMap<forkline_base::Symbol, usize>,
    /// Interpreted subprogram call depth (0 = process body).
    pub sub_depth: u32,
    /// Protected-object ids for the bytecode VM's implicit current object (`CallMethod`).
    pub vm_obj_stack: Vec<u32>,
    /// Compiled plan the interpreter may call into for compiled package subprograms
    /// (`None` in interpreter-only runs).
    pub vm_plan: Option<Arc<crate::kernel::SimPlan>>,
    /// Interpreter-to-VM bridge calls (compiled package subprogram bodies run from `EvalCtx`).
    pub vm_bridge_calls: u64,
    /// Native integer arrays of compiled subprogram frames (`VmVal::Arr` handles).
    pub vm_arrs: Vec<VmArr>,
    /// Arena heights recorded by `ArrMark`.
    pub vm_arr_marks: Vec<u32>,
    /// Wave 6: immutable exact 9-state vector entries (`Vec64.w9` handles; index 0 unused).
    /// Each entry holds one Logic9 byte per lane, MSB lane first. Compacted by `l9_gc`.
    pub l9_pool: Vec<[u8; 64]>,
    /// Nesting depth of top-level VM entries (`run_compiled_proc`, `run_compiled_sub`).
    /// `l9_gc` only runs at depth 1, where every live `VmVal` is in a known root.
    pub vm_exec_depth: u32,
    /// True once any exact 9-state value may be live in this activation (pool non-empty
    /// at depth-1 entry, or a pool entry was created since). Hot VM paths test only this.
    pub l9_live: bool,
    /// Per-activation memo of exact 9-state signal loads: (signal index, handle).
    pub l9_sig_memo: Vec<(u32, u16)>,
    /// Maximum delta cycles per timestamp before halting loudly (default 10,000).
    pub max_deltas: u32,
    /// Maximum loop/instruction steps per process activation before halting loudly (default 10,000,000).
    pub max_loop_iters: usize,
    /// Processes suspended on `wait for 0 ns` — wake on the exact next delta cycle (IEEE 1076 §10.2).
    pub next_delta_procs: Vec<ProcId>,
    /// Optional host filesystem confinement hook enforced on VHDL `file_open` and `tbf_hal_*` / `pcap` I/O.
    pub path_confine: Option<PathConfineFn>,
    /// Per-call-site subprogram overload resolution cache (zero-clone `Arc<ResolvedSubprog>`).
    pub overload_cache: FastHashMap<u64, Option<Arc<ResolvedSubprog>>>,
    /// Per-call-site protected method/private-subprogram index cache (`body_decls` index).
    pub prot_method_cache: FastHashMap<u64, Option<usize>>,
    /// Evaluated package-level constant cache keyed by `(file_idx, const_sym)` so constant
    /// initializers backed by pure functions (e.g. `c_Pows := f_init_pows`) evaluate once.
    pub pkg_const_cache: FastHashMap<(usize, Symbol), SimVal>,
    /// Precomputed flag: true iff any subprogram or package alias in the design uses an
    /// operator symbol (`"+"`, `"*"`, `"<"`, etc.). When false, scalar binary/unary ops skip
    /// operator overload lookup completely.
    pub has_user_op_subprogs: bool,
    /// Reusable pool of cleared subprogram `locals` maps (zero-cost on CoW clone).
    pub locals_pool: LocalsPool,
    /// Set once any `SimVal::SubprogSigAlias` is introduced; lets `bind_subprogram_params` skip
    /// scanning `caller_locals` when no subprogram signature aliases exist.
    pub has_subprog_sig_alias: bool,
    /// Set once any local `Decl::Alias` is initialized; lets `assign_var` skip alias scans.
    pub has_local_alias: bool,
}

impl std::fmt::Debug for SimState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SimState")
            .field("now_fs", &self.now_fs)
            .field("delta", &self.delta)
            .field("tick_stamp", &self.tick_stamp)
            .field("stopped", &self.stopped)
            .field("stop_reason", &self.stop_reason)
            .field("exit_code", &self.exit_code)
            .field("errors", &self.errors)
            .field("strict_runtime", &self.strict_runtime)
            .field("has_path_confine", &self.path_confine.is_some())
            .finish_non_exhaustive()
    }
}

impl SimState {
    const LARGE_SIG_THRESHOLD: usize = 256;

    pub fn new(design: &ElaboratedDesign) -> Self {
        let n_sigs = design.signals.len();
        let mut effective = Vec::new();
        let mut large_effective = Vec::new();
        let mut sig_offset = Vec::with_capacity(n_sigs);
        let mut sig_is_large = Vec::with_capacity(n_sigs);
        let mut sig_packed_kind = Vec::with_capacity(n_sigs);
        let mut sig_packed_val = Vec::with_capacity(n_sigs);
        let mut sig_packed_xmask = Vec::with_capacity(n_sigs);
        let mut sig_has_non_01x = Vec::with_capacity(n_sigs);
        let mut non_01x_vec_count = 0u32;

        for sig in &design.signals {
            let pkind = classify_packed_kind(sig);
            sig_packed_kind.push(pkind);
            if sig.state_bytes > Self::LARGE_SIG_THRESHOLD {
                let mut buf = vec![0u8; sig.state_bytes];
                write_default_bytes(sig, &mut buf);
                let slot = large_effective.len();
                large_effective.push(Arc::new(buf));
                sig_offset.push(slot);
                sig_is_large.push(true);
                sig_packed_val.push(0);
                sig_packed_xmask.push(0);
                sig_has_non_01x.push(false);
            } else {
                let off = effective.len();
                effective.resize(off + sig.state_bytes, 0);
                write_default_bytes(sig, &mut effective[off..off + sig.state_bytes]);
                let (pv, px, non_01x) =
                    decode_packed_from_bytes(pkind, &effective[off..off + sig.state_bytes]);
                sig_offset.push(off);
                sig_is_large.push(false);
                sig_packed_val.push(pv);
                sig_packed_xmask.push(px);
                sig_has_non_01x.push(non_01x);
                if non_01x {
                    non_01x_vec_count += 1;
                }
            }
        }
        let prev_effective = effective.clone();
        let large_prev_effective = large_effective.clone();
        let sig_prev_packed_val = sig_packed_val.clone();
        let sig_prev_packed_xmask = sig_packed_xmask.clone();
        let n_procs = design.processes.len();
        let default_confine = DEFAULT_PATH_CONFINE.with(|slot| slot.borrow().clone());
        let mut files = crate::heap::FileTable::new();
        files.path_confine = default_confine.clone();
        let has_user_op_subprogs = design
            .pkg_subprograms
            .keys()
            .any(|&s| design.interner.resolve(s).starts_with('"'))
            || design
                .pkg_aliases
                .keys()
                .any(|&s| design.interner.resolve(s).starts_with('"'))
            || design.instances.iter().any(|inst| {
                inst.local_funcs
                    .keys()
                    .any(|&s| design.interner.resolve(s).starts_with('"'))
            })
            || design.processes.iter().any(|p| {
                if let forkline_elab::ElabProcKind::Sequential { decls, .. } = &p.kind {
                    decls.iter().any(|d| {
                        matches!(
                            d,
                            forkline_hir::Decl::Subprogram { name, body: Some(_), .. }
                                if design.interner.resolve(*name).starts_with('"')
                        )
                    })
                } else {
                    false
                }
            });
        Self {
            now_fs: 0,
            delta: 0,
            tick_stamp: 1,
            next_seq: 0,
            stopped: false,
            stop_reason: StopReason::NotRun,
            exit_code: 0,
            effective,
            prev_effective,
            large_effective,
            large_prev_effective,
            sig_offset,
            sig_is_large,
            sig_packed_kind,
            sig_packed_val,
            sig_packed_xmask,
            sig_prev_packed_val,
            sig_prev_packed_xmask,
            sig_has_non_01x,
            non_01x_vec_count,
            sig_bytes_dirty: vec![false; n_sigs],
            dirty_packed: Vec::new(),
            packed_updates: Vec::new(),
            event_tick: vec![0u64; n_sigs],
            event_slices: Vec::new(),
            has_txn_slices: false,
            txn_slice_mark: Vec::new(),
            txn_slices: Vec::new(),
            active_slices: Vec::new(),
            has_implicit_attrs: !design.implicit_attrs.is_empty(),
            numeric_std_warn: false,
            active_tick: vec![0u64; n_sigs],
            last_event_fs: vec![u64::MAX; n_sigs],
            last_active_fs: vec![u64::MAX; n_sigs],
            forces: vec![None; n_sigs],
            queue: BinaryHeap::new(),
            delta_updates: Vec::new(),
            procs: vec![ProcRuntime::new(); n_procs],
            probe: ProbeRuntime::default(),
            output_lines: Vec::new(),
            error_spans: Vec::new(),
            error_trace: None,
            error_trace_sealed: false,
            frame_labels: FastHashMap::default(),
            len_err_field: None,
            errors: 0,
            provenance: None,
            coverage: None,
            heap: crate::heap::AccessHeap::new(),
            protected: crate::heap::ProtectedStore::new(),
            arch_shared_vars: FastHashMap::default(),
            files,
            tbf: crate::tbf::TbfRuntime::new(),
            psl_pending_next: vec![false; design.psl_asserts.len()],
            psl_cover_hits: vec![0u32; design.psl_asserts.len()],
            multi_drivers: FastHashMap::default(),
            all_drivers: Vec::new(),
            driver_waveforms: Vec::new(),
            driver_sub_waveforms: Vec::new(),
            has_waveform: vec![false; n_sigs],
            rdw_chaos: None,
            strict_runtime: true,
            interp_one_shot: false,
            vm_ext: Vec::new(),
            call_depth: 0,
            hier_sub: None,
            max_call_depth: thread_max_call_depth(),
            max_frame_stack: 128.max(4 * thread_max_call_depth() as usize),
            gc_nest: 0,
            init_name: None,
            init_positional: 0,
            in_init: false,
            vm_int_overflow: None,
            sub_frames: Vec::new(),
            pending_param_vecs: Default::default(),
            sub_depth: 0,
            vm_obj_stack: Vec::new(),
            vm_plan: None,
            vm_bridge_calls: 0,
            vm_arrs: Vec::new(),
            vm_arr_marks: Vec::new(),
            l9_pool: vec![[0u8; 64]],
            vm_exec_depth: 0,
            l9_live: false,
            l9_sig_memo: Vec::new(),
            max_deltas: 10_000,
            max_loop_iters: 10_000_000,
            next_delta_procs: Vec::new(),
            path_confine: default_confine,
            overload_cache: FastHashMap::default(),
            prot_method_cache: FastHashMap::default(),
            pkg_const_cache: FastHashMap::default(),
            has_user_op_subprogs,
            locals_pool: LocalsPool::default(),
            has_subprog_sig_alias: false,
            has_local_alias: false,
        }
    }

    /// Zero-allocation in-place CoW snapshot restore: reuses all pre-allocated `Vec`/`BinaryHeap`
    /// buffers in `self`, eliminating per-fault `HeapAlloc`/`HeapFree` contention across threads!
    pub fn restore_from(&mut self, src: &SimState) {
        self.now_fs = src.now_fs;
        self.delta = src.delta;
        self.tick_stamp = src.tick_stamp;
        self.next_seq = src.next_seq;
        self.stopped = src.stopped;
        self.stop_reason = src.stop_reason;
        self.exit_code = src.exit_code;
        self.effective.clone_from(&src.effective);
        self.prev_effective.clone_from(&src.prev_effective);
        self.large_effective.clone_from(&src.large_effective);
        self.large_prev_effective.clone_from(&src.large_prev_effective);
        if self.sig_offset.len() != src.sig_offset.len() {
            self.sig_offset.clone_from(&src.sig_offset);
            self.sig_is_large.clone_from(&src.sig_is_large);
            self.sig_packed_kind.clone_from(&src.sig_packed_kind);
        }
        self.sig_packed_val.clone_from(&src.sig_packed_val);
        self.sig_packed_xmask.clone_from(&src.sig_packed_xmask);
        self.sig_prev_packed_val.clone_from(&src.sig_prev_packed_val);
        self.sig_prev_packed_xmask.clone_from(&src.sig_prev_packed_xmask);
        self.sig_has_non_01x.clone_from(&src.sig_has_non_01x);
        self.non_01x_vec_count = src.non_01x_vec_count;
        self.sig_bytes_dirty.clone_from(&src.sig_bytes_dirty);
        self.dirty_packed.clone_from(&src.dirty_packed);
        self.packed_updates.clone_from(&src.packed_updates);
        self.event_tick.clone_from(&src.event_tick);
        self.event_slices.clone_from(&src.event_slices);
        self.has_txn_slices = src.has_txn_slices;
        self.txn_slice_mark.clone_from(&src.txn_slice_mark);
        self.txn_slices.clone_from(&src.txn_slices);
        self.active_slices.clone_from(&src.active_slices);
        self.has_implicit_attrs = src.has_implicit_attrs;
        self.numeric_std_warn = src.numeric_std_warn;
        self.active_tick.clone_from(&src.active_tick);
        self.last_event_fs.clone_from(&src.last_event_fs);
        self.last_active_fs.clone_from(&src.last_active_fs);
        self.forces.clone_from(&src.forces);
        self.queue.clear();
        self.queue.extend(src.queue.iter().cloned());
        self.delta_updates.clone_from(&src.delta_updates);
        if self.procs.len() == src.procs.len() {
            for (d, s) in self.procs.iter_mut().zip(src.procs.iter()) {
                d.ready = s.ready;
                d.wait = s.wait.clone();
                d.stack.clone_from(&s.stack);
                if d.locals.is_empty() && s.locals.is_empty() {
                    // fast no-op
                } else {
                    d.locals.clone_from(&s.locals);
                }
                if !d.real_ranges.is_empty() || !s.real_ranges.is_empty() {
                    d.real_ranges.clone_from(&s.real_ranges);
                }
                if !d.local_ranges.is_empty() || !s.local_ranges.is_empty() {
                    d.local_ranges.clone_from(&s.local_ranges);
                }
                if !d.local_vec_lens.is_empty() || !s.local_vec_lens.is_empty() {
                    d.local_vec_lens.clone_from(&s.local_vec_lens);
                }
                d.vm_pc = s.vm_pc;
                d.vm_locals.clone_from(&s.vm_locals);
                d.vm_interp_pending = s.vm_interp_pending;
            }
        } else {
            self.procs.clone_from(&src.procs);
        }
        self.probe.clone_from(&src.probe);
        self.output_lines.clone_from(&src.output_lines);
        self.errors = src.errors;
        self.provenance.clone_from(&src.provenance);
        self.coverage.clone_from(&src.coverage);
        self.heap.clone_from(&src.heap);
        self.protected.clone_from(&src.protected);
        self.vm_obj_stack.clone_from(&src.vm_obj_stack);
        self.vm_plan.clone_from(&src.vm_plan);
        self.vm_bridge_calls = src.vm_bridge_calls;
        self.vm_arrs.clone_from(&src.vm_arrs);
        self.vm_arr_marks.clone_from(&src.vm_arr_marks);
        self.l9_pool.clone_from(&src.l9_pool);
        self.l9_sig_memo.clone_from(&src.l9_sig_memo);
        if !self.arch_shared_vars.is_empty() || !src.arch_shared_vars.is_empty() {
            self.arch_shared_vars.clone_from(&src.arch_shared_vars);
        }
        self.files.clone_from(&src.files);
        self.tbf.clone_from(&src.tbf);
        self.psl_pending_next.clone_from(&src.psl_pending_next);
        self.psl_cover_hits.clone_from(&src.psl_cover_hits);
        if !self.multi_drivers.is_empty() || !src.multi_drivers.is_empty() {
            self.multi_drivers.clone_from(&src.multi_drivers);
        }
        if self.all_drivers != src.all_drivers {
            self.all_drivers.clone_from(&src.all_drivers);
        }
        if self.driver_waveforms.len() == src.driver_waveforms.len() {
            for (d, s) in self.driver_waveforms.iter_mut().zip(src.driver_waveforms.iter()) {
                d.0 = s.0;
                d.1.clone_from(&s.1);
            }
        } else {
            self.driver_waveforms.clone_from(&src.driver_waveforms);
        }
        if self.driver_sub_waveforms.len() == src.driver_sub_waveforms.len() {
            for (d, s) in self.driver_sub_waveforms.iter_mut().zip(src.driver_sub_waveforms.iter()) {
                d.0 = s.0;
                d.1.clone_from(&s.1);
            }
        } else {
            self.driver_sub_waveforms.clone_from(&src.driver_sub_waveforms);
        }
        self.has_waveform.clone_from(&src.has_waveform);
        self.rdw_chaos.clone_from(&src.rdw_chaos);
        self.strict_runtime = src.strict_runtime;
        self.call_depth = src.call_depth;
        self.hier_sub = src.hier_sub;
        self.max_deltas = src.max_deltas;
        self.max_loop_iters = src.max_loop_iters;
        self.max_call_depth = src.max_call_depth;
        self.max_frame_stack = src.max_frame_stack;
        self.next_delta_procs.clone_from(&src.next_delta_procs);
        self.path_confine.clone_from(&src.path_confine);
    }

    pub fn set_path_confine(&mut self, confine: impl Into<Option<PathConfineFn>>) {
        let c = confine.into();
        self.files.path_confine = c.clone();
        self.path_confine = c;
    }

    pub fn check_path_confine(
        &self,
        path: &str,
        must_exist: bool,
    ) -> Result<std::path::PathBuf, String> {
        if let Some(ref f) = self.path_confine {
            f(path, must_exist)
        } else {
            Ok(std::path::PathBuf::from(path))
        }
    }

    #[inline(always)]
    pub fn sig_edge_flags(&self, sig: SigId) -> (bool, bool) {
        let si = sig.0 as usize;
        match self.sig_packed_kind[si] {
            PackedKind::Logic9 => {
                let prev = Logic9::from_byte(self.sig_prev_packed_val[si] as u8).to_x01();
                let curr = Logic9::from_byte(self.sig_packed_val[si] as u8).to_x01();
                (
                    prev == Logic9::Zero && curr == Logic9::One,
                    prev == Logic9::One && curr == Logic9::Zero,
                )
            }
            PackedKind::BitEnum | PackedKind::Bool | PackedKind::Enum => {
                let prev = self.sig_prev_packed_val[si];
                let curr = self.sig_packed_val[si];
                (prev == 0 && curr != 0, prev != 0 && curr == 0)
            }
            _ => (false, false),
        }
    }

    #[inline(always)]
    pub fn is_edge(&self, sig: SigId, rising: bool) -> bool {
        let (r, f) = self.sig_edge_flags(sig);
        if rising { r } else { f }
    }

    pub fn release_force(&mut self, sig: SigId) {
        if let Some(entry) = self.forces.get_mut(sig.0 as usize).and_then(Option::take)
            && !entry.saved_bytes.is_empty()
        {
            let restored = if let Some(drvs) = self.multi_drivers.get(&sig) {
                crate::value::resolve_logic_drivers_with_fallback(
                    drvs,
                    &entry.saved_bytes,
                    entry.saved_bytes.len(),
                )
            } else {
                entry.saved_bytes
            };
            self.push_delta_assign(
                sig,
                restored,
                true,
                crate::provenance::NO_ASSIGN,
                crate::provenance::WriteKind::Normal,
            );
        }
    }

    pub fn release_all_forces(&mut self) {
        for idx in 0..self.forces.len() {
            if self.forces[idx].is_some() {
                self.release_force(SigId(idx as u32));
            }
        }
    }

    #[cold]
    pub fn report_runtime_error(&mut self, msg: impl std::fmt::Display) {
        self.errors += 1;
        self.stopped = true;
        self.exit_code = 1;
        let init = if self.in_init { "(init): " } else { "" };
        self.output_lines.push(format!(
            "** Error: {init}{msg} (@ {} ns)",
            self.now_fs / 1_000_000
        ));
    }

    /// Output line of the error a trace frame belongs to: the most recent `** ` line, when it
    /// is an error.
    fn trace_error_line(&self) -> Option<usize> {
        let i = self.output_lines.iter().rposition(|l| l.starts_with("** "))?;
        self.output_lines[i].starts_with("** Error: ").then_some(i)
    }

    /// A subprogram call returned while stopped on a runtime error: add its frame.
    #[cold]
    #[inline(never)]
    pub fn push_trace_frame(&mut self, label: &str) {
        if !self.stopped || self.errors == 0 || self.error_trace_sealed || label.is_empty() {
            return;
        }
        let Some(line) = self.trace_error_line() else { return };
        match &mut self.error_trace {
            Some((l, frames)) if *l == line => {
                if frames.len() < 256 {
                    frames.push(label.to_owned());
                }
            }
            _ => self.error_trace = Some((line, vec![label.to_owned()])),
        }
    }

    /// A process stopped on a runtime error: close the trace with `Process :path:label`
    /// (`proc_name` is the elaborated `.top.blk.label` name).
    #[cold]
    #[inline(never)]
    pub fn seal_trace(&mut self, proc_name: &str) {
        if self.errors == 0 || self.error_trace_sealed {
            return;
        }
        let Some(line) = self.trace_error_line() else { return };
        let label = nvc_process_label(proc_name);
        match &mut self.error_trace {
            Some((l, frames)) if *l == line => frames.push(label),
            _ => self.error_trace = Some((line, vec![label])),
        }
        self.error_trace_sealed = true;
    }

    /// Runtime error with the source span of the failing expression (snippet in the CLI).
    #[cold]
    #[inline(never)]
    pub fn report_runtime_error_at(&mut self, msg: impl std::fmt::Display, span: forkline_base::Span) {
        self.report_runtime_error(msg);
        if span != forkline_base::Span::DUMMY {
            self.error_spans.push((self.output_lines.len() - 1, span));
        }
    }

    /// Give the most recent runtime error a source span if it has none yet.
    #[cold]
    #[inline(never)]
    pub fn attach_span_to_last_error(&mut self, span: forkline_base::Span) {
        let Some(last) = self.output_lines.len().checked_sub(1) else { return };
        if self.errors == 0
            || span == forkline_base::Span::DUMMY
            || !self.output_lines[last].starts_with("** Error: ")
            || self.error_spans.last().is_some_and(|(i, _)| *i == last)
        {
            return;
        }
        self.error_spans.push((last, span));
    }

    pub fn report_warning(&mut self, msg: impl std::fmt::Display) {
        self.output_lines.push(format!(
            "** Warning: {msg} (@ {} ns)",
            self.now_fs / 1_000_000
        ));
    }

    #[inline(always)]
    pub fn sig_bytes(&self, design: &ElaboratedDesign, sig: SigId) -> &[u8] {
        let idx = sig.0 as usize;
        if self.sig_is_large[idx] {
            self.large_effective[self.sig_offset[idx]].as_slice()
        } else {
            let off = self.sig_offset[idx];
            let len = design.signal(sig).state_bytes;
            &self.effective[off..off + len]
        }
    }

    #[inline(always)]
    pub fn prev_sig_bytes(&self, design: &ElaboratedDesign, sig: SigId) -> &[u8] {
        let idx = sig.0 as usize;
        if self.sig_is_large[idx] {
            self.large_prev_effective[self.sig_offset[idx]].as_slice()
        } else {
            let off = self.sig_offset[idx];
            let len = design.signal(sig).state_bytes;
            &self.prev_effective[off..off + len]
        }
    }

    #[inline(always)]
    fn set_non_01x(&mut self, idx: usize, new_flag: bool) {
        let old = self.sig_has_non_01x[idx];
        if old != new_flag {
            self.sig_has_non_01x[idx] = new_flag;
            if new_flag {
                self.non_01x_vec_count += 1;
            } else {
                self.non_01x_vec_count = self.non_01x_vec_count.saturating_sub(1);
            }
        }
    }

    /// Sync a single dirty packed signal into `effective` and `prev_effective`.
    #[inline]
    pub fn sync_one_sig(&mut self, design: &ElaboratedDesign, sig: SigId) {
        let idx = sig.0 as usize;
        if !self.sig_bytes_dirty[idx] {
            return;
        }
        self.sig_bytes_dirty[idx] = false;
        let kind = self.sig_packed_kind[idx];
        if kind == PackedKind::None || self.sig_is_large[idx] {
            return;
        }
        let off = self.sig_offset[idx];
        let len = design.signal(sig).state_bytes;
        encode_packed_to_bytes(
            kind,
            self.sig_prev_packed_val[idx],
            self.sig_prev_packed_xmask[idx],
            &mut self.prev_effective[off..off + len],
        );
        encode_packed_to_bytes(
            kind,
            self.sig_packed_val[idx],
            self.sig_packed_xmask[idx],
            &mut self.effective[off..off + len],
        );
    }

    /// Materialize all lazily-buffered packed signal updates into `effective`/`prev_effective`.
    /// O(1) no-op when no packed signals are dirty.
    #[inline(always)]
    pub fn sync_dirty_bytes(&mut self, design: &ElaboratedDesign) {
        if !self.dirty_packed.is_empty() {
            self.sync_dirty_bytes_slow(design);
        }
    }

    #[cold]
    fn sync_dirty_bytes_slow(&mut self, design: &ElaboratedDesign) {
        let mut i = 0usize;
        while i < self.dirty_packed.len() {
            let sig = self.dirty_packed[i];
            i += 1;
            let idx = sig.0 as usize;
            if !self.sig_bytes_dirty[idx] {
                continue;
            }
            self.sig_bytes_dirty[idx] = false;
            let kind = self.sig_packed_kind[idx];
            if kind == PackedKind::None || self.sig_is_large[idx] {
                continue;
            }
            let off = self.sig_offset[idx];
            let len = design.signal(sig).state_bytes;
            encode_packed_to_bytes(
                kind,
                self.sig_prev_packed_val[idx],
                self.sig_prev_packed_xmask[idx],
                &mut self.prev_effective[off..off + len],
            );
            encode_packed_to_bytes(
                kind,
                self.sig_packed_val[idx],
                self.sig_packed_xmask[idx],
                &mut self.effective[off..off + len],
            );
        }
        self.dirty_packed.clear();
    }

    /// Write initial bytes into both `effective` and `prev_effective` (used at t=0 init).
    pub fn write_init_bytes(&mut self, design: &ElaboratedDesign, sig: SigId, bytes: &[u8]) {
        self.write_init_sub_bytes(design, sig, 0, bytes);
    }

    /// Write initial bytes into a sub-slice of both `effective` and `prev_effective` (used at t=0 init).
    pub fn write_init_sub_bytes(
        &mut self,
        design: &ElaboratedDesign,
        sig: SigId,
        sub_offset: usize,
        bytes: &[u8],
    ) {
        let idx = sig.0 as usize;
        if self.sig_is_large[idx] {
            let slot = self.sig_offset[idx];
            let dst = Arc::make_mut(&mut self.large_effective[slot]);
            let end = (sub_offset + bytes.len()).min(dst.len());
            let n = end.saturating_sub(sub_offset);
            if n > 0 {
                dst[sub_offset..end].copy_from_slice(&bytes[..n]);
                self.large_prev_effective[slot] = Arc::clone(&self.large_effective[slot]);
            }
        } else {
            let base = self.sig_offset[idx];
            let state_bytes = design.signal(sig).state_bytes;
            let start = base + sub_offset;
            let end = (start + bytes.len()).min(base + state_bytes);
            let n = end.saturating_sub(start);
            if n > 0 {
                self.effective[start..end].copy_from_slice(&bytes[..n]);
                self.prev_effective[start..end].copy_from_slice(&bytes[..n]);
                let pkind = self.sig_packed_kind[idx];
                if pkind != PackedKind::None {
                    let (pv, px, non_01x) =
                        decode_packed_from_bytes(pkind, &self.effective[base..base + state_bytes]);
                    self.sig_packed_val[idx] = pv;
                    self.sig_packed_xmask[idx] = px;
                    self.sig_prev_packed_val[idx] = pv;
                    self.sig_prev_packed_xmask[idx] = px;
                    self.sig_bytes_dirty[idx] = false;
                    self.set_non_01x(idx, non_01x);
                }
            }
        }
    }

    /// Fast O(1) delta write for packed <=64-bit signals (zero byte encode, zero memcmp/memcpy!).
    #[inline(always)]
    pub fn apply_packed_write(
        &mut self,
        design: &ElaboratedDesign,
        sig: SigId,
        val: u64,
        xmask: u64,
    ) -> bool {
        let idx = sig.0 as usize;
        if self.has_implicit_attrs {
            record_active_slice_cold(
                &mut self.active_slices,
                sig,
                0,
                design.signal(sig).state_bytes as u32,
            );
        }
        if self.sig_has_non_01x[idx] {
            let len = design.signal(sig).state_bytes.min(64);
            let mut buf = [0u8; 64];
            encode_packed_to_bytes(self.sig_packed_kind[idx], val, xmask, &mut buf[..len]);
            return self.apply_sig_write(design, sig, 0, &buf[..len]);
        }
        if self.sig_packed_val[idx] == val && self.sig_packed_xmask[idx] == xmask {
            return false;
        }
        self.sig_prev_packed_val[idx] = self.sig_packed_val[idx];
        self.sig_prev_packed_xmask[idx] = self.sig_packed_xmask[idx];
        self.sig_packed_val[idx] = val;
        self.sig_packed_xmask[idx] = xmask;
        if !self.sig_bytes_dirty[idx] {
            self.sig_bytes_dirty[idx] = true;
            self.dirty_packed.push(sig);
        }
        let kind = self.sig_packed_kind[idx];
        let len = design.signal(sig).state_bytes.min(64);
        let mut oldb = [0u8; 64];
        let mut newb = [0u8; 64];
        encode_packed_to_bytes(
            kind,
            self.sig_prev_packed_val[idx],
            self.sig_prev_packed_xmask[idx],
            &mut oldb[..len],
        );
        encode_packed_to_bytes(kind, val, xmask, &mut newb[..len]);
        record_event_spans(&mut self.event_slices, sig, 0, &oldb[..len], &newb[..len]);
        true
    }

    /// Apply a delta update to `sig` at `sub_offset`, returning `true` iff any byte changed.
    #[inline]
    pub fn apply_sig_write(
        &mut self,
        design: &ElaboratedDesign,
        sig: SigId,
        sub_offset: usize,
        bytes: &[u8],
    ) -> bool {
        let idx = sig.0 as usize;
        if self.has_implicit_attrs {
            record_active_slice_cold(
                &mut self.active_slices,
                sig,
                sub_offset as u32,
                bytes.len() as u32,
            );
        }
        if self.sig_is_large[idx] {
            let slot = self.sig_offset[idx];
            let cur_len = self.large_effective[slot].len();
            let end = (sub_offset + bytes.len()).min(cur_len);
            let len = end.saturating_sub(sub_offset);
            if len == 0 || self.large_effective[slot][sub_offset..end] == bytes[..len] {
                return false;
            }
            if (sub_offset == 0 && len == cur_len)
                || Arc::ptr_eq(&self.large_prev_effective[slot], &self.large_effective[slot])
            {
                self.large_prev_effective[slot] = Arc::clone(&self.large_effective[slot]);
            } else {
                let prev_dst = Arc::make_mut(&mut self.large_prev_effective[slot]);
                prev_dst[sub_offset..end]
                    .copy_from_slice(&self.large_effective[slot][sub_offset..end]);
            }
            let dst = Arc::make_mut(&mut self.large_effective[slot]);
            dst[sub_offset..end].copy_from_slice(&bytes[..len]);
            record_event_spans(
                &mut self.event_slices,
                sig,
                sub_offset,
                &self.large_prev_effective[slot][sub_offset..end],
                &self.large_effective[slot][sub_offset..end],
            );
            true
        } else {
            if self.sig_bytes_dirty[idx] {
                self.sync_one_sig(design, sig);
            }
            let base = self.sig_offset[idx];
            let max_end = base + design.signal(sig).state_bytes;
            let start = base + sub_offset;
            let end = (start + bytes.len()).min(max_end);
            let len = end.saturating_sub(start);
            if len == 0 || self.effective[start..end] == bytes[..len] {
                return false;
            }
            self.prev_effective[start..end].copy_from_slice(&self.effective[start..end]);
            self.effective[start..end].copy_from_slice(&bytes[..len]);
            record_event_spans(
                &mut self.event_slices,
                sig,
                sub_offset,
                &self.prev_effective[start..end],
                &self.effective[start..end],
            );
            let pkind = self.sig_packed_kind[idx];
            if pkind != PackedKind::None {
                self.sig_prev_packed_val[idx] = self.sig_packed_val[idx];
                self.sig_prev_packed_xmask[idx] = self.sig_packed_xmask[idx];
                let (pv, px, non_01x) =
                    decode_packed_from_bytes(pkind, &self.effective[base..max_end]);
                self.sig_packed_val[idx] = pv;
                self.sig_packed_xmask[idx] = px;
                self.set_non_01x(idx, non_01x);
            }
            true
        }
    }

    #[inline(always)]
    pub fn has_pending_deltas(&self) -> bool {
        !self.delta_updates.is_empty() || !self.packed_updates.is_empty()
    }

    #[inline(always)]
    pub fn push_packed_delta(&mut self, sig: SigId, val: u64, xmask: u64, assign: u32) {
        // IEEE 1076-2008 §14.7.3.1: last assignment in the same delta overwrites earlier
        // assignments to the same single-driver signal without firing a phantom intermediate event.
        // Drop any earlier sub-element `delta_updates` for `sig` (e.g. `r_Shift(0) <= '1'`
        // followed by `r_Shift <= '1' & i_TX_Byte & '0'`), since `apply_delta_updates` flushes
        // `packed_updates` before `delta_updates`.
        if !self.delta_updates.is_empty() {
            self.delta_updates.retain(|u| u.sig != sig || u.is_override);
        }
        for prev in self.packed_updates.iter_mut().rev() {
            if prev.sig == sig {
                prev.val = val;
                prev.xmask = xmask;
                prev.assign = assign;
                return;
            }
        }
        self.packed_updates.push(PackedDeltaUpdate {
            sig,
            assign,
            val,
            xmask,
        });
    }

    pub fn cow_register_bytes(&self) -> usize {
        self.effective.len()
    }

    #[inline(always)]
    pub fn has_event(&self, sig: SigId) -> bool {
        self.tick_stamp > 0 && self.event_tick[sig.0 as usize] == self.tick_stamp
    }

    /// `true` iff `sig` had an event this delta *and* the `[off, off+len)` slice's bytes
    /// actually changed in that update. Uses the same `tick_stamp > 0` / `event_tick`
    /// initialization guard as [`Self::has_event`]; does not compare against a previous cycle.
    #[inline]
    pub fn has_event_slice(&self, sig: SigId, off: usize, len: usize) -> bool {
        if !self.has_event(sig) || len == 0 {
            return false;
        }
        let start = off as u32;
        let end = start.saturating_add(len as u32);
        self.event_slices.iter().any(|&(s, o, l)| {
            s == sig && o < end && start < o.saturating_add(l)
        })
    }

    /// Whether a `wait on` sensitivity is triggered by the current delta's events.
    #[inline]
    pub fn wait_sense_event(&self, sense: &WaitSense) -> bool {
        match sense.slice {
            None => self.has_event(sense.sig),
            Some((off, len)) => self.has_event_slice(sense.sig, off as usize, len as usize),
        }
    }

    #[inline(always)]
    pub fn is_active(&self, sig: SigId) -> bool {
        self.tick_stamp > 0 && self.active_tick[sig.0 as usize] == self.tick_stamp
    }

    /// True when `sig` had a transaction this delta on a range overlapping `[off, off+len)`.
    /// `len == 0` means the whole signal.
    pub fn has_active_slice(&self, sig: SigId, off: u32, len: u32) -> bool {
        if self.tick_stamp == 0 || self.active_tick[sig.0 as usize] != self.tick_stamp {
            return false;
        }
        if len == 0 {
            return true;
        }
        self.active_slices.iter().any(|&(s, o, l)| {
            s == sig && implicit_ranges_overlap(off, len, o, l)
        })
    }

    pub fn schedule_event(&mut self, time_fs: u64, kind: EventKind) {
        let seq = self.next_seq;
        self.next_seq += 1;
        self.queue.push(Reverse(ScheduledEvent {
            time_fs,
            seq,
            kind,
        }));
    }

    pub fn push_delta(&mut self, sig: SigId, bytes: SmallBytes, is_override: bool) {
        let kind = if is_override {
            crate::provenance::WriteKind::Force
        } else {
            crate::provenance::WriteKind::Normal
        };
        self.push_delta_assign(sig, bytes, is_override, crate::provenance::NO_ASSIGN, kind);
    }

    pub fn push_delta_at(
        &mut self,
        sig: SigId,
        sub_offset: usize,
        bytes: SmallBytes,
        is_override: bool,
    ) {
        let kind = if is_override {
            crate::provenance::WriteKind::Force
        } else {
            crate::provenance::WriteKind::Normal
        };
        self.push_delta_at_assign(
            sig,
            sub_offset,
            bytes,
            is_override,
            crate::provenance::NO_ASSIGN,
            kind,
        );
    }

    pub fn push_delta_assign(
        &mut self,
        sig: SigId,
        bytes: SmallBytes,
        is_override: bool,
        assign: u32,
        kind: crate::provenance::WriteKind,
    ) {
        self.push_delta_at_assign(sig, 0, bytes, is_override, assign, kind);
    }

    pub fn push_delta_at_assign(
        &mut self,
        sig: SigId,
        sub_offset: usize,
        bytes: SmallBytes,
        is_override: bool,
        assign: u32,
        kind: crate::provenance::WriteKind,
    ) {
        self.push_delta_at_drv(sig, sub_offset, bytes, is_override, assign, kind, u32::MAX);
    }

    pub fn push_delta_drv(
        &mut self,
        sig: SigId,
        bytes: SmallBytes,
        is_override: bool,
        assign: u32,
        kind: crate::provenance::WriteKind,
        driver: u32,
    ) {
        self.push_delta_at_drv(sig, 0, bytes, is_override, assign, kind, driver);
    }

    #[allow(clippy::too_many_arguments)]
    pub fn push_delta_at_drv(
        &mut self,
        sig: SigId,
        sub_offset: usize,
        bytes: SmallBytes,
        is_override: bool,
        assign: u32,
        kind: crate::provenance::WriteKind,
        driver: u32,
    ) {
        // IEEE 1076-2008 §14.7.3.1: within a single delta cycle, a subsequent assignment from the
        // same driver (or repeated same-time `Deposit`, e.g. `ForklineTb::set_int`) to the exact
        // same slice overwrites the earlier transaction in O(1) without growing `delta_updates`.
        if (!is_override && driver != u32::MAX) || kind == crate::provenance::WriteKind::Deposit {
            for prev in self.delta_updates.iter_mut().rev() {
                if prev.sig == sig
                    && prev.driver == driver
                    && prev.kind == kind
                    && prev.is_override == is_override
                    && prev.sub_offset == sub_offset
                    && prev.bytes.len() == bytes.len()
                {
                    prev.bytes = bytes;
                    prev.assign = assign;
                    return;
                }
            }
        }
        self.delta_updates.push(DeltaUpdate {
            sig,
            sub_offset,
            bytes,
            is_override,
            assign,
            kind,
            driver,
        });
    }

    /// Look up an existing projected waveform vector for `(sig, driver)` without hashing.
    #[inline]
    /// True when the `(sig, driver)` projected waveform (whole or sub-element) has a
    /// transaction due at or before `t`, i.e. a `WaveformTick` at `t` does something.
    pub fn waveform_has_due(&self, sig: SigId, driver: u32, t: u64) -> bool {
        let key = (sig, driver);
        (self.has_waveform[sig.0 as usize]
            && self
                .driver_waveforms
                .iter()
                .any(|(k, v)| *k == key && v.first().is_some_and(|e| e.0 <= t)))
            || self
                .driver_sub_waveforms
                .iter()
                .any(|(k, v)| *k == key && v.iter().any(|e| e.0 <= t))
    }

    pub fn get_waveform_mut(
        &mut self,
        sig: SigId,
        driver: u32,
    ) -> Option<&mut Vec<(u64, SmallBytes, u32)>> {
        if !self.has_waveform[sig.0 as usize] {
            return None;
        }
        let key = (sig, driver);
        self.driver_waveforms
            .iter_mut()
            .find(|(k, _)| *k == key)
            .map(|(_, v)| v)
    }

    #[inline]
    fn get_or_insert_waveform_mut(
        &mut self,
        sig: SigId,
        driver: u32,
    ) -> &mut Vec<(u64, SmallBytes, u32)> {
        self.has_waveform[sig.0 as usize] = true;
        let key = (sig, driver);
        if let Some(pos) = self.driver_waveforms.iter().position(|(k, _)| *k == key) {
            &mut self.driver_waveforms[pos].1
        } else {
            self.driver_waveforms.push((key, Vec::with_capacity(2)));
            &mut self.driver_waveforms.last_mut().unwrap().1
        }
    }

    /// Cancel any pending projected waveform transactions for `(sig, driver)` when a zero-delay
    /// assignment occurs on the same driver (IEEE 1076 §10.5.2.2 Step 1 for `t_new = now_fs`).
    #[inline(always)]
    pub fn cancel_driver_waveform(&mut self, sig: SigId, driver: u32) {
        if !self.has_waveform[sig.0 as usize] {
            return;
        }
        if let Some(wf) = self.get_waveform_mut(sig, driver) {
            wf.clear();
        }
        self.clear_sub_waveforms(sig, driver);
    }

    fn ranges_overlap(a: u32, al: u32, b: u32, bl: u32) -> bool {
        a < b.saturating_add(bl) && b < a.saturating_add(al)
    }

    fn get_sub_waveform_mut(
        &mut self,
        sig: SigId,
        driver: u32,
    ) -> Option<&mut Vec<(u64, SmallBytes, u32, u32)>> {
        if !self.has_waveform[sig.0 as usize] {
            return None;
        }
        let key = (sig, driver);
        self.driver_sub_waveforms
            .iter_mut()
            .find(|(k, _)| *k == key)
            .map(|(_, v)| v)
    }

    fn get_or_insert_sub_waveform_mut(
        &mut self,
        sig: SigId,
        driver: u32,
    ) -> &mut Vec<(u64, SmallBytes, u32, u32)> {
        self.has_waveform[sig.0 as usize] = true;
        let key = (sig, driver);
        if let Some(pos) = self.driver_sub_waveforms.iter().position(|(k, _)| *k == key) {
            &mut self.driver_sub_waveforms[pos].1
        } else {
            self.driver_sub_waveforms.push((key, Vec::with_capacity(2)));
            &mut self.driver_sub_waveforms.last_mut().unwrap().1
        }
    }

    /// Drop every pending sub-offset transaction for `(sig, driver)`.
    pub fn clear_sub_waveforms(&mut self, sig: SigId, driver: u32) {
        if !self.has_waveform[sig.0 as usize] {
            return;
        }
        if let Some(wf) = self.get_sub_waveform_mut(sig, driver) {
            wf.clear();
        }
    }

    /// Inertial cancel of future sub-offset transactions that overlap `[off, off+len)`.
    pub fn cancel_overlapping_sub_waveforms(&mut self, sig: SigId, driver: u32, off: u32, len: u32) {
        if !self.has_waveform[sig.0 as usize] {
            return;
        }
        if let Some(wf) = self.get_sub_waveform_mut(sig, driver) {
            wf.retain(|(_, b, _, o)| !Self::ranges_overlap(*o, b.len() as u32, off, len));
        }
    }

    /// Take every due sub-offset transaction at or before `now_fs` (caller applies them).
    pub fn drain_due_sub_waveforms(
        &mut self,
        sig: SigId,
        driver: u32,
        now_fs: u64,
    ) -> Vec<(SmallBytes, u32, u32)> {
        let mut due = Vec::new();
        if let Some(wf) = self.get_sub_waveform_mut(sig, driver) {
            let mut i = 0usize;
            while i < wf.len() {
                if wf[i].0 <= now_fs {
                    let (_, bytes, assign, off) = wf.remove(i);
                    due.push((bytes, assign, off));
                } else {
                    i += 1;
                }
            }
        }
        due
    }

    /// Schedule one inertial delayed sub-offset driver transaction (`rec.f <= v after T`).
    /// Independent of the whole-signal `schedule_waveform` clk fast path.
    pub fn schedule_sub_waveform(
        &mut self,
        sig: SigId,
        driver: u32,
        off: u32,
        at: u64,
        bytes: SmallBytes,
        assign: u32,
    ) {
        let len = bytes.len() as u32;
        if at <= self.now_fs {
            self.cancel_overlapping_sub_waveforms(sig, driver, off, len);
            self.push_delta_at_drv(
                sig,
                off as usize,
                bytes,
                false,
                assign,
                crate::provenance::WriteKind::Normal,
                driver,
            );
            return;
        }
        let wf = self.get_or_insert_sub_waveform_mut(sig, driver);
        wf.retain(|(t, b, _, o)| *t < at || !Self::ranges_overlap(*o, b.len() as u32, off, len));
        wf.push((at, bytes, assign, off));
        self.schedule_event(at, EventKind::WaveformTick { sig, driver });
    }

    /// Update a driver's projected output waveform per IEEE 1076-2008 §10.5.2.2
    /// (supporting `inertial`, `reject R inertial`, `transport`, and multi-element waveforms).
    pub fn schedule_waveform(
        &mut self,
        sig: SigId,
        driver: u32,
        elems: &[(u64, SmallBytes, u32)],
        reject_limit_fs: Option<u64>,
        is_transport: bool,
    ) {
        if elems.is_empty() {
            return;
        }
        let now = self.now_fs;
        let first_t = elems[0].0;
        let first_bytes = &elems[0].1;

        // Zero-alloc steady-state fast path for single-element future delay (e.g. `clk <= not clk after 5 ns`)
        if elems.len() == 1 && first_t > now {
            let wf = self.get_or_insert_waveform_mut(sig, driver);
            if wf.is_empty() {
                wf.push((first_t, elems[0].1.clone(), elems[0].2));
                self.schedule_event(first_t, EventKind::WaveformTick { sig, driver });
                return;
            }
        }

        let wf = self.get_or_insert_waveform_mut(sig, driver);

        // Step 1 (all delay modes): delete existing transactions at or after `first_t`.
        wf.retain(|(t, _, _)| *t < first_t);

        // Step 2 (inertial only): reject pulses shorter than the rejection limit `r`.
        if !is_transport && !wf.is_empty() {
            let r = reject_limit_fs.unwrap_or_else(|| first_t.saturating_sub(now));
            let cutoff = first_t.saturating_sub(r);
            let mut keep = vec![true; wf.len()];
            let mut matching_run = true;
            for i in (0..wf.len()).rev() {
                if wf[i].0 < cutoff {
                    break;
                }
                if matching_run && wf[i].1 == *first_bytes {
                    keep[i] = true;
                } else {
                    matching_run = false;
                    keep[i] = false;
                }
            }
            let mut idx = 0;
            wf.retain(|_| {
                let k = keep[idx];
                idx += 1;
                k
            });
        }

        // Step 3: apply any immediate (`t <= now`) element as a delta update and enqueue future ones.
        let mut imm: Vec<(SmallBytes, u32)> = Vec::new();
        let mut new_times: Vec<u64> = Vec::new();
        for (t, bytes, assign) in elems {
            if *t <= now {
                imm.push((bytes.clone(), *assign));
            } else {
                wf.push((*t, bytes.clone(), *assign));
                new_times.push(*t);
            }
        }
        for (bytes, assign) in imm {
            self.push_delta_drv(
                sig,
                bytes,
                false,
                assign,
                crate::provenance::WriteKind::Normal,
                driver,
            );
        }
        for t in new_times {
            self.schedule_event(t, EventKind::WaveformTick { sig, driver });
        }
    }

    /// Access handles reachable from process locals, call frames, shared vars,
    /// package constants, VM extension slots, and protected-object fields.
    pub fn collect_access_roots(&self) -> Vec<u32> {
        let mut roots = Vec::new();
        let mut push = |v: &SimVal| v.for_each_access_id(&mut |id| roots.push(id));
        for pr in &self.procs {
            for v in pr.locals.values() {
                push(v);
            }
            for fr in &pr.stack {
                if let ExecFrame::ProcCall {
                    saved_locals,
                    nested_shadow,
                    ..
                } = fr
                {
                    for v in saved_locals.values() {
                        push(v);
                    }
                    if let Some(sh) = nested_shadow {
                        for (_, prev) in sh {
                            if let Some(v) = prev {
                                push(v);
                            }
                        }
                    }
                }
            }
        }
        for v in self.arch_shared_vars.values() {
            push(v);
        }
        for v in self.pkg_const_cache.values() {
            push(v);
        }
        for v in &self.vm_ext {
            push(v);
        }
        for obj in self.protected.objs.iter().flatten() {
            for v in obj.fields.values() {
                push(v);
            }
        }
        roots
    }

    /// Mark-and-sweep unreachable access cells. `extra` is additional roots
    /// (e.g. the current EvalCtx locals map, which is borrowed during `new`).
    pub fn gc_access_heap(&mut self, extra: &[u32]) -> usize {
        let mut roots = self.collect_access_roots();
        roots.extend_from_slice(extra);
        self.heap.gc(roots)
    }
}

/// Record maximal contiguous byte runs that differ between `old` and `new` at `off`.
#[cold]
#[inline(never)]
fn record_active_slice_cold(out: &mut Vec<(SigId, u32, u32)>, sig: SigId, off: u32, len: u32) {
    if len == 0 {
        return;
    }
    out.push((sig, off, len));
}

fn implicit_ranges_overlap(aoff: u32, alen: u32, boff: u32, blen: u32) -> bool {
    if alen == 0 || blen == 0 {
        return true;
    }
    aoff < boff.saturating_add(blen) && boff < aoff.saturating_add(alen)
}

fn record_event_spans(
    out: &mut Vec<(SigId, u32, u32)>,
    sig: SigId,
    off: usize,
    old: &[u8],
    new: &[u8],
) {
    let n = old.len().min(new.len());
    let mut i = 0usize;
    while i < n {
        if old[i] == new[i] {
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        while i < n && old[i] != new[i] {
            i += 1;
        }
        out.push((sig, (off + start) as u32, (i - start) as u32));
    }
}

/// NVC wording for a length-check failure (`value length 8 does not match variable A length 4`).
/// `name` is upper-cased (NVC prints identifiers upper-case); `None` yields `target length`.
pub fn fmt_length_mismatch(kind: &str, name: Option<&str>, value_len: usize, target_len: usize) -> String {
    match name {
        Some(n) => format!(
            "value length {value_len} does not match {kind} {} length {target_len}",
            n.to_ascii_uppercase()
        ),
        None => format!("value length {value_len} does not match target length {target_len}"),
    }
}

/// Last component of a hierarchical signal path (`.bounds8.a` -> `a`, `.t.s.x` -> `x`).
pub fn path_leaf(path: &str) -> &str {
    path.rsplit('.').next().unwrap_or(path)
}

/// Default subprogram call depth limit for library hosts whose thread stack is unknown
/// (tests, embedders on a 2 MiB thread). A host that owns a large stack raises it with
/// `Simulator::set_max_call_depth` (the CLI uses 20000 on its 512 MiB thread: one VHDL call
/// level takes up to about 13 KiB of native stack in the interpreter, so about 2x margin).
/// The limit only guards runaway recursion; it is not a VHDL rule.
pub const DEFAULT_MAX_CALL_DEPTH: u16 = if cfg!(debug_assertions) { 32 } else { 64 };
/// Stack size of the CLI main thread. On 64-bit targets 512 MiB is only reserved address
/// space (Linux/macOS map thread stacks lazily; Rust std creates Windows threads with
/// STACK_SIZE_PARAM_IS_A_RESERVATION), so it costs no memory unless used. 32-bit targets keep
/// the previous 16 MiB. The CLI is not built for wasm (tools/wasm-smoke uses the library
/// only, which keeps DEFAULT_MAX_CALL_DEPTH).
pub const CLI_STACK_BYTES: usize = if cfg!(target_pointer_width = "64") { 512 << 20 } else { 16 << 20 };
/// Call depth the CLI allows on that thread: about 13 KiB of native stack per level in the
/// interpreter, so about 2x margin (20000 on 64-bit, 600 on 32-bit).
pub const CLI_MAX_CALL_DEPTH: u16 = if cfg!(target_pointer_width = "64") { 20000 } else { 600 };

thread_local! {
    static THREAD_MAX_CALL_DEPTH: std::cell::Cell<u16> = const { std::cell::Cell::new(DEFAULT_MAX_CALL_DEPTH) };
}

/// Set the call-depth guard for simulators created later on this thread. Per thread because
/// it must match this thread's stack size (other threads keep the default). `Simulator::new`
/// already runs processes to their first wait, so this must be set before construction.
pub fn set_thread_max_call_depth(depth: u16) {
    THREAD_MAX_CALL_DEPTH.with(|c| c.set(depth.max(1)));
}

fn thread_max_call_depth() -> u16 {
    THREAD_MAX_CALL_DEPTH.with(|c| c.get())
}

/// NVC image of a TIME value in femtoseconds: the largest unit that divides it exactly
/// (`-5 FS`, `0 HR`, `3 NS`, `9223372036854775807 FS`).
pub fn fmt_time_nvc(fs: i64) -> String {
    const UNITS: [(i64, &str); 8] = [
        (3_600_000_000_000_000_000, "HR"),
        (60_000_000_000_000_000, "MIN"),
        (1_000_000_000_000_000, "SEC"),
        (1_000_000_000_000, "MS"),
        (1_000_000_000, "US"),
        (1_000_000, "NS"),
        (1_000, "PS"),
        (1, "FS"),
    ];
    for (u, name) in UNITS {
        if fs % u == 0 {
            return format!("{} {name}", fs / u);
        }
    }
    format!("{fs} FS")
}

/// NVC wording: `value N outside of TYPE range L to R for variable NAME`.
pub fn fmt_range_violation(value: &str, ty: &str, lo: &str, hi: &str, kind: &str, name: &str) -> String {
    format!(
        "value {value} outside of {} range {lo} to {hi} for {kind} {}",
        ty.to_uppercase(),
        name.to_uppercase()
    )
}

/// C `%g`-like text for a real in NVC bound/value diagnostics (`10.00001`, `0`, `inf`,
/// `1.7976931348623157e+308`).
pub fn fmt_real_nvc(v: f64) -> String {
    if v.is_infinite() {
        return if v > 0.0 { "inf".into() } else { "-inf".into() };
    }
    if v.is_nan() {
        return "nan".into();
    }
    let a = v.abs();
    if a != 0.0 && !(1e-5..1e16).contains(&a) {
        let s = format!("{v:e}");
        if let Some((m, e)) = s.split_once('e') {
            let (sign, digits) = match e.strip_prefix('-') {
                Some(d) => ('-', d),
                None => ('+', e),
            };
            return format!("{m}e{sign}{digits:0>2}");
        }
        return s;
    }
    format!("{v}")
}

/// Declared scalar ranges of one interpreted subprogram call (`sub_depth` = owning depth).
/// `nested`: the subprogram is declared in a process, so names not found here fall back
/// to the process's ranges (own unranged names are recorded as unbounded to shadow them).
#[derive(Clone, Debug, Default)]
pub struct SubRangeFrame {
    pub depth: u32,
    pub nested: bool,
    pub ints: FastHashMap<Symbol, (i64, i64, Symbol)>,
    pub reals: FastHashMap<Symbol, (f64, f64, Symbol)>,
    /// Formal (and other parameter) array lengths inherited from the actual or declaration.
    pub vecs: FastHashMap<Symbol, usize>,
}

/// NVC process path: `.bounds38.p2` -> `Process :bounds38:p2`; unlabelled `p_N` -> `_p{N-1}`.
#[cold]
#[inline(never)]
pub fn nvc_process_label(proc_name: &str) -> String {
    let mut parts: Vec<String> = proc_name
        .split('.')
        .filter(|s| !s.is_empty())
        .map(|s| s.to_ascii_lowercase())
        .collect();
    if let Some(last) = parts.last_mut()
        && let Some(n) = last.strip_prefix("p_").and_then(|n| n.parse::<u32>().ok())
    {
        *last = format!("_p{}", n.saturating_sub(1));
    }
    format!("Process :{}", parts.join(":"))
}

/// NVC frame label of a subprogram: `Function NAME [T1, T2 return R]` / `Procedure NAME [T1]`,
/// with each parameter's type mark as written (one entry per declared name).
#[cold]
#[inline(never)]
pub fn subprogram_frame_label(
    interner: &forkline_base::SymbolInterner,
    name: Symbol,
    params: &[forkline_hir::InterfaceDecl],
    ret: Option<&[Symbol]>,
) -> String {
    let mark = |m: &[Symbol]| m.last().map(|s| interner.resolve(*s).to_ascii_uppercase()).unwrap_or_default();
    let mut tys: Vec<String> = Vec::new();
    for p in params {
        let t = mark(&p.subtype.type_mark);
        for _ in &p.names {
            tys.push(t.clone());
        }
    }
    let mut s = format!(
        "{} {} [{}",
        if ret.is_some() { "Function" } else { "Procedure" },
        interner.resolve(name).to_ascii_uppercase(),
        tys.join(", ")
    );
    if let Some(r) = ret {
        if !tys.is_empty() {
            s.push(' ');
        }
        s.push_str("return ");
        s.push_str(&mark(r));
    }
    s.push(']');
    s
}

/// `subprogram_frame_label` of a `Decl::Subprogram` (empty for any other declaration).
pub fn subprogram_decl_frame_label(design: &ElaboratedDesign, decl: &Decl) -> String {
    let interner = &design.interner;
    match decl {
        // An instance of a generic subprogram: NVC prints the instance name only.
        Decl::Subprogram { kind, name, span, .. } if design.subprog_inst_decls.contains(&(*name, *span)) => format!(
            "{} {}",
            if *kind == forkline_hir::SubprogKind::Function { "Function" } else { "Procedure" },
            interner.resolve(*name).to_ascii_uppercase()
        ),
        Decl::Subprogram { kind, name, params, ret, .. } => subprogram_frame_label(
            interner,
            *name,
            params,
            if *kind == forkline_hir::SubprogKind::Function { Some(ret.as_deref().unwrap_or(&[])) } else { None },
        ),
        _ => String::new(),
    }
}
