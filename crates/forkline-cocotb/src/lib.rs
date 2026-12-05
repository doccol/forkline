//! Native C-ABI VPI/GPI bridge (`forkline_vpi.dll` / `libforkline_vpi.so` / `libforkline_vpi.dylib`)
//! for driving Forkline from `cocotb` and Python without MinGW, VHPI, or OS-specific build hacks.
//!
//! Safety model:
//! - Every `vpiHandle` returned across FFI is a dense 1-based integer index cast to `*mut c_void`
//!   (never a raw Rust heap pointer!), validated on every entry point.
//! - All C strings returned by `vpi_get_str` are cached in an owned `CString` arena inside the
//!   runtime for the lifetime of the loaded design.
//! - Zero external crate dependencies (pure Rust `std::ffi`).

use std::collections::HashMap;
use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::path::{Path, PathBuf};
use std::ptr;
use std::sync::atomic::{AtomicU16, Ordering as AtomicOrdering};
use std::sync::{Arc, Mutex, OnceLock};

use forkline_base::{Json, SourceDb};
use forkline_elab::{ElabOptions, ElaboratedDesign, InstId, SignalInfo, SigId, ValueLayout, elaborate};
use forkline_hir::{Dir, PortMode};
use forkline_sema::{ConstVal, SemaWorkspace};
use forkline_sim::bytecode::CompiledProgram;
use forkline_sim::coverage::{CoveragePlan, coverage_to_json};
use forkline_sim::value::{
    Logic9, decode_signal_with_interner, encode_signal_with_interner,
};
use forkline_sim::{SimPlan, SimState, SimVal, Simulator};

// =============================================================================
// IEEE 1364 / cocotb VPI Constants & C-ABI Structs
// =============================================================================

pub type VpiHandle = *mut c_void;

// Object types
pub const VPI_MODULE: c_int = 32;
pub const VPI_NET: c_int = 36;
pub const VPI_PARAMETER: c_int = 41;
pub const VPI_PORT: c_int = 44;
pub const VPI_REG: c_int = 48;
pub const VPI_INTERNAL_SCOPE: c_int = 92;

// Properties
pub const VPI_TYPE: c_int = 1;
pub const VPI_NAME: c_int = 2;
pub const VPI_FULL_NAME: c_int = 3;
pub const VPI_SIZE: c_int = 4;
pub const VPI_DEF_NAME: c_int = 9;
pub const VPI_TIME_PRECISION: c_int = 12;
pub const VPI_VECTOR: c_int = 18;
pub const VPI_DIRECTION: c_int = 20;
pub const VPI_SIGNED: c_int = 65;
pub const VPI_TIME_UNIT: c_int = 11;
pub const VPI_LEFT_RANGE: c_int = 79;
pub const VPI_RIGHT_RANGE: c_int = 83;

// Port directions
pub const VPI_INPUT: c_int = 1;
pub const VPI_OUTPUT: c_int = 2;
pub const VPI_INOUT: c_int = 3;

// Time types
pub const VPI_SIM_TIME: c_int = 2;
pub const VPI_SCALED_REAL_TIME: c_int = 1;

// Value formats
pub const VPI_BIN_STR_VAL: c_int = 1;
pub const VPI_OCT_STR_VAL: c_int = 2;
pub const VPI_DEC_STR_VAL: c_int = 3;
pub const VPI_HEX_STR_VAL: c_int = 4;
pub const VPI_INT_VAL: c_int = 6;
pub const VPI_REAL_VAL: c_int = 7;
pub const VPI_STRING_VAL: c_int = 8;
pub const VPI_VECTOR_VAL: c_int = 9;

// Put-value flags
pub const VPI_NO_DELAY: c_int = 1;
pub const VPI_INERTIAL_DELAY: c_int = 2;
pub const VPI_FORCE_FLAG: c_int = 5;
pub const VPI_RELEASE_FLAG: c_int = 6;

// Callback reasons
pub const CB_VALUE_CHANGE: c_int = 1;
pub const CB_READ_WRITE_SYNCH: c_int = 6;
pub const CB_READ_ONLY_SYNCH: c_int = 7;
pub const CB_NEXT_SIM_TIME: c_int = 8;
pub const CB_AFTER_DELAY: c_int = 9;
pub const CB_END_OF_SIMULATION: c_int = 12;
pub const CB_START_OF_SIMULATION: c_int = 11;

// Control ops
pub const VPI_STOP: c_int = 66;
pub const VPI_FINISH: c_int = 67;

#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct SVpiTime {
    pub type_: c_int,
    pub high: u32,
    pub low: u32,
    pub real: f64,
}

#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct SVpiVecval {
    pub aval: u32,
    pub bval: u32,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub union VpiValueUnion {
    pub str_val: *mut c_char,
    pub scalar: c_int,
    pub integer: c_int,
    pub real: f64,
    pub time: *mut SVpiTime,
    pub vector: *mut SVpiVecval,
    pub misc: *mut c_char,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct SVpiValue {
    pub format: c_int,
    pub value: VpiValueUnion,
}

pub type VpiCbFn = extern "C" fn(*mut SCbData) -> c_int;

#[repr(C)]
#[derive(Copy, Clone)]
pub struct SCbData {
    pub reason: c_int,
    pub cb_rtn: Option<VpiCbFn>,
    pub obj: VpiHandle,
    pub time: *mut SVpiTime,
    pub value: *mut SVpiValue,
    pub index: c_int,
    pub user_data: *mut c_char,
}

#[repr(C)]
pub struct SVpiVlogInfo {
    pub argc: c_int,
    pub argv: *mut *mut c_char,
    pub product: *mut c_char,
    pub version: *mut c_char,
}

#[repr(C)]
pub struct SVpiErrorInfo {
    pub state: c_int,
    pub level: c_int,
    pub message: *mut c_char,
    pub product: *mut c_char,
    pub code: *mut c_char,
    pub file: *mut c_char,
    pub line: c_int,
}

// Signal kind codes returned by `forkline_vpi_sig_kind`
pub const FL_KIND_UNKNOWN: c_int = 0;
pub const FL_KIND_LOGIC: c_int = 1;
pub const FL_KIND_LOGIC_ARRAY: c_int = 2;
pub const FL_KIND_INTEGER: c_int = 3;
pub const FL_KIND_REAL: c_int = 4;
pub const FL_KIND_ENUM: c_int = 5;
pub const FL_KIND_RECORD: c_int = 6;
pub const FL_KIND_ARRAY: c_int = 7;

// =============================================================================
// Safe Handle Registry & Live Runtime
// =============================================================================

#[derive(Clone, Debug)]
enum HandleObj {
    Module(InstId),
    Signal(SigId),
    Iterator { items: Vec<usize>, cursor: usize },
    Callback(u32),
}

#[derive(Clone)]
struct RegisteredCb {
    id: u32,
    reason: c_int,
    cb_rtn: VpiCbFn,
    sig: Option<SigId>,
    obj: usize,
    wake_fs: Option<u64>,
    user_data: *mut c_char,
    active: bool,
}

unsafe impl Send for RegisteredCb {}

/// Heap-allocated NUL-terminated C string owned via a raw pointer so moving the wrapper
/// inside `HashMap`/`Vec` containers or across `Mutex` locks never invalidates previously
/// handed-out C pointers under Stacked Borrows.
struct RawCString(*mut c_char);

unsafe impl Send for RawCString {}

impl RawCString {
    fn new(s: &str) -> Self {
        let clean = s.replace('\0', "");
        let cs = CString::new(clean).unwrap_or_else(|_| CString::new("").unwrap());
        Self(cs.into_raw())
    }

    #[inline]
    fn as_ptr(&self) -> *const c_char {
        self.0 as *const c_char
    }

    #[inline]
    fn as_mut_ptr(&self) -> *mut c_char {
        self.0
    }
}

impl Drop for RawCString {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe {
                drop(CString::from_raw(self.0));
            }
        }
    }
}

/// Heap-allocated `SVpiVecval` slice owned via a raw pointer so `Vec` ring mutations never
/// retag or invalidate previously returned `vpi_get_value(VPI_VECTOR_VAL)` pointers.
struct RawVecvalSlice(*mut [SVpiVecval]);

unsafe impl Send for RawVecvalSlice {}

impl RawVecvalSlice {
    fn from_vec(v: Vec<SVpiVecval>) -> Self {
        Self(Box::into_raw(v.into_boxed_slice()))
    }

    #[inline]
    fn as_mut_ptr(&self) -> *mut SVpiVecval {
        self.0 as *mut SVpiVecval
    }
}

impl Drop for RawVecvalSlice {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe {
                drop(Box::from_raw(self.0));
            }
        }
    }
}

#[inline]
fn id_to_handle(id: usize) -> VpiHandle {
    ptr::without_provenance_mut(id)
}

#[inline]
fn handle_to_id(h: VpiHandle) -> usize {
    h.addr()
}

/// Monotonic reload generation counter so handles issued before a `forkline_vpi_load_opts`
/// reload never alias handles in a newly loaded design.
static RELOAD_COUNTER: AtomicU16 = AtomicU16::new(1);

fn next_reload_gen() -> u16 {
    loop {
        let raw = RELOAD_COUNTER.fetch_add(1, AtomicOrdering::Relaxed);
        #[cfg(target_pointer_width = "64")]
        let cur = raw;
        #[cfg(not(target_pointer_width = "64"))]
        let cur = raw & 0x3F;
        if cur != 0 {
            return cur;
        }
    }
}

#[derive(Clone, Debug)]
struct HandleSlot {
    generation: u16,
    obj: Option<HandleObj>,
}

#[cfg(target_pointer_width = "64")]
#[inline]
fn encode_handle_id(reload_gen: u16, slot_gen: u16, idx_zero_based: usize) -> usize {
    ((reload_gen as usize) << 48)
        | ((slot_gen as usize) << 32)
        | ((idx_zero_based + 1) & 0xFFFF_FFFF)
}

#[cfg(target_pointer_width = "64")]
#[inline]
fn decode_handle_id(raw: usize) -> Option<(u16, u16, usize)> {
    let id1 = raw & 0xFFFF_FFFF;
    if id1 == 0 {
        return None;
    }
    let slot_gen = ((raw >> 32) & 0xFFFF) as u16;
    let reload_gen = ((raw >> 48) & 0xFFFF) as u16;
    if reload_gen == 0 || slot_gen == 0 {
        return None;
    }
    Some((reload_gen, slot_gen, id1 - 1))
}

#[cfg(not(target_pointer_width = "64"))]
#[inline]
fn encode_handle_id(reload_gen: u16, slot_gen: u16, idx_zero_based: usize) -> usize {
    let r = ((reload_gen as usize) & 0x3F).max(1);
    let s = ((slot_gen as usize) & 0x3F).max(1);
    (r << 26) | (s << 20) | ((idx_zero_based + 1) & 0xF_FFFF)
}

#[cfg(not(target_pointer_width = "64"))]
#[inline]
fn decode_handle_id(raw: usize) -> Option<(u16, u16, usize)> {
    let id1 = raw & 0xF_FFFF;
    if id1 == 0 {
        return None;
    }
    let slot_gen = ((raw >> 20) & 0x3F) as u16;
    let reload_gen = ((raw >> 26) & 0x3F) as u16;
    if reload_gen == 0 || slot_gen == 0 {
        return None;
    }
    Some((reload_gen, slot_gen, id1 - 1))
}

/// Fixed ring capacity for ephemeral `vpi_get_value` string / vector buffers.
/// Keeps the 64 most recent returned C pointers valid simultaneously while guaranteeing
/// strictly O(1) bounded memory across arbitrarily long simulations.
const VALUE_RING_CAP: usize = 64;

/// Fixed ring capacity for `LAST_ERROR` messages so returned C error string pointers
/// remain valid across `clear_last_error()` and up to 15 subsequent error overwrites.
const ERROR_RING_CAP: usize = 16;

struct VpiRuntime {
    db: SourceDb,
    design: Box<ElaboratedDesign>,
    plan: Arc<SimPlan>,
    cov_plan: Option<Arc<CoveragePlan>>,
    cov_bc: Option<Arc<CompiledProgram>>,
    quiet: bool,
    state: SimState,
    initial_state: SimState,
    snapshots: HashMap<String, SimState>,
    reload_gen: u16,
    handles: Vec<HandleSlot>,
    free_slots: Vec<usize>,
    inst_handles: HashMap<InstId, usize>,
    sig_handles: HashMap<SigId, usize>,
    callbacks: Vec<RegisteredCb>,
    in_flight_cbs: std::collections::HashSet<u32>,
    next_cb_id: u32,
    started: bool,
    /// Deduplicated static C strings returned by `vpi_get_str` (stable for lifetime of design).
    static_str_intern: HashMap<String, RawCString>,
    /// Bounded ring of ephemeral value C strings returned by `vpi_get_value` / JSON helpers.
    val_str_ring: Vec<RawCString>,
    val_str_cursor: usize,
    /// Bounded ring of ephemeral vector buffers returned by `vpi_get_value(VPI_VECTOR_VAL)`.
    val_vec_ring: Vec<RawVecvalSlice>,
    val_vec_cursor: usize,
    product_cstr: RawCString,
    version_cstr: RawCString,
}

unsafe impl Send for VpiRuntime {}

impl VpiRuntime {
    fn new(db: SourceDb, design: ElaboratedDesign, enable_cov: bool) -> Self {
        let design = Box::new(design);
        let plan = SimPlan::build(&design);
        let mut sim = Simulator::with_plan(&design, Arc::clone(&plan));
        sim.set_quiet(true);
        let (cov_plan, cov_bc) = if enable_cov {
            let cp = sim.enable_coverage(Some(&db));
            let cbc = sim.coverage_bytecode().cloned();
            (Some(cp), cbc)
        } else {
            (None, None)
        };
        let state = sim.snapshot();
        let initial_state = state.clone();
        Self {
            db,
            design,
            plan,
            cov_plan,
            cov_bc,
            quiet: true,
            state,
            initial_state,
            snapshots: HashMap::new(),
            reload_gen: next_reload_gen(),
            handles: Vec::new(),
            free_slots: Vec::new(),
            inst_handles: HashMap::new(),
            sig_handles: HashMap::new(),
            callbacks: Vec::new(),
            in_flight_cbs: std::collections::HashSet::new(),
            next_cb_id: 1,
            started: false,
            static_str_intern: HashMap::new(),
            val_str_ring: Vec::with_capacity(VALUE_RING_CAP),
            val_str_cursor: 0,
            val_vec_ring: Vec::with_capacity(VALUE_RING_CAP),
            val_vec_cursor: 0,
            product_cstr: RawCString::new("Forkline"),
            version_cstr: RawCString::new(env!("CARGO_PKG_VERSION")),
        }
    }

    fn alloc_handle(&mut self, obj: HandleObj) -> VpiHandle {
        if let Some(idx) = self.free_slots.pop() {
            let slot = &mut self.handles[idx];
            slot.obj = Some(obj);
            let raw = encode_handle_id(self.reload_gen, slot.generation, idx);
            return id_to_handle(raw);
        }
        let idx = self.handles.len();
        self.handles.push(HandleSlot {
            generation: 1,
            obj: Some(obj),
        });
        id_to_handle(encode_handle_id(self.reload_gen, 1, idx))
    }

    fn release_handle(&mut self, h: VpiHandle) -> bool {
        let Some((rgen, sgen, idx)) = decode_handle_id(handle_to_id(h)) else {
            return false;
        };
        if rgen != self.reload_gen {
            return false;
        }
        let Some(slot) = self.handles.get_mut(idx) else {
            return false;
        };
        if slot.generation != sgen {
            return false;
        }
        match slot.obj {
            Some(HandleObj::Iterator { .. } | HandleObj::Callback(_)) => {
                slot.obj = None;
                let mut next_gen = slot.generation.wrapping_add(1);
                if next_gen == 0 {
                    next_gen = 1;
                }
                #[cfg(not(target_pointer_width = "64"))]
                {
                    next_gen &= 0x3F;
                    if next_gen == 0 {
                        next_gen = 1;
                    }
                }
                slot.generation = next_gen;
                self.free_slots.push(idx);
                true
            }
            Some(HandleObj::Module(_) | HandleObj::Signal(_)) => true,
            None => false,
        }
    }

    fn handle_for_inst(&mut self, inst: InstId) -> VpiHandle {
        if let Some(&id) = self.inst_handles.get(&inst) {
            return id_to_handle(id);
        }
        let h = self.alloc_handle(HandleObj::Module(inst));
        self.inst_handles.insert(inst, handle_to_id(h));
        h
    }

    fn handle_for_sig(&mut self, sig: SigId) -> VpiHandle {
        if let Some(&id) = self.sig_handles.get(&sig) {
            return id_to_handle(id);
        }
        let h = self.alloc_handle(HandleObj::Signal(sig));
        self.sig_handles.insert(sig, handle_to_id(h));
        h
    }

    fn get_handle(&self, h: VpiHandle) -> Option<&HandleObj> {
        let (rgen, sgen, idx) = decode_handle_id(handle_to_id(h))?;
        if rgen != self.reload_gen {
            return None;
        }
        let slot = self.handles.get(idx)?;
        if slot.generation != sgen {
            return None;
        }
        slot.obj.as_ref()
    }

    fn get_handle_mut(&mut self, h: VpiHandle) -> Option<&mut HandleObj> {
        let (rgen, sgen, idx) = decode_handle_id(handle_to_id(h))?;
        if rgen != self.reload_gen {
            return None;
        }
        let slot = self.handles.get_mut(idx)?;
        if slot.generation != sgen {
            return None;
        }
        slot.obj.as_mut()
    }

    fn intern_static_cstr(&mut self, s: &str) -> *const c_char {
        if let Some(existing) = self.static_str_intern.get(s) {
            return existing.as_ptr();
        }
        let raw = RawCString::new(s);
        let ptr = raw.as_ptr();
        self.static_str_intern.insert(s.to_owned(), raw);
        ptr
    }

    fn store_value_cstr(&mut self, s: &str) -> *const c_char {
        let raw = RawCString::new(s);
        let ptr = raw.as_ptr();
        if self.val_str_ring.len() < VALUE_RING_CAP {
            self.val_str_ring.push(raw);
        } else {
            self.val_str_ring[self.val_str_cursor] = raw;
            self.val_str_cursor = (self.val_str_cursor + 1) % VALUE_RING_CAP;
        }
        ptr
    }

    fn store_value_vec(&mut self, words: Vec<SVpiVecval>) -> *mut SVpiVecval {
        let raw = RawVecvalSlice::from_vec(words);
        let ptr = raw.as_mut_ptr();
        if self.val_vec_ring.len() < VALUE_RING_CAP {
            self.val_vec_ring.push(raw);
        } else {
            let slot = self.val_vec_cursor;
            self.val_vec_cursor = (self.val_vec_cursor + 1) % VALUE_RING_CAP;
            self.val_vec_ring[slot] = raw;
        }
        ptr
    }

    fn with_sim<R>(&mut self, f: impl FnOnce(&mut Simulator<'_>) -> R) -> R {
        let state = std::mem::replace(&mut self.state, self.initial_state.clone());
        let mut sim = Simulator::from_snapshot_with_plan(&self.design, Arc::clone(&self.plan), state);
        if let (Some(cp), Some(cbc)) = (&self.cov_plan, &self.cov_bc) {
            sim.attach_precompiled_coverage(Arc::clone(cp), Arc::clone(cbc));
        }
        sim.set_quiet(self.quiet);
        let res = f(&mut sim);
        self.state = sim.snapshot();
        res
    }

    fn take_ready_callbacks(&mut self, reason: c_int, now_fs: u64, changed: &[SigId]) -> Vec<RegisteredCb> {
        let mut out = Vec::new();
        for cb in &mut self.callbacks {
            if !cb.active || cb.reason != reason {
                continue;
            }
            let fire = match reason {
                CB_START_OF_SIMULATION | CB_END_OF_SIMULATION | CB_READ_WRITE_SYNCH
                | CB_READ_ONLY_SYNCH | CB_NEXT_SIM_TIME => {
                    cb.active = false;
                    true
                }
                CB_AFTER_DELAY => {
                    if cb.wake_fs.is_some_and(|w| now_fs >= w) {
                        cb.active = false;
                        true
                    } else {
                        false
                    }
                }
                CB_VALUE_CHANGE => cb.sig.is_some_and(|s| changed.contains(&s)),
                _ => false,
            };
            if fire {
                self.in_flight_cbs.insert(cb.id);
                out.push(cb.clone());
            }
        }
        self.callbacks.retain(|cb| cb.active);
        out
    }

    fn next_cb_wake_fs(&self) -> Option<u64> {
        self.callbacks
            .iter()
            .filter(|cb| cb.active && cb.reason == CB_AFTER_DELAY)
            .filter_map(|cb| cb.wake_fs)
            .min()
    }
}

static RUNTIME: OnceLock<Mutex<Option<VpiRuntime>>> = OnceLock::new();

fn runtime_mutex() -> &'static Mutex<Option<VpiRuntime>> {
    RUNTIME.get_or_init(|| Mutex::new(None))
}

/// Poison-tolerant mutex lock helper so an FFI entrypoint never panics on a poisoned lock.
fn lock_rt() -> std::sync::MutexGuard<'static, Option<VpiRuntime>> {
    runtime_mutex()
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Catch any Rust panic before it can unwind across an `extern "C"` FFI boundary.
#[inline]
fn ffi_guard<T>(fallback: T, f: impl FnOnce() -> T) -> T {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_or(fallback)
}

fn invoke_callbacks(cbs: Vec<RegisteredCb>, now_fs: u64) {
    for cb in cbs {
        let still_pending = {
            let mut guard = lock_rt();
            if let Some(rt) = guard.as_mut() {
                let in_flight = rt.in_flight_cbs.remove(&cb.id);
                if cb.reason == CB_VALUE_CHANGE {
                    in_flight && rt.callbacks.iter().any(|c| c.id == cb.id && c.active)
                } else {
                    in_flight
                }
            } else {
                false
            }
        };
        if !still_pending {
            continue;
        }
        let mut t = SVpiTime {
            type_: VPI_SIM_TIME,
            high: (now_fs >> 32) as u32,
            low: (now_fs & 0xFFFF_FFFF) as u32,
            real: now_fs as f64,
        };
        let mut data = SCbData {
            reason: cb.reason,
            cb_rtn: Some(cb.cb_rtn),
            obj: id_to_handle(cb.obj),
            time: &mut t,
            value: ptr::null_mut(),
            index: 0,
            user_data: cb.user_data,
        };
        (cb.cb_rtn)(&mut data);
    }
}

struct ErrorRing {
    slots: Vec<RawCString>,
    cursor: usize,
    latest_ptr: *mut c_char,
    has_active_error: bool,
}

unsafe impl Send for ErrorRing {}

impl ErrorRing {
    fn new() -> Self {
        Self {
            slots: Vec::with_capacity(ERROR_RING_CAP),
            cursor: 0,
            latest_ptr: ptr::null_mut(),
            has_active_error: false,
        }
    }

    fn record(&mut self, msg: &str) {
        let raw = RawCString::new(msg);
        let ptr = raw.as_mut_ptr();
        if self.slots.len() < ERROR_RING_CAP {
            self.slots.push(raw);
        } else {
            let idx = self.cursor;
            self.cursor = (self.cursor + 1) % ERROR_RING_CAP;
            self.slots[idx] = raw;
        }
        self.latest_ptr = ptr;
        self.has_active_error = true;
    }

    fn clear(&mut self) {
        // Clear active flag without freeing any ring slot so previously returned error
        // string pointers stay valid until 16 subsequent errors overwrite the ring.
        self.has_active_error = false;
        self.latest_ptr = ptr::null_mut();
    }
}

static LAST_ERROR: OnceLock<Mutex<ErrorRing>> = OnceLock::new();

fn last_error_mutex() -> &'static Mutex<ErrorRing> {
    LAST_ERROR.get_or_init(|| Mutex::new(ErrorRing::new()))
}

fn set_last_error(msg: impl AsRef<str>) {
    let mut g = last_error_mutex()
        .lock()
        .unwrap_or_else(|p| p.into_inner());
    g.record(msg.as_ref());
}

fn clear_last_error() {
    let mut g = last_error_mutex()
        .lock()
        .unwrap_or_else(|p| p.into_inner());
    g.clear();
}

#[inline]
fn is_logic_layout(layout: &ValueLayout) -> bool {
    matches!(layout, ValueLayout::Logic9)
        || matches!(layout, ValueLayout::Array { elem, .. } if matches!(elem.as_ref(), ValueLayout::Logic9))
}

/// Format an arbitrary-width 9-state bit string into uppercase hex (`group = 4`) or octal
/// (`group = 3`), preserving `'X'` / `'Z'` metavalues without 64-bit integer truncation.
fn format_bits_radix(bits: &str, group: usize) -> String {
    if bits.is_empty() {
        return "0".to_owned();
    }
    let bytes = bits.as_bytes();
    let n = bytes.len();
    let first_len = if n.is_multiple_of(group) { group } else { n % group };
    let n_digits = n.div_ceil(group);
    let mut out = String::with_capacity(n_digits);

    let mut pos = 0usize;
    while pos < n {
        let chunk_len = if pos == 0 { first_len } else { group };
        let chunk = &bytes[pos..pos + chunk_len];
        pos += chunk_len;

        let mut all_z = true;
        let mut has_meta = false;
        let mut val: u8 = 0;
        for &raw_b in chunk {
            let b = raw_b.to_ascii_uppercase();
            match b {
                b'0' | b'L' => {
                    all_z = false;
                    val <<= 1;
                }
                b'1' | b'H' => {
                    all_z = false;
                    val = (val << 1) | 1;
                }
                b'Z' => {}
                _ => {
                    all_z = false;
                    has_meta = true;
                }
            }
        }
        // Mixed Z and 0/1 inside one nibble/triad cannot be represented as a pure Z digit
        let any_z = chunk.iter().any(|b| b.eq_ignore_ascii_case(&b'Z'));
        let ch = if all_z {
            'Z'
        } else if has_meta || any_z {
            'X'
        } else if val < 10 {
            (b'0' + val) as char
        } else {
            (b'A' + (val - 10)) as char
        };
        out.push(ch);
    }
    out
}

/// Parse an arbitrary-width hex (`group = 4`) or octal (`group = 3`) string into a `SimVal`
/// without 64-bit truncation, supporting metavalue digits (`X`, `Z`, `U`, `W`, `-`).
fn parse_radix_sim_val(raw: &str, group: usize, info: &SignalInfo) -> Option<SimVal> {
    let trimmed = raw.trim();
    let body = if group == 4 {
        trimmed
            .strip_prefix("0x")
            .or_else(|| trimmed.strip_prefix("0X"))
            .unwrap_or(trimmed)
    } else {
        trimmed
            .strip_prefix("0o")
            .or_else(|| trimmed.strip_prefix("0O"))
            .unwrap_or(trimmed)
    };
    let clean: String = body.chars().filter(|&c| c != '_').collect();
    if clean.is_empty() {
        return None;
    }

    if !is_logic_layout(&info.layout) {
        let radix = if group == 4 { 16 } else { 8 };
        let n = i128::from_str_radix(&clean, radix).ok()?;
        return Some(SimVal::Int(n as i64));
    }

    let target_width = info.width.unwrap_or(1).max(1);
    let mut expanded = String::with_capacity(clean.len() * group);
    let mut pad_char = '0';
    for (idx, ch) in clean.chars().enumerate() {
        let up = ch.to_ascii_uppercase();
        match up {
            'X' | 'Z' | 'U' | 'W' | '-' => {
                if idx == 0 {
                    pad_char = up;
                }
                for _ in 0..group {
                    expanded.push(up);
                }
            }
            _ => {
                let d = ch.to_digit(if group == 4 { 16 } else { 8 })?;
                for shift in (0..group).rev() {
                    expanded.push(if ((d >> shift) & 1) != 0 { '1' } else { '0' });
                }
            }
        }
    }

    let final_bits = if expanded.len() > target_width {
        expanded[expanded.len() - target_width..].to_owned()
    } else if expanded.len() < target_width {
        let mut s = String::with_capacity(target_width);
        for _ in 0..(target_width - expanded.len()) {
            s.push(pad_char);
        }
        s.push_str(&expanded);
        s
    } else {
        expanded
    };

    if matches!(info.layout, ValueLayout::Logic9) {
        let l = final_bits
            .chars()
            .next()
            .and_then(Logic9::from_char)
            .unwrap_or(Logic9::X);
        Some(SimVal::Logic(l))
    } else {
        Some(SimVal::from_bin_str(&final_bits, info.is_signed).unwrap_or(SimVal::Str(final_bits)))
    }
}

fn collect_vhdl_paths(root: &Path, out: &mut Vec<PathBuf>) {
    if root.is_file() {
        out.push(root.to_path_buf());
        return;
    }
    let Ok(rd) = std::fs::read_dir(root) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_vhdl_paths(&p, out);
        } else if let Some(ext) = p.extension().and_then(|e| e.to_str()) {
            let low = ext.to_ascii_lowercase();
            if low == "vhd" || low == "vhdl" {
                out.push(p);
            }
        }
    }
}

fn parse_generic_val(raw: &str) -> ConstVal {
    let s = raw.trim();
    if s.eq_ignore_ascii_case("true") {
        return ConstVal::Bool(true);
    }
    if s.eq_ignore_ascii_case("false") {
        return ConstVal::Bool(false);
    }
    if let Ok(n) = s.parse::<i64>() {
        return ConstVal::Int(n);
    }
    if let Ok(f) = s.parse::<f64>() {
        return ConstVal::Real(f);
    }
    ConstVal::Str(s.trim_matches('"').to_owned())
}

// =============================================================================
// Forkline Extended Control C-ABI (Load, Step, CoW Snapshots, Custom TB SDK)
// =============================================================================

/// Return the active error message recorded by the most recent `forkline_vpi_*` call,
/// or `NULL` when no error is active.
///
/// Returned non-null pointers remain valid across `clear_last_error()` and until 16
/// subsequent errors overwrite the error ring buffer.
#[unsafe(no_mangle)]
pub extern "C" fn forkline_vpi_last_error() -> *const c_char {
    ffi_guard(ptr::null(), || {
        let g = last_error_mutex()
            .lock()
            .unwrap_or_else(|p| p.into_inner());
        if g.has_active_error {
            g.latest_ptr as *const c_char
        } else {
            ptr::null()
        }
    })
}

/// Compile, elaborate, and load a VHDL design into the VPI runtime with full options:
/// - `files_csv`: semicolon- or comma-separated files, directories, or `lib=path` entries.
/// - `generics_csv`: optional comma/semicolon-separated `NAME=VAL` top-level generic overrides.
/// - `enable_cov`: non-zero to attach live statement/branch/FSM/toggle coverage.
///
/// Returns `0` on success, negative on error (details via `forkline_vpi_last_error`).
///
/// # Safety
/// If non-null, `top`, `files_csv`, and `generics_csv` must point to valid NUL-terminated C strings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_load_opts(
    top: *const c_char,
    files_csv: *const c_char,
    generics_csv: *const c_char,
    enable_cov: c_int,
) -> c_int {
    ffi_guard(-1, || {
        clear_last_error();
        if top.is_null() || files_csv.is_null() {
            set_last_error("top or files_csv pointer is null");
            return -1;
        }
        let Ok(top_str) = (unsafe { CStr::from_ptr(top) }).to_str() else {
            set_last_error("top name is not valid UTF-8");
            return -1;
        };
        let Ok(files_str) = (unsafe { CStr::from_ptr(files_csv) }).to_str() else {
            set_last_error("files_csv is not valid UTF-8");
            return -1;
        };

        let mut lib_entries: Vec<(String, PathBuf)> = Vec::new();
        for tok in files_str.split([';', ',']).map(str::trim).filter(|s| !s.is_empty()) {
            // Distinguish `lib=path` from Windows drive paths (`C:\...`, which have `:` not `=`)
            let (lib, raw_path) = if let Some((l, p)) = tok.split_once('=') {
                if !l.trim().is_empty() && !l.contains(['/', '\\']) {
                    (l.trim().to_ascii_lowercase(), p.trim())
                } else {
                    ("work".to_owned(), tok)
                }
            } else {
                ("work".to_owned(), tok)
            };
            let mut expanded = Vec::new();
            collect_vhdl_paths(Path::new(raw_path), &mut expanded);
            if expanded.is_empty() {
                set_last_error(format!("no VHDL files found at `{raw_path}`"));
                return -2;
            }
            for p in expanded {
                lib_entries.push((lib.clone(), p));
            }
        }
        if lib_entries.is_empty() {
            set_last_error("no input VHDL files provided");
            return -1;
        }

        let mut opts = ElabOptions::new();
        if !generics_csv.is_null()
            && let Ok(gstr) = (unsafe { CStr::from_ptr(generics_csv) }).to_str()
        {
            for tok in gstr.split([';', ',']).map(str::trim).filter(|s| !s.is_empty()) {
                if let Some((k, v)) = tok.split_once('=') {
                    opts.top_generics
                        .insert(k.trim().to_ascii_lowercase(), parse_generic_val(v));
                }
            }
        }

        let mut db = SourceDb::new();
        let mut ws = SemaWorkspace::new();
        for (lib, p) in &lib_entries {
            let fid = match db.load_file(p) {
                Ok(f) => f,
                Err(e) => {
                    set_last_error(format!("failed to read {}: {e}", p.display()));
                    return -2;
                }
            };
            let src = db.get(fid).unwrap().text.clone();
            let parsed = forkline_syntax::parse(fid, &src);
            if parsed.diags.has_errors() {
                let first = parsed
                    .diags
                    .items()
                    .iter()
                    .find(|d| d.severity == forkline_base::Severity::Error)
                    .map(|d| d.message.clone())
                    .unwrap_or_else(|| "syntax error".to_owned());
                set_last_error(format!("parse error in {}: {first}", p.display()));
                return -3;
            }
            ws.add_parsed_file(lib, &parsed.tree, &src);
        }
        ws.analyze_all();
        let design = match elaborate(&mut ws, &db, top_str, &opts) {
            Ok(d) => d,
            Err(e) => {
                let msg = e
                    .items()
                    .iter()
                    .find(|d| d.severity == forkline_base::Severity::Error)
                    .map(|d| d.message.clone())
                    .unwrap_or_else(|| "elaboration error".to_owned());
                set_last_error(format!("elaboration failed for `{top_str}`: {msg}"));
                return -4;
            }
        };

        let rt = VpiRuntime::new(db, design, enable_cov != 0);
        let mut guard = lock_rt();
        *guard = Some(rt);
        0
    })
}

/// Compile, elaborate, and load a VHDL design into the VPI runtime.
/// `files_csv` is a semicolon- or comma-separated list of VHDL file paths (or directories).
/// Returns `0` on success, negative on error.
///
/// # Safety
/// If non-null, `top` and `files_csv` must point to valid NUL-terminated C strings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_load(top: *const c_char, files_csv: *const c_char) -> c_int {
    unsafe { forkline_vpi_load_opts(top, files_csv, ptr::null(), 0) }
}

/// Toggle quiet mode (`1` suppresses VHDL `report` stdout prints; `0` prints them).
#[unsafe(no_mangle)]
pub extern "C" fn forkline_vpi_set_quiet(quiet: c_int) -> c_int {
    ffi_guard(-1, || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return -1;
        };
        rt.quiet = quiet != 0;
        0
    })
}

/// Query the next queued VHDL simulation event time in femtoseconds.
/// Returns `1` if an event is queued (writing `*out_fs`), `0` if queue is empty, `-1` if unloaded.
///
/// # Safety
/// `out_fs` must be either null or a valid aligned writable pointer to a `u64`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_next_event_fs(out_fs: *mut u64) -> c_int {
    ffi_guard(-1, || {
        let guard = lock_rt();
        let Some(rt) = guard.as_ref() else {
            return -1;
        };
        if let Some(std::cmp::Reverse(ev)) = rt.state.queue.peek() {
            if !out_fs.is_null() {
                unsafe {
                    *out_fs = ev.time_fs;
                }
            }
            1
        } else {
            0
        }
    })
}

/// Returns `1` if pending delta updates exist at the current simulation timestamp, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn forkline_vpi_has_deltas() -> c_int {
    ffi_guard(0, || {
        let guard = lock_rt();
        guard
            .as_ref()
            .map(|rt| i32::from(rt.state.has_pending_deltas()))
            .unwrap_or(0)
    })
}

/// Returns `1` if the simulation has stopped (`finish`/`stop`/failure), else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn forkline_vpi_is_stopped() -> c_int {
    ffi_guard(1, || {
        let guard = lock_rt();
        guard
            .as_ref()
            .map(|rt| i32::from(rt.state.stopped))
            .unwrap_or(1)
    })
}

/// Settle all delta cycles at `now_fs` and write changed `vpiHandle`s into `out_changed`.
/// Returns total number of changed signals (may exceed `max_changed`), or `-1` on error.
///
/// # Safety
/// If `out_changed` is non-null and `max_changed > 0`, `out_changed` must point to a writable
/// buffer of at least `max_changed` `usize` elements.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_settle_deltas(
    out_changed: *mut usize,
    max_changed: usize,
) -> c_int {
    ffi_guard(-1, || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return -1;
        };
        let changed = rt.with_sim(|s| s.settle_current_deltas());
        let total = changed.len();
        if !out_changed.is_null() && max_changed > 0 {
            for (i, sig) in changed.into_iter().take(max_changed).enumerate() {
                let h = handle_to_id(rt.handle_for_sig(sig));
                unsafe {
                    *out_changed.add(i) = h;
                }
            }
        }
        total as c_int
    })
}

/// Advance simulation time by one event slot up to `max_fs` (settling deltas) and write
/// changed `vpiHandle`s into `out_changed`.
/// Returns total number of changed signals, `-2` if already stopped, or `-1` on error.
///
/// # Safety
/// If `out_changed` is non-null and `max_changed > 0`, `out_changed` must point to a writable
/// buffer of at least `max_changed` `usize` elements.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_step_slot(
    max_fs: u64,
    out_changed: *mut usize,
    max_changed: usize,
) -> c_int {
    ffi_guard(-1, || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return -1;
        };
        if rt.state.stopped {
            return -2;
        }
        let (_now, changed) = rt.with_sim(|s| s.step_one_time_slot(max_fs));
        let total = changed.len();
        if !out_changed.is_null() && max_changed > 0 {
            for (i, sig) in changed.into_iter().take(max_changed).enumerate() {
                let h = handle_to_id(rt.handle_for_sig(sig));
                unsafe {
                    *out_changed.add(i) = h;
                }
            }
        }
        total as c_int
    })
}

/// Query high-level signal kind (`FL_KIND_*`) for accurate cocotb/Python handle mapping.
///
/// # Safety
/// `obj` is an opaque integer-encoded `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_sig_kind(obj: VpiHandle) -> c_int {
    ffi_guard(FL_KIND_UNKNOWN, || {
        let guard = lock_rt();
        let Some(rt) = guard.as_ref() else {
            return FL_KIND_UNKNOWN;
        };
        let Some(HandleObj::Signal(sid)) = rt.get_handle(obj) else {
            return FL_KIND_UNKNOWN;
        };
        let info = rt.design.signal(*sid);
        match &info.layout {
            ValueLayout::Logic9 => FL_KIND_LOGIC,
            ValueLayout::Array { elem, .. } => match elem.as_ref() {
                ValueLayout::Logic9 => FL_KIND_LOGIC_ARRAY,
                _ => FL_KIND_ARRAY,
            },
            ValueLayout::Scalar { bits: 53, .. } => FL_KIND_REAL,
            ValueLayout::Scalar { .. } => FL_KIND_INTEGER,
            ValueLayout::Enum { .. } => FL_KIND_ENUM,
            ValueLayout::Record { .. } => FL_KIND_RECORD,
        }
    })
}

/// Query array range `(left, right, dir)` where `dir` is `-1` (downto), `1` (to), or `0` (scalar).
///
/// # Safety
/// Each of `out_left`, `out_right`, and `out_dir` must be either null or a valid writable pointer
/// to a `c_int`. `obj` is an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_sig_range(
    obj: VpiHandle,
    out_left: *mut c_int,
    out_right: *mut c_int,
    out_dir: *mut c_int,
) -> c_int {
    ffi_guard(-1, || {
        let guard = lock_rt();
        let Some(rt) = guard.as_ref() else {
            return -1;
        };
        let Some(HandleObj::Signal(sid)) = rt.get_handle(obj) else {
            return -1;
        };
        let info = rt.design.signal(*sid);
        let (l, r, d) = match &info.layout {
            ValueLayout::Array {
                left, dir, right, ..
            } => (
                *left as c_int,
                *right as c_int,
                match dir {
                    Dir::Downto => -1,
                    Dir::To => 1,
                },
            ),
            _ => (0, 0, 0),
        };
        unsafe {
            if !out_left.is_null() {
                *out_left = l;
            }
            if !out_right.is_null() {
                *out_right = r;
            }
            if !out_dir.is_null() {
                *out_dir = d;
            }
        }
        0
    })
}

/// Inject a single-bit SEU (`force == 0`) or stuck-at flip (`force != 0`) at `bit_lsb` on `obj`.
/// Returns `0` on success, negative on error.
///
/// # Safety
/// `obj` is an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_inject_bit_flip(
    obj: VpiHandle,
    bit_lsb: u32,
    force: c_int,
) -> c_int {
    ffi_guard(-1, || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return -1;
        };
        let Some(HandleObj::Signal(sid)) = rt.get_handle(obj).cloned() else {
            return -2;
        };
        let res = rt.with_sim(|s| s.inject_bit_flip(sid, bit_lsb as usize, force != 0));
        if res.is_some() { 0 } else { -3 }
    })
}

/// Return a JSON array of signals currently containing X/U/W/`-` metavalues.
/// `filter` may be null or a case-insensitive substring filter on signal path.
///
/// # Safety
/// If non-null, `filter` must point to a valid NUL-terminated C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_xguard_json(filter: *const c_char) -> *const c_char {
    ffi_guard(ptr::null(), || {
        let filter_low = if filter.is_null() {
            None
        } else {
            (unsafe { CStr::from_ptr(filter) })
                .to_str()
                .ok()
                .map(|s| s.trim().to_ascii_lowercase())
                .filter(|s| !s.is_empty())
        };
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return ptr::null();
        };
        let mut items = Vec::new();
        for (idx, info) in rt.design.signals.iter().enumerate() {
            if let Some(ref f) = filter_low
                && !info.path.to_ascii_lowercase().contains(f)
            {
                continue;
            }
            let sid = SigId(idx as u32);
            let raw = rt.state.sig_bytes(&rt.design, sid);
            let val = decode_signal_with_interner(info, raw, &rt.design.interner);
            if val.has_unknown_logic() {
                items.push(Json::obj(vec![
                    ("path", Json::from(info.path.clone())),
                    ("value", Json::from(val.to_bit_string())),
                ]));
            }
        }
        let s = Json::Array(items).to_string_compact();
        rt.store_value_cstr(&s)
    })
}

/// Return structured live coverage JSON if coverage was enabled via `forkline_vpi_load_opts`,
/// or `null` if coverage is disabled.
#[unsafe(no_mangle)]
pub extern "C" fn forkline_vpi_cov_json() -> *const c_char {
    ffi_guard(ptr::null(), || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return ptr::null();
        };
        let (Some(cp), Some(cs)) = (rt.cov_plan.as_ref(), rt.state.coverage.as_deref()) else {
            return ptr::null();
        };
        let j = coverage_to_json(&rt.design, Some(&rt.db), cp, cs);
        let s = j.to_string_compact();
        rt.store_value_cstr(&s)
    })
}

/// Drop a previously saved CoW snapshot (`0` = removed, `-2` = not found).
///
/// # Safety
/// If non-null, `name` must point to a valid NUL-terminated C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_snapshot_drop(name: *const c_char) -> c_int {
    ffi_guard(-1, || {
        if name.is_null() {
            return -1;
        }
        let Ok(n) = (unsafe { CStr::from_ptr(name) }).to_str() else {
            return -1;
        };
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return -1;
        };
        if rt.snapshots.remove(n).is_some() { 0 } else { -2 }
    })
}

/// Return a JSON array of all saved snapshot names (sorted).
#[unsafe(no_mangle)]
pub extern "C" fn forkline_vpi_snapshot_list_json() -> *const c_char {
    ffi_guard(ptr::null(), || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return ptr::null();
        };
        let mut names: Vec<String> = rt.snapshots.keys().cloned().collect();
        names.sort();
        let s = Json::Array(names.into_iter().map(Json::from).collect()).to_string_compact();
        rt.store_value_cstr(&s)
    })
}

/// Step the loaded VPI runtime up to `stop_fs`, firing registered VPI callbacks
/// (`cbStartOfSimulation`, `cbValueChange`, `cbAfterDelay`, `cbReadWriteSynch`,
/// `cbReadOnlySynch`, `cbNextSimTime`, `cbEndOfSimulation`) in IEEE order.
/// Returns `0` on completion, or `-1` on unloaded runtime or iteration-cap overflow.
#[unsafe(no_mangle)]
pub extern "C" fn forkline_vpi_step_until(stop_fs: u64) -> c_int {
    ffi_guard(-1, || {
        clear_last_error();
        // 1. Fire cbStartOfSimulation once
        let start_cbs = {
            let mut guard = lock_rt();
            let Some(rt) = guard.as_mut() else {
                set_last_error("VPI runtime is not loaded");
                return -1;
            };
            if !rt.started {
                rt.started = true;
                let now = rt.state.now_fs;
                Some((rt.take_ready_callbacks(CB_START_OF_SIMULATION, now, &[]), now))
            } else {
                None
            }
        };
        if let Some((cbs, now)) = start_cbs {
            invoke_callbacks(cbs, now);
        }

        const MAX_STEP_ITERS: usize = 2_000_000;
        let mut completed = false;
        for _ in 0..MAX_STEP_ITERS {
            let pre_stop_end_cbs = {
                let mut guard = lock_rt();
                let Some(rt) = guard.as_mut() else {
                    set_last_error("VPI runtime is not loaded");
                    return -1;
                };
                if rt.state.stopped {
                    let now = rt.state.now_fs;
                    Some((rt.take_ready_callbacks(CB_END_OF_SIMULATION, now, &[]), now))
                } else {
                    None
                }
            };
            if let Some((end_cbs, now)) = pre_stop_end_cbs {
                invoke_callbacks(end_cbs, now);
                completed = true;
                break;
            }

            let (now_fs, changed, reached_stop) = {
                let mut guard = lock_rt();
                let Some(rt) = guard.as_mut() else {
                    set_last_error("VPI runtime is not loaded");
                    return -1;
                };
                let next_cb = rt.next_cb_wake_fs();
                let next_sim = rt.state.queue.peek().map(|std::cmp::Reverse(e)| e.time_fs);
                let target = match (next_cb, next_sim) {
                    (Some(a), Some(b)) => a.min(b).min(stop_fs),
                    (Some(a), None) => a.min(stop_fs),
                    (None, Some(b)) => b.min(stop_fs),
                    (None, None) => stop_fs,
                };
                let (now, ch) = if rt.state.has_pending_deltas() {
                    let ch = rt.with_sim(|s| s.settle_current_deltas());
                    (rt.state.now_fs, ch)
                } else if target > rt.state.now_fs {
                    rt.with_sim(|s| s.step_one_time_slot(target))
                } else {
                    let ch = rt.with_sim(|s| s.settle_current_deltas());
                    (rt.state.now_fs, ch)
                };
                let done = now >= stop_fs
                    && !rt.state.has_pending_deltas()
                    && rt.next_cb_wake_fs().is_none_or(|w| w > stop_fs);
                (now, ch, done)
            };

            // Fire phase callbacks OUTSIDE the mutex so callbacks can freely call `vpi_*` APIs!
            let vc_cbs = {
                let mut guard = lock_rt();
                guard
                    .as_mut()
                    .map(|rt| rt.take_ready_callbacks(CB_VALUE_CHANGE, now_fs, &changed))
                    .unwrap_or_default()
            };
            invoke_callbacks(vc_cbs, now_fs);

            let delay_cbs = {
                let mut guard = lock_rt();
                guard
                    .as_mut()
                    .map(|rt| rt.take_ready_callbacks(CB_AFTER_DELAY, now_fs, &changed))
                    .unwrap_or_default()
            };
            invoke_callbacks(delay_cbs, now_fs);

            let rw_cbs = {
                let mut guard = lock_rt();
                guard
                    .as_mut()
                    .map(|rt| rt.take_ready_callbacks(CB_READ_WRITE_SYNCH, now_fs, &changed))
                    .unwrap_or_default()
            };
            invoke_callbacks(rw_cbs, now_fs);

            // If any ReadWrite/ValueChange callback deposited/forced signals at `now_fs`
            // (and did not stop simulation), re-enter delta settlement before ReadOnly callbacks!
            let has_callback_deltas = {
                let guard = lock_rt();
                guard
                    .as_ref()
                    .is_some_and(|rt| !rt.state.stopped && rt.state.has_pending_deltas())
            };
            if has_callback_deltas {
                continue;
            }

            let ro_cbs = {
                let mut guard = lock_rt();
                guard
                    .as_mut()
                    .map(|rt| rt.take_ready_callbacks(CB_READ_ONLY_SYNCH, now_fs, &changed))
                    .unwrap_or_default()
            };
            invoke_callbacks(ro_cbs, now_fs);

            let next_cbs = {
                let mut guard = lock_rt();
                guard
                    .as_mut()
                    .map(|rt| rt.take_ready_callbacks(CB_NEXT_SIM_TIME, now_fs, &changed))
                    .unwrap_or_default()
            };
            invoke_callbacks(next_cbs, now_fs);

            let stop_end_cbs = {
                let mut guard = lock_rt();
                guard.as_mut().and_then(|rt| {
                    if rt.state.stopped {
                        let now = rt.state.now_fs;
                        Some((rt.take_ready_callbacks(CB_END_OF_SIMULATION, now, &[]), now))
                    } else {
                        None
                    }
                })
            };
            if let Some((end_cbs, now)) = stop_end_cbs {
                invoke_callbacks(end_cbs, now);
                completed = true;
                break;
            }
            if reached_stop {
                completed = true;
                break;
            }
        }

        if !completed {
            let cap_exceeded = {
                let guard = lock_rt();
                guard.as_ref().is_some_and(|rt| {
                    !rt.state.stopped
                        && (rt.state.now_fs < stop_fs || rt.state.has_pending_deltas())
                })
            };
            if cap_exceeded {
                set_last_error("VPI scheduler exceeded 2,000,000 delta/event iterations");
                return -1;
            }
        }
        0
    })
}

/// Save a named CoW `SimState` snapshot directly from cocotb / Python (`0` = ok).
///
/// # Safety
/// If non-null, `name` must point to a valid NUL-terminated C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_snapshot_save(name: *const c_char) -> c_int {
    ffi_guard(-1, || {
        if name.is_null() {
            return -1;
        }
        let Ok(n) = (unsafe { CStr::from_ptr(name) }).to_str() else {
            return -1;
        };
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return -1;
        };
        let snap = rt.state.clone();
        rt.snapshots.insert(n.to_owned(), snap);
        0
    })
}

/// Restore a named CoW `SimState` snapshot directly from cocotb / Python (`0` = ok).
///
/// # Safety
/// If non-null, `name` must point to a valid NUL-terminated C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn forkline_vpi_snapshot_restore(name: *const c_char) -> c_int {
    ffi_guard(-1, || {
        if name.is_null() {
            return -1;
        }
        let Ok(n) = (unsafe { CStr::from_ptr(name) }).to_str() else {
            return -1;
        };
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return -1;
        };
        let Some(snap) = rt.snapshots.get(n).cloned() else {
            return -2;
        };
        rt.state = snap;
        0
    })
}

// =============================================================================
// Standard IEEE 1364 / cocotb VPI Exports
// =============================================================================

/// Iterate child objects of `type_` under `ref_handle` (`NULL` iterates top-level modules).
///
/// # Safety
/// `ref_handle` must be either null or an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_iterate(type_: c_int, ref_handle: VpiHandle) -> VpiHandle {
    ffi_guard(ptr::null_mut(), || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return ptr::null_mut();
        };
        let items: Vec<usize> = if ref_handle.is_null() {
            if type_ == VPI_MODULE {
                vec![handle_to_id(rt.handle_for_inst(rt.design.top))]
            } else {
                Vec::new()
            }
        } else {
            match rt.get_handle(ref_handle).cloned() {
                Some(HandleObj::Module(inst_id)) => match type_ {
                    VPI_MODULE | VPI_INTERNAL_SCOPE => {
                        let children = rt.design.instance(inst_id).children.clone();
                        children
                            .into_iter()
                            .map(|cid| handle_to_id(rt.handle_for_inst(cid)))
                            .collect()
                    }
                    VPI_NET | VPI_REG => {
                        let sigs = rt.design.instance(inst_id).signals.clone();
                        sigs.into_iter()
                            .map(|sid| handle_to_id(rt.handle_for_sig(sid)))
                            .collect()
                    }
                    VPI_PORT => {
                        let ports: Vec<SigId> = rt
                            .design
                            .instance(inst_id)
                            .ports
                            .iter()
                            .map(|p| p.sig_id)
                            .collect();
                        ports
                            .into_iter()
                            .map(|sid| handle_to_id(rt.handle_for_sig(sid)))
                            .collect()
                    }
                    _ => Vec::new(),
                },
                _ => Vec::new(),
            }
        };
        if items.is_empty() {
            return ptr::null_mut();
        }
        rt.alloc_handle(HandleObj::Iterator { items, cursor: 0 })
    })
}

/// Advance an iterator `VpiHandle`, returning the next child handle or `NULL` on completion.
/// Per IEEE 1364, reaching `NULL` automatically releases the iterator handle slot.
///
/// # Safety
/// `iter` is an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_scan(iter: VpiHandle) -> VpiHandle {
    ffi_guard(ptr::null_mut(), || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return ptr::null_mut();
        };
        let next_raw = match rt.get_handle_mut(iter) {
            Some(HandleObj::Iterator { items, cursor }) => {
                if *cursor >= items.len() {
                    None
                } else {
                    let raw = items[*cursor];
                    *cursor += 1;
                    Some(raw)
                }
            }
            _ => return ptr::null_mut(),
        };
        if let Some(raw) = next_raw {
            id_to_handle(raw)
        } else {
            rt.release_handle(iter);
            ptr::null_mut()
        }
    })
}

/// Obtain a 1-to-1 related handle (`VPI_MODULE` with `NULL` returns the top module).
///
/// # Safety
/// `ref_handle` must be either null or an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_handle(type_: c_int, ref_handle: VpiHandle) -> VpiHandle {
    ffi_guard(ptr::null_mut(), || {
        if type_ == VPI_MODULE && ref_handle.is_null() {
            let mut guard = lock_rt();
            let Some(rt) = guard.as_mut() else {
                return ptr::null_mut();
            };
            return rt.handle_for_inst(rt.design.top);
        }
        ptr::null_mut()
    })
}

/// Look up a signal or scope handle by hierarchical or local name.
///
/// # Safety
/// If non-null, `name` must point to a valid NUL-terminated C string. `scope` must be null or
/// an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_handle_by_name(name: *const c_char, scope: VpiHandle) -> VpiHandle {
    ffi_guard(ptr::null_mut(), || {
        if name.is_null() {
            return ptr::null_mut();
        }
        let Ok(raw) = (unsafe { CStr::from_ptr(name) }).to_str() else {
            return ptr::null_mut();
        };
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return ptr::null_mut();
        };
        let low = raw.trim().to_ascii_lowercase();

        let scope_prefix = match rt.get_handle(scope).cloned() {
            Some(HandleObj::Module(inst_id)) => Some(rt.design.instance(inst_id).path.clone()),
            _ => None,
        };

        let candidates: Vec<String> = if let Some(pref) = scope_prefix {
            vec![format!("{pref}.{low}"), low.clone(), format!(".{low}")]
        } else {
            vec![
                low.clone(),
                format!(".{low}"),
                format!(".{}.{low}", rt.design.top_name),
            ]
        };

        for cand in &candidates {
            if let Some(&sid) = rt.design.path_to_sig.get(cand) {
                return rt.handle_for_sig(sid);
            }
            if let Some(&iid) = rt.design.path_to_inst.get(cand) {
                return rt.handle_for_inst(iid);
            }
        }
        ptr::null_mut()
    })
}

/// Query an integer VPI property on `obj`.
///
/// # Safety
/// `obj` must be null or an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_get(prop: c_int, obj: VpiHandle) -> c_int {
    ffi_guard(0, || {
        let guard = lock_rt();
        let Some(rt) = guard.as_ref() else {
            return 0;
        };
        if prop == VPI_TIME_PRECISION || prop == VPI_TIME_UNIT {
            return -15; // 1 fs
        }
        match rt.get_handle(obj) {
            Some(HandleObj::Module(_)) => match prop {
                VPI_TYPE => VPI_MODULE,
                _ => 0,
            },
            Some(HandleObj::Signal(sid)) => {
                let info = rt.design.signal(*sid);
                match prop {
                    VPI_TYPE => {
                        if info.is_port {
                            VPI_PORT
                        } else {
                            VPI_NET
                        }
                    }
                    VPI_SIZE => info.width.unwrap_or(info.state_bytes.max(1)) as c_int,
                    VPI_VECTOR => {
                        if info.width.unwrap_or(1) > 1 {
                            1
                        } else {
                            0
                        }
                    }
                    VPI_SIGNED => i32::from(info.is_signed),
                    VPI_LEFT_RANGE => match &info.layout {
                        ValueLayout::Array { left, .. } => *left as c_int,
                        _ => 0,
                    },
                    VPI_RIGHT_RANGE => match &info.layout {
                        ValueLayout::Array { right, .. } => *right as c_int,
                        _ => 0,
                    },
                    VPI_DIRECTION => match info.port_mode {
                        Some(PortMode::In) => VPI_INPUT,
                        Some(PortMode::Out | PortMode::Buffer) => VPI_OUTPUT,
                        Some(PortMode::InOut | PortMode::Linkage | PortMode::View(_)) => VPI_INOUT,
                        None => 0,
                    },
                    _ => 0,
                }
            }
            _ => 0,
        }
    })
}

/// Query a string VPI property on `obj`. Returned pointers remain valid for the lifetime of
/// the currently loaded design.
///
/// # Safety
/// `obj` must be null or an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_get_str(prop: c_int, obj: VpiHandle) -> *const c_char {
    ffi_guard(ptr::null(), || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return ptr::null();
        };
        let text = match rt.get_handle(obj).cloned() {
            Some(HandleObj::Module(iid)) => {
                let inst = rt.design.instance(iid);
                match prop {
                    VPI_NAME => inst
                        .path
                        .rsplit('.')
                        .next()
                        .unwrap_or(&inst.entity_name)
                        .to_owned(),
                    VPI_FULL_NAME => inst.path.trim_start_matches('.').to_owned(),
                    VPI_DEF_NAME => inst.entity_name.clone(),
                    VPI_TYPE => "vpiModule".to_owned(),
                    _ => String::new(),
                }
            }
            Some(HandleObj::Signal(sid)) => {
                let info = rt.design.signal(sid);
                match prop {
                    VPI_NAME => info.display_name.clone(),
                    VPI_FULL_NAME => info.path.trim_start_matches('.').to_owned(),
                    VPI_TYPE => if info.is_port { "vpiPort" } else { "vpiNet" }.to_owned(),
                    _ => String::new(),
                }
            }
            _ => return ptr::null(),
        };
        rt.intern_static_cstr(&text)
    })
}

/// Query current simulation time in femtoseconds.
///
/// # Safety
/// `time_p` must be either null or a valid writable pointer to an `SVpiTime` struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_get_time(_obj: VpiHandle, time_p: *mut SVpiTime) {
    ffi_guard((), || {
        if time_p.is_null() {
            return;
        }
        let guard = lock_rt();
        let now_fs = guard.as_ref().map(|rt| rt.state.now_fs).unwrap_or(0);
        unsafe {
            (*time_p).high = (now_fs >> 32) as u32;
            (*time_p).low = (now_fs & 0xFFFF_FFFF) as u32;
            (*time_p).real = now_fs as f64;
        }
    })
}

/// Read the current value of signal `obj` in the format requested by `(*value_p).format`.
///
/// # Safety
/// `value_p` must be either null or a valid readable/writable pointer to an `SVpiValue` struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_get_value(obj: VpiHandle, value_p: *mut SVpiValue) {
    ffi_guard((), || {
        if value_p.is_null() {
            return;
        }
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return;
        };
        let Some(HandleObj::Signal(sid)) = rt.get_handle(obj).cloned() else {
            return;
        };
        let info = rt.design.signal(sid);
        let raw_bytes = rt.state.sig_bytes(&rt.design, sid);
        let val = decode_signal_with_interner(info, raw_bytes, &rt.design.interner);
        let fmt = unsafe { (*value_p).format };
        match fmt {
            VPI_BIN_STR_VAL | VPI_STRING_VAL => {
                let s = val.to_bit_string();
                let ptr = rt.store_value_cstr(&s) as *mut c_char;
                unsafe {
                    (*value_p).value.str_val = ptr;
                }
            }
            VPI_HEX_STR_VAL => {
                let s = if is_logic_layout(&info.layout) {
                    format_bits_radix(&val.to_bit_string(), 4)
                } else {
                    format!("{:X}", val.to_int().unwrap_or(0))
                };
                let ptr = rt.store_value_cstr(&s) as *mut c_char;
                unsafe {
                    (*value_p).value.str_val = ptr;
                }
            }
            VPI_DEC_STR_VAL => {
                let s = match val {
                    SimVal::Real(f) => format!("{f}"),
                    other => format!("{}", other.to_int().unwrap_or(0)),
                };
                let ptr = rt.store_value_cstr(&s) as *mut c_char;
                unsafe {
                    (*value_p).value.str_val = ptr;
                }
            }
            VPI_OCT_STR_VAL => {
                let s = if is_logic_layout(&info.layout) {
                    format_bits_radix(&val.to_bit_string(), 3)
                } else {
                    format!("{:o}", val.to_int().unwrap_or(0))
                };
                let ptr = rt.store_value_cstr(&s) as *mut c_char;
                unsafe {
                    (*value_p).value.str_val = ptr;
                }
            }
            VPI_INT_VAL => {
                let n = val.to_int().unwrap_or(0) as c_int;
                unsafe {
                    (*value_p).value.integer = n;
                }
            }
            VPI_REAL_VAL => {
                let r = match val {
                    SimVal::Real(f) => f,
                    other => other.to_int().unwrap_or(0) as f64,
                };
                unsafe {
                    (*value_p).value.real = r;
                }
            }
            VPI_VECTOR_VAL => {
                let bits_str = val.to_bit_string();
                let n_bits = bits_str.len().max(1);
                let n_words = n_bits.div_ceil(32);
                let mut words = vec![SVpiVecval::default(); n_words];
                for (idx, ch) in bits_str.chars().rev().enumerate() {
                    let w = idx / 32;
                    let b = idx % 32;
                    match ch {
                        '1' | 'H' => words[w].aval |= 1u32 << b,
                        '0' | 'L' => {}
                        'Z' => words[w].bval |= 1u32 << b,
                        _ => {
                            words[w].aval |= 1u32 << b;
                            words[w].bval |= 1u32 << b;
                        }
                    }
                }
                let ptr = rt.store_value_vec(words);
                unsafe {
                    (*value_p).value.vector = ptr;
                }
            }
            _ => {}
        }
    })
}

/// Deposit, force, or release a signal value on `obj`.
///
/// # Safety
/// Unless `flags == VPI_RELEASE_FLAG`, `value_p` must be null or point to a valid `SVpiValue`
/// whose active union payload matches `(*value_p).format` (NUL-terminated C string for string
/// formats, or at least `ceil(width / 32)` `SVpiVecval` words for `VPI_VECTOR_VAL`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_put_value(
    obj: VpiHandle,
    value_p: *mut SVpiValue,
    _time_p: *mut SVpiTime,
    flags: c_int,
) -> VpiHandle {
    ffi_guard(ptr::null_mut(), || {
        clear_last_error();
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return ptr::null_mut();
        };
        let Some(HandleObj::Signal(sid)) = rt.get_handle(obj).cloned() else {
            return ptr::null_mut();
        };
        if flags == VPI_RELEASE_FLAG {
            rt.with_sim(|s| s.release_signal(sid));
            return ptr::null_mut();
        }
        if value_p.is_null() {
            return ptr::null_mut();
        }
        let info = rt.design.signal(sid);
        let sim_val = unsafe {
            match (*value_p).format {
                VPI_INT_VAL => SimVal::Int((*value_p).value.integer as i64),
                VPI_REAL_VAL => SimVal::Real((*value_p).value.real),
                VPI_HEX_STR_VAL => {
                    if (*value_p).value.str_val.is_null() {
                        return ptr::null_mut();
                    }
                    let Ok(s) = CStr::from_ptr((*value_p).value.str_val).to_str() else {
                        return ptr::null_mut();
                    };
                    let Some(sv) = parse_radix_sim_val(s, 4, info) else {
                        set_last_error("invalid VPI_HEX_STR_VAL literal");
                        return ptr::null_mut();
                    };
                    sv
                }
                VPI_OCT_STR_VAL => {
                    if (*value_p).value.str_val.is_null() {
                        return ptr::null_mut();
                    }
                    let Ok(s) = CStr::from_ptr((*value_p).value.str_val).to_str() else {
                        return ptr::null_mut();
                    };
                    let Some(sv) = parse_radix_sim_val(s, 3, info) else {
                        set_last_error("invalid VPI_OCT_STR_VAL literal");
                        return ptr::null_mut();
                    };
                    sv
                }
                VPI_VECTOR_VAL => {
                    let vec_ptr = (*value_p).value.vector;
                    if vec_ptr.is_null() {
                        return ptr::null_mut();
                    }
                    if !is_logic_layout(&info.layout) {
                        set_last_error(
                            "VPI_VECTOR_VAL is only supported on logic scalars and 1-D logic vectors",
                        );
                        return ptr::null_mut();
                    }
                    let Some(n_bits) = info.width.filter(|&w| w > 0) else {
                        set_last_error("VPI_VECTOR_VAL target signal has unknown or zero bit width");
                        return ptr::null_mut();
                    };
                    let mut bin = String::with_capacity(n_bits);
                    for idx in (0..n_bits).rev() {
                        let w = *vec_ptr.add(idx / 32);
                        let b = idx % 32;
                        let a = (w.aval >> b) & 1;
                        let bv = (w.bval >> b) & 1;
                        bin.push(match (a, bv) {
                            (0, 0) => '0',
                            (1, 0) => '1',
                            (0, 1) => 'Z',
                            _ => 'X',
                        });
                    }
                    if matches!(info.layout, ValueLayout::Logic9) {
                        let l = bin
                            .chars()
                            .next()
                            .and_then(Logic9::from_char)
                            .unwrap_or(Logic9::X);
                        SimVal::Logic(l)
                    } else {
                        SimVal::from_bin_str(&bin, info.is_signed).unwrap_or(SimVal::Str(bin))
                    }
                }
                VPI_BIN_STR_VAL | VPI_STRING_VAL => {
                    if (*value_p).value.str_val.is_null() {
                        return ptr::null_mut();
                    }
                    let Ok(s) = CStr::from_ptr((*value_p).value.str_val).to_str() else {
                        return ptr::null_mut();
                    };
                    if matches!(info.layout, ValueLayout::Logic9) {
                        let l = s
                            .chars()
                            .next()
                            .and_then(Logic9::from_char)
                            .unwrap_or(Logic9::X);
                        SimVal::Logic(l)
                    } else if matches!(info.layout, ValueLayout::Scalar { bits: 53, .. }) {
                        let Ok(r) = s.trim().parse::<f64>() else {
                            set_last_error("invalid VPI_STRING_VAL real literal");
                            return ptr::null_mut();
                        };
                        SimVal::Real(r)
                    } else {
                        SimVal::from_bin_str(s, info.is_signed).unwrap_or(SimVal::Str(s.to_owned()))
                    }
                }
                _ => return ptr::null_mut(),
            }
        };
        let bytes = encode_signal_with_interner(info, &sim_val, &rt.design.interner);
        if flags == VPI_FORCE_FLAG {
            rt.with_sim(|s| s.force_signal(sid, bytes, None));
        } else {
            rt.with_sim(|s| s.deposit_signal(sid, bytes));
        }
        ptr::null_mut()
    })
}

/// Register an IEEE 1364 VPI callback (`cbValueChange`, `cbAfterDelay`, `cbReadWriteSynch`, etc.).
///
/// # Safety
/// `cb_data_p` must be either null or a valid readable pointer to an `SCbData` struct. If
/// `cb_data_p` has `reason == CB_AFTER_DELAY` and a non-null `time` pointer, `time` must point
/// to a valid `SVpiTime`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_register_cb(cb_data_p: *mut SCbData) -> VpiHandle {
    ffi_guard(ptr::null_mut(), || {
        if cb_data_p.is_null() {
            return ptr::null_mut();
        }
        let cb_data = unsafe { *cb_data_p };
        let Some(cb_rtn) = cb_data.cb_rtn else {
            return ptr::null_mut();
        };
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return ptr::null_mut();
        };
        let sig = match rt.get_handle(cb_data.obj) {
            Some(HandleObj::Signal(sid)) => Some(*sid),
            _ => None,
        };
        let wake_fs = if cb_data.reason == CB_AFTER_DELAY && !cb_data.time.is_null() {
            let t = unsafe { *cb_data.time };
            let rel = ((t.high as u64) << 32) | (t.low as u64);
            Some(rt.state.now_fs.saturating_add(rel))
        } else {
            None
        };
        let id = rt.next_cb_id;
        rt.next_cb_id += 1;
        rt.callbacks.push(RegisteredCb {
            id,
            reason: cb_data.reason,
            cb_rtn,
            sig,
            obj: handle_to_id(cb_data.obj),
            wake_fs,
            user_data: cb_data.user_data,
            active: true,
        });
        rt.alloc_handle(HandleObj::Callback(id))
    })
}

/// Remove a previously registered VPI callback and reclaim its handle slot.
///
/// # Safety
/// `cb_obj` is an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_remove_cb(cb_obj: VpiHandle) -> c_int {
    ffi_guard(0, || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return 0;
        };
        let Some(HandleObj::Callback(id)) = rt.get_handle(cb_obj).cloned() else {
            return 0;
        };
        let mut removed = rt.in_flight_cbs.remove(&id);
        for cb in &mut rt.callbacks {
            if cb.id == id {
                cb.active = false;
                removed = true;
            }
        }
        rt.callbacks.retain(|cb| cb.active);
        rt.release_handle(cb_obj);
        i32::from(removed)
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn vpi_control(op: c_int) -> c_int {
    ffi_guard(0, || {
        if op == VPI_STOP || op == VPI_FINISH {
            let mut guard = lock_rt();
            if let Some(rt) = guard.as_mut() {
                rt.state.stopped = true;
                return 1;
            }
        }
        0
    })
}

/// Populate simulator product/version metadata into `info`.
///
/// # Safety
/// `info` must be either null or a valid writable pointer to an `SVpiVlogInfo` struct.
/// The `product` and `version` string pointers remain valid for the lifetime of the loaded design
/// and must be treated as read-only by callers.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_get_vlog_info(info: *mut SVpiVlogInfo) -> c_int {
    ffi_guard(0, || {
        if info.is_null() {
            return 0;
        }
        let guard = lock_rt();
        if let Some(rt) = guard.as_ref() {
            unsafe {
                (*info).argc = 0;
                (*info).argv = ptr::null_mut();
                (*info).product = rt.product_cstr.as_mut_ptr();
                (*info).version = rt.version_cstr.as_mut_ptr();
            }
            return 1;
        }
        0
    })
}

/// Look up an indexed child scope (e.g. `for ... generate` instance) under `obj`.
///
/// # Safety
/// `obj` is an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_handle_by_index(obj: VpiHandle, idx: c_int) -> VpiHandle {
    ffi_guard(ptr::null_mut(), || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return ptr::null_mut();
        };
        if let Some(HandleObj::Module(iid)) = rt.get_handle(obj).cloned() {
            let base = rt.design.instance(iid).path.clone();
            let cand = format!("{base}({idx})");
            if let Some(&cid) = rt.design.path_to_inst.get(&cand) {
                return rt.handle_for_inst(cid);
            }
        }
        ptr::null_mut()
    })
}

/// Release a `VpiHandle` (`Iterator` and `Callback` slots are recycled with an incremented
/// generation tag; `Module` and `Signal` handles stay valid for the loaded design).
///
/// # Safety
/// `obj` is an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_release_handle(obj: VpiHandle) -> c_int {
    ffi_guard(0, || {
        let mut guard = lock_rt();
        let Some(rt) = guard.as_mut() else {
            return 0;
        };
        i32::from(rt.release_handle(obj))
    })
}

/// Legacy IEEE 1364 alias for [`vpi_release_handle`].
///
/// # Safety
/// `obj` is an opaque `VpiHandle` validated against the active runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_free_object(obj: VpiHandle) -> c_int {
    unsafe { vpi_release_handle(obj) }
}

/// Query the error status of the most recent VPI operation (`0` if clean, `3` (`vpiError`) if
/// an active error was recorded).
///
/// # Safety
/// `info` must be either null or a valid writable pointer to an `SVpiErrorInfo` struct.
/// When an error is active, `(*info).message` points to a read-only NUL-terminated C string
/// owned by Forkline's 16-slot error ring buffer: callers MUST NOT mutate or free `message`,
/// and the pointer remains valid across `clear_last_error()` until 16 subsequent errors occur.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vpi_chk_error(info: *mut SVpiErrorInfo) -> c_int {
    ffi_guard(0, || {
        let g = last_error_mutex()
            .lock()
            .unwrap_or_else(|p| p.into_inner());
        let has_err = g.has_active_error;
        if !info.is_null() {
            unsafe {
                (*info).state = 0;
                (*info).level = if has_err { 3 } else { 0 };
                (*info).message = if has_err { g.latest_ptr } else { ptr::null_mut() };
                (*info).product = ptr::null_mut();
                (*info).code = ptr::null_mut();
                (*info).file = ptr::null_mut();
                (*info).line = 0;
            }
        }
        if has_err { 3 } else { 0 }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU32, Ordering};

    static TEST_LOCK: Mutex<()> = Mutex::new(());
    static VC_HITS: AtomicU32 = AtomicU32::new(0);
    static DELAY_HITS: AtomicU32 = AtomicU32::new(0);
    static END_HITS: AtomicU32 = AtomicU32::new(0);

    extern "C" fn on_val_change(_cb: *mut SCbData) -> c_int {
        VC_HITS.fetch_add(1, Ordering::SeqCst);
        0
    }

    extern "C" fn on_delay(_cb: *mut SCbData) -> c_int {
        DELAY_HITS.fetch_add(1, Ordering::SeqCst);
        0
    }

    extern "C" fn on_end(_cb: *mut SCbData) -> c_int {
        END_HITS.fetch_add(1, Ordering::SeqCst);
        0
    }

    extern "C" fn on_finish_delay(_cb: *mut SCbData) -> c_int {
        vpi_control(VPI_FINISH);
        0
    }

    #[test]
    fn vpi_c_abi_discovery_value_rw_callbacks_and_cow_snapshots() {
        let _guard = TEST_LOCK.lock().unwrap_or_else(|p| p.into_inner());
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity dut is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    o_cnt : out unsigned(7 downto 0)
  );
end entity dut;

architecture rtl of dut is
  signal r_cnt : unsigned(7 downto 0) := (others => '0');
begin
  o_cnt <= r_cnt;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_cnt <= (others => '0');
      else
        r_cnt <= r_cnt + 1;
      end if;
    end if;
  end process;
end architecture rtl;
"#;
        let tmp = std::env::temp_dir().join("forkline_vpi_test.vhd");
        std::fs::write(&tmp, src).unwrap();

        let top_c = CString::new("dut").unwrap();
        let path_c = CString::new(tmp.to_string_lossy().as_ref()).unwrap();
        assert_eq!(unsafe { forkline_vpi_load(top_c.as_ptr(), path_c.as_ptr()) }, 0);
        assert!(forkline_vpi_last_error().is_null());

        // 1. Discover top module & signals via VPI handles
        let root = unsafe { vpi_handle(VPI_MODULE, ptr::null_mut()) };
        assert!(!root.is_null());
        let name_ptr = unsafe { vpi_get_str(VPI_NAME, root) };
        assert_eq!(unsafe { CStr::from_ptr(name_ptr) }.to_str().unwrap(), "dut");

        let clk_name = CString::new("i_clk").unwrap();
        let rst_name = CString::new("i_rst").unwrap();
        let cnt_name = CString::new("o_cnt").unwrap();
        let h_clk = unsafe { vpi_handle_by_name(clk_name.as_ptr(), root) };
        let h_rst = unsafe { vpi_handle_by_name(rst_name.as_ptr(), root) };
        let h_cnt = unsafe { vpi_handle_by_name(cnt_name.as_ptr(), root) };
        assert!(!h_clk.is_null() && !h_rst.is_null() && !h_cnt.is_null());
        assert_eq!(unsafe { vpi_get(VPI_SIZE, h_cnt) }, 8);

        // 2. Register cbValueChange on o_cnt and cbAfterDelay at 25 ns
        VC_HITS.store(0, Ordering::SeqCst);
        DELAY_HITS.store(0, Ordering::SeqCst);
        let mut vc_cb = SCbData {
            reason: CB_VALUE_CHANGE,
            cb_rtn: Some(on_val_change),
            obj: h_cnt,
            time: ptr::null_mut(),
            value: ptr::null_mut(),
            index: 0,
            user_data: ptr::null_mut(),
        };
        let h_vc = unsafe { vpi_register_cb(&mut vc_cb) };
        assert!(!h_vc.is_null());

        let mut delay_t = SVpiTime {
            type_: VPI_SIM_TIME,
            high: 0,
            low: 25_000_000, // 25 ns in fs
            real: 0.0,
        };
        let mut dl_cb = SCbData {
            reason: CB_AFTER_DELAY,
            cb_rtn: Some(on_delay),
            obj: ptr::null_mut(),
            time: &mut delay_t,
            value: ptr::null_mut(),
            index: 0,
            user_data: ptr::null_mut(),
        };
        let h_dl = unsafe { vpi_register_cb(&mut dl_cb) };
        assert!(!h_dl.is_null());

        // 3. Drive clock edges directly through vpi_put_value (cocotb style!)
        let zero_c = CString::new("0").unwrap();
        let one_c = CString::new("1").unwrap();
        let mut v_zero = SVpiValue {
            format: VPI_BIN_STR_VAL,
            value: VpiValueUnion {
                str_val: zero_c.as_ptr() as *mut c_char,
            },
        };
        let mut v_one = SVpiValue {
            format: VPI_BIN_STR_VAL,
            value: VpiValueUnion {
                str_val: one_c.as_ptr() as *mut c_char,
            },
        };

        unsafe { vpi_put_value(h_rst, &mut v_zero, ptr::null_mut(), VPI_NO_DELAY) };
        let mut t_fs = 0u64;
        for cycle in 0..4u64 {
            unsafe { vpi_put_value(h_clk, &mut v_zero, ptr::null_mut(), VPI_NO_DELAY) };
            t_fs += 5_000_000;
            assert_eq!(forkline_vpi_step_until(t_fs), 0);
            unsafe { vpi_put_value(h_clk, &mut v_one, ptr::null_mut(), VPI_NO_DELAY) };
            t_fs += 5_000_000;
            assert_eq!(forkline_vpi_step_until(t_fs), 0);
            if cycle == 1 {
                let snap_c = CString::new("cycle2").unwrap();
                assert_eq!(unsafe { forkline_vpi_snapshot_save(snap_c.as_ptr()) }, 0);
            }
        }

        let mut out_val = SVpiValue {
            format: VPI_INT_VAL,
            value: VpiValueUnion { integer: 0 },
        };
        unsafe { vpi_get_value(h_cnt, &mut out_val) };
        assert_eq!(unsafe { out_val.value.integer }, 4);
        assert!(VC_HITS.load(Ordering::SeqCst) >= 4);
        assert_eq!(DELAY_HITS.load(Ordering::SeqCst), 1);

        // Fired one-shot cbAfterDelay must be reclaimed from rt.callbacks; only persistent vc_cb remains
        {
            let guard = lock_rt();
            let rt = guard.as_ref().unwrap();
            assert_eq!(rt.callbacks.len(), 1);
        }

        // 4. CoW snapshot restore directly via VPI extension!
        let snap_c = CString::new("cycle2").unwrap();
        assert_eq!(unsafe { forkline_vpi_snapshot_restore(snap_c.as_ptr()) }, 0);
        unsafe { vpi_get_value(h_cnt, &mut out_val) };
        assert_eq!(unsafe { out_val.value.integer }, 2);

        // 5. Bounded-memory stress test: 5,000 repeated string/vector reads must stay O(1)!
        let mut bin_val = SVpiValue {
            format: VPI_BIN_STR_VAL,
            value: VpiValueUnion {
                str_val: ptr::null_mut(),
            },
        };
        let mut vec_val = SVpiValue {
            format: VPI_VECTOR_VAL,
            value: VpiValueUnion {
                vector: ptr::null_mut(),
            },
        };
        let ring_iters = if cfg!(miri) {
            VALUE_RING_CAP * 2 + 4
        } else {
            5_000
        };
        for _ in 0..ring_iters {
            unsafe {
                let p_name = vpi_get_str(VPI_FULL_NAME, h_cnt);
                vpi_get_value(h_cnt, &mut bin_val);
                vpi_get_value(h_cnt, &mut vec_val);
                assert!(!p_name.is_null() && !CStr::from_ptr(p_name).to_bytes().is_empty());
                assert!(!bin_val.value.str_val.is_null());
                let _ = CStr::from_ptr(bin_val.value.str_val);
                assert!(!vec_val.value.vector.is_null());
                let _ = (*vec_val.value.vector).aval;
            }
        }
        {
            let guard = lock_rt();
            let rt = guard.as_ref().unwrap();
            assert!(
                rt.val_str_ring.len() <= VALUE_RING_CAP,
                "val_str_ring leaked: {}",
                rt.val_str_ring.len()
            );
            assert!(
                rt.val_vec_ring.len() <= VALUE_RING_CAP,
                "val_vec_ring leaked: {}",
                rt.val_vec_ring.len()
            );
            assert!(
                rt.static_str_intern.len() <= 16,
                "static_str_intern failed to deduplicate: {}",
                rt.static_str_intern.len()
            );
        }

        let _ = std::fs::remove_file(&tmp);
    }

    #[test]
    fn vpi_opts_wide_vector_slot_step_fault_xguard_and_cov() {
        let _guard = TEST_LOCK.lock().unwrap_or_else(|p| p.into_inner());
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity wide_dut is
  generic (
    G_WIDTH : integer := 128
  );
  port (
    i_clk : in  std_logic;
    i_en  : in  std_logic;
    i_d   : in  std_logic_vector(G_WIDTH - 1 downto 0);
    o_q   : out std_logic_vector(G_WIDTH - 1 downto 0)
  );
end entity wide_dut;

architecture rtl of wide_dut is
  type t_fsm is (ST_WAIT_VSYNC, ST_ACTIVE);
  signal r_q   : std_logic_vector(G_WIDTH - 1 downto 0) := (others => '0');
  signal r_fsm : t_fsm := ST_WAIT_VSYNC;
  signal r_int : integer := 7;
begin
  o_q <= r_q;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_en = '1' then
        r_q <= i_d;
      end if;
    end if;
  end process;
end architecture rtl;
"#;
        let tmp = std::env::temp_dir().join("forkline_vpi_wide_test.vhd");
        std::fs::write(&tmp, src).unwrap();

        let top_c = CString::new("wide_dut").unwrap();
        let path_c = CString::new(tmp.to_string_lossy().as_ref()).unwrap();
        let gen_c = CString::new("G_WIDTH=96").unwrap();
        assert_eq!(
            unsafe { forkline_vpi_load_opts(top_c.as_ptr(), path_c.as_ptr(), gen_c.as_ptr(), 1) },
            0
        );

        let root = unsafe { vpi_handle(VPI_MODULE, ptr::null_mut()) };
        let h_clk = unsafe { vpi_handle_by_name(CString::new("i_clk").unwrap().as_ptr(), root) };
        let h_en = unsafe { vpi_handle_by_name(CString::new("i_en").unwrap().as_ptr(), root) };
        let h_d = unsafe { vpi_handle_by_name(CString::new("i_d").unwrap().as_ptr(), root) };
        let h_q = unsafe { vpi_handle_by_name(CString::new("o_q").unwrap().as_ptr(), root) };
        let h_rq = unsafe { vpi_handle_by_name(CString::new("r_q").unwrap().as_ptr(), root) };
        let h_rint = unsafe { vpi_handle_by_name(CString::new("r_int").unwrap().as_ptr(), root) };

        assert_eq!(unsafe { forkline_vpi_sig_kind(h_clk) }, FL_KIND_LOGIC);
        assert_eq!(unsafe { forkline_vpi_sig_kind(h_q) }, FL_KIND_LOGIC_ARRAY);
        assert_eq!(unsafe { vpi_get(VPI_SIZE, h_q) }, 96);

        let (mut l, mut r, mut d) = (0, 0, 0);
        assert_eq!(
            unsafe { forkline_vpi_sig_range(h_q, &mut l, &mut r, &mut d) },
            0
        );
        assert_eq!((l, r, d), (95, 0, -1));

        // SEC-4: VPI_VECTOR_VAL on non-logic (integer) signal must be rejected cleanly
        let mut small_word = [SVpiVecval { aval: 1, bval: 0 }];
        let mut v_bad_vec = SVpiValue {
            format: VPI_VECTOR_VAL,
            value: VpiValueUnion {
                vector: small_word.as_mut_ptr(),
            },
        };
        unsafe { vpi_put_value(h_rint, &mut v_bad_vec, ptr::null_mut(), VPI_NO_DELAY) };
        assert!(!forkline_vpi_last_error().is_null());

        // Check xguard before driving inputs (i_d is initialized to 'U', enum r_fsm must NOT trigger!)
        let xg_ptr = unsafe { forkline_vpi_xguard_json(CString::new("i_d").unwrap().as_ptr()) };
        let xg_str = unsafe { CStr::from_ptr(xg_ptr) }.to_str().unwrap();
        assert!(xg_str.contains("i_d"), "expected i_d in xguard: {xg_str}");
        let xg_all_ptr = unsafe { forkline_vpi_xguard_json(ptr::null()) };
        let xg_all = unsafe { CStr::from_ptr(xg_all_ptr) }.to_str().unwrap();
        assert!(
            !xg_all.contains("r_fsm"),
            "enum ST_WAIT_VSYNC must not trigger xguard: {xg_all}"
        );

        // Drive 96-bit wide vector via VPI_VECTOR_VAL (3 x 32-bit words)
        let mut words = [
            SVpiVecval { aval: 0xDEAD_BEEF, bval: 0 },
            SVpiVecval { aval: 0xCAFE_BABE, bval: 0 },
            SVpiVecval { aval: 0x1234_5678, bval: 0 },
        ];
        let mut v_wide = SVpiValue {
            format: VPI_VECTOR_VAL,
            value: VpiValueUnion {
                vector: words.as_mut_ptr(),
            },
        };
        let one_c = CString::new("1").unwrap();
        let zero_c = CString::new("0").unwrap();
        let mut v_one = SVpiValue {
            format: VPI_BIN_STR_VAL,
            value: VpiValueUnion { str_val: one_c.as_ptr() as *mut c_char },
        };
        let mut v_zero = SVpiValue {
            format: VPI_BIN_STR_VAL,
            value: VpiValueUnion { str_val: zero_c.as_ptr() as *mut c_char },
        };

        unsafe {
            vpi_put_value(h_en, &mut v_one, ptr::null_mut(), VPI_NO_DELAY);
            vpi_put_value(h_d, &mut v_wide, ptr::null_mut(), VPI_NO_DELAY);
            vpi_put_value(h_clk, &mut v_zero, ptr::null_mut(), VPI_NO_DELAY);
        }
        let mut changed = [0usize; 16];
        assert!(
            unsafe { forkline_vpi_step_slot(5_000_000, changed.as_mut_ptr(), changed.len()) } >= 0
        );

        unsafe { vpi_put_value(h_clk, &mut v_one, ptr::null_mut(), VPI_NO_DELAY) };
        let n_ch = unsafe { forkline_vpi_settle_deltas(changed.as_mut_ptr(), changed.len()) };
        assert!(n_ch > 0);
        assert!(changed[..n_ch as usize].contains(&handle_to_id(h_q)));

        let mut read_vec = SVpiValue {
            format: VPI_VECTOR_VAL,
            value: VpiValueUnion { vector: ptr::null_mut() },
        };
        unsafe {
            vpi_get_value(h_q, &mut read_vec);
            let vp = read_vec.value.vector;
            assert!(!vp.is_null());
            assert_eq!((*vp.add(0)).aval, 0xDEAD_BEEF);
            assert_eq!((*vp.add(1)).aval, 0xCAFE_BABE);
            assert_eq!((*vp.add(2)).aval, 0x1234_5678);
        }

        // Wide (>64-bit) VPI_HEX_STR_VAL and VPI_OCT_STR_VAL read + nibble-by-nibble write with X/Z!
        let mut read_hex = SVpiValue {
            format: VPI_HEX_STR_VAL,
            value: VpiValueUnion { str_val: ptr::null_mut() },
        };
        unsafe {
            vpi_get_value(h_q, &mut read_hex);
            let hex_s = CStr::from_ptr(read_hex.value.str_val).to_str().unwrap();
            assert_eq!(hex_s, "12345678CAFEBABEDEADBEEF");
        }
        let hex_xz_c = CString::new("XZ00_CAFE_BABE_DEAD_BEEF_1234").unwrap();
        let mut put_hex = SVpiValue {
            format: VPI_HEX_STR_VAL,
            value: VpiValueUnion { str_val: hex_xz_c.as_ptr() as *mut c_char },
        };
        unsafe {
            vpi_put_value(h_rq, &mut put_hex, ptr::null_mut(), VPI_NO_DELAY);
            forkline_vpi_settle_deltas(changed.as_mut_ptr(), changed.len());
            vpi_get_value(h_q, &mut read_hex);
            let hex_s2 = CStr::from_ptr(read_hex.value.str_val).to_str().unwrap();
            assert_eq!(hex_s2, "XZ00CAFEBABEDEADBEEF1234");
            let mut read_oct = SVpiValue {
                format: VPI_OCT_STR_VAL,
                value: VpiValueUnion { str_val: ptr::null_mut() },
            };
            vpi_get_value(h_q, &mut read_oct);
            let oct_s = CStr::from_ptr(read_oct.value.str_val).to_str().unwrap();
            assert_eq!(oct_s.len(), 32);
            assert!(oct_s.starts_with("XX"));
        }

        // Restore clean 96-bit word and inject SEU bit flip on r_q bit 0
        unsafe {
            vpi_put_value(h_rq, &mut v_wide, ptr::null_mut(), VPI_NO_DELAY);
            forkline_vpi_settle_deltas(changed.as_mut_ptr(), changed.len());
            assert_eq!(forkline_vpi_inject_bit_flip(h_rq, 0, 0), 0);
            forkline_vpi_settle_deltas(changed.as_mut_ptr(), changed.len());
            vpi_get_value(h_q, &mut read_vec);
            assert_eq!((*read_vec.value.vector).aval, 0xDEAD_BEEE);
        }

        // Live coverage JSON must be populated
        let cov_ptr = forkline_vpi_cov_json();
        assert!(!cov_ptr.is_null());
        let cov_str = unsafe { CStr::from_ptr(cov_ptr) }.to_str().unwrap();
        assert!(cov_str.contains("\"statements\""), "cov_json: {cov_str}");

        let _ = std::fs::remove_file(&tmp);
    }

    #[test]
    fn vpi_error_ring_handle_generations_reload_invalidation_and_end_cb() {
        let _guard = TEST_LOCK.lock().unwrap_or_else(|p| p.into_inner());
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity reload_dut is
  port (
    i_a : in  std_logic;
    o_y : out std_logic
  );
end entity reload_dut;

architecture rtl of reload_dut is
begin
  o_y <= not i_a;
end architecture rtl;
"#;
        let tmp = std::env::temp_dir().join("forkline_vpi_reload_test.vhd");
        std::fs::write(&tmp, src).unwrap();
        let top_c = CString::new("reload_dut").unwrap();
        let path_c = CString::new(tmp.to_string_lossy().as_ref()).unwrap();

        // 1. 16-slot error ring: pointer from error #1 remains valid across clear_last_error()
        // and 15 subsequent errors, while vpi_chk_error reports 0 after a clean load!
        assert_ne!(unsafe { forkline_vpi_load(ptr::null(), ptr::null()) }, 0);
        let first_err_ptr = forkline_vpi_last_error();
        assert!(!first_err_ptr.is_null());
        let mut err_info = SVpiErrorInfo {
            state: 0,
            level: 0,
            message: ptr::null_mut(),
            product: ptr::null_mut(),
            code: ptr::null_mut(),
            file: ptr::null_mut(),
            line: 0,
        };
        assert_eq!(unsafe { vpi_chk_error(&mut err_info) }, 3);
        assert_eq!(err_info.message as *const c_char, first_err_ptr);

        assert_eq!(unsafe { forkline_vpi_load(top_c.as_ptr(), path_c.as_ptr()) }, 0);
        assert!(forkline_vpi_last_error().is_null());
        assert_eq!(unsafe { vpi_chk_error(&mut err_info) }, 0);
        assert!(err_info.message.is_null());
        // Previous error string pointer must STILL be valid after clear_last_error()!
        assert_eq!(
            unsafe { CStr::from_ptr(first_err_ptr) }.to_str().unwrap(),
            "top or files_csv pointer is null"
        );
        for _ in 0..(ERROR_RING_CAP - 1) {
            set_last_error("subsequent error");
        }
        assert_eq!(
            unsafe { CStr::from_ptr(first_err_ptr) }.to_str().unwrap(),
            "top or files_csv pointer is null"
        );

        // 2. Iterator & Callback handle slot reuse + generation invalidation
        let root1 = unsafe { vpi_handle(VPI_MODULE, ptr::null_mut()) };
        assert!(!root1.is_null());
        let it1 = unsafe { vpi_iterate(VPI_PORT, root1) };
        assert!(!it1.is_null());
        assert_eq!(unsafe { vpi_release_handle(it1) }, 1);
        // Stale iterator handle must return NULL and fail double-release!
        assert!(unsafe { vpi_scan(it1) }.is_null());
        assert_eq!(unsafe { vpi_release_handle(it1) }, 0);
        let it2 = unsafe { vpi_iterate(VPI_PORT, root1) };
        assert!(!it2.is_null());
        assert_ne!(it1, it2, "reused slot must carry incremented generation tag");
        while !unsafe { vpi_scan(it2) }.is_null() {}
        // Exhausting vpi_scan auto-releases iterator per IEEE 1364
        assert_eq!(unsafe { vpi_release_handle(it2) }, 0);

        // 3. Reload counter: handles from design #1 must NEVER alias design #2!
        assert_eq!(unsafe { forkline_vpi_load(top_c.as_ptr(), path_c.as_ptr()) }, 0);
        assert!(unsafe { vpi_get_str(VPI_NAME, root1) }.is_null());
        let root2 = unsafe { vpi_handle(VPI_MODULE, ptr::null_mut()) };
        assert!(!root2.is_null());
        assert_ne!(root1, root2);

        // 4. CB_END_OF_SIMULATION fires cleanly when VPI_FINISH stops simulation
        END_HITS.store(0, Ordering::SeqCst);
        let mut end_cb = SCbData {
            reason: CB_END_OF_SIMULATION,
            cb_rtn: Some(on_end),
            obj: ptr::null_mut(),
            time: ptr::null_mut(),
            value: ptr::null_mut(),
            index: 0,
            user_data: ptr::null_mut(),
        };
        let mut delay_t = SVpiTime {
            type_: VPI_SIM_TIME,
            high: 0,
            low: 1_000_000,
            real: 0.0,
        };
        let mut fin_cb = SCbData {
            reason: CB_AFTER_DELAY,
            cb_rtn: Some(on_finish_delay),
            obj: ptr::null_mut(),
            time: &mut delay_t,
            value: ptr::null_mut(),
            index: 0,
            user_data: ptr::null_mut(),
        };
        unsafe {
            assert!(!vpi_register_cb(&mut end_cb).is_null());
            assert!(!vpi_register_cb(&mut fin_cb).is_null());
        }
        assert_eq!(forkline_vpi_step_until(10_000_000), 0);
        assert_eq!(forkline_vpi_is_stopped(), 1);
        assert_eq!(END_HITS.load(Ordering::SeqCst), 1);

        let _ = std::fs::remove_file(&tmp);
    }

    /// M18 FFI safety stress test: exercises every exported `extern "C"` VPI/GPI entry point
    /// with NULL pointers, bogus/dangling handles (`0`, `0xDEADBEEF`, `usize::MAX`), invalid UTF-8
    /// C strings, null union inner pointers, and invalid format/reason/control codes.
    #[test]
    fn vpi_ffi_adversarial_null_dangling_handles_and_invalid_utf8_never_crash() {
        let _guard = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let bad_utf8: [u8; 4] = [0xFF, 0xFE, 0x80, 0x00];
        let bad_cstr = bad_utf8.as_ptr() as *const c_char;
        let empty_cstr = CString::new("").unwrap();
        let bogus_handles: [VpiHandle; 4] = [
            ptr::null_mut(),
            id_to_handle(1usize),
            id_to_handle(0xDEAD_BEEFusize),
            id_to_handle(usize::MAX),
        ];

        unsafe {
            // Null / invalid UTF-8 loads must fail cleanly with non-zero error code
            assert_ne!(forkline_vpi_load(ptr::null(), ptr::null()), 0);
            assert_ne!(forkline_vpi_load(bad_cstr, bad_cstr), 0);
            assert_ne!(forkline_vpi_load(empty_cstr.as_ptr(), empty_cstr.as_ptr()), 0);
            assert_ne!(
                forkline_vpi_load_opts(ptr::null(), ptr::null(), ptr::null(), 0),
                0
            );
            assert!(!forkline_vpi_last_error().is_null());

            // Null pointers on metadata / stepping / callback / snapshot entry points
            assert!(matches!(
                forkline_vpi_next_event_fs(ptr::null_mut()),
                -1..=1
            ));
            assert_ne!(forkline_vpi_snapshot_save(ptr::null()), 0);
            assert_ne!(forkline_vpi_snapshot_save(bad_cstr), 0);
            assert_ne!(forkline_vpi_snapshot_restore(ptr::null()), 0);
            assert_ne!(forkline_vpi_snapshot_restore(bad_cstr), 0);
            assert_ne!(forkline_vpi_snapshot_drop(ptr::null()), 0);
            assert_ne!(forkline_vpi_snapshot_drop(bad_cstr), 0);
            assert!(vpi_handle_by_name(ptr::null(), ptr::null_mut()).is_null());
            assert!(vpi_handle_by_name(bad_cstr, ptr::null_mut()).is_null());
            vpi_get_time(ptr::null_mut(), ptr::null_mut());
            assert!(vpi_register_cb(ptr::null_mut()).is_null());
            assert_eq!(vpi_get_vlog_info(ptr::null_mut()), 0);

            // Bogus / dangling handles across every handle-taking entry point
            for &h in &bogus_handles {
                let _ = vpi_get(VPI_TYPE, h);
                let _ = vpi_get(-999, h);
                let _ = vpi_get_str(VPI_NAME, h);
                let _ = vpi_get_str(-999, h);
                let _ = vpi_iterate(VPI_NET, h);
                let _ = vpi_iterate(-999, h);
                let _ = vpi_scan(h);
                let _ = vpi_handle(VPI_NET, h);
                let _ = vpi_handle_by_index(h, -1);
                let _ = vpi_handle_by_index(h, i32::MAX);
                let _ = vpi_remove_cb(h);
                let _ = vpi_release_handle(h);
                let _ = vpi_free_object(h);
                let _ = forkline_vpi_sig_kind(h);
                let _ = forkline_vpi_sig_range(h, ptr::null_mut(), ptr::null_mut(), ptr::null_mut());
                let _ = forkline_vpi_inject_bit_flip(h, u32::MAX, 0);
                let _ = forkline_vpi_inject_bit_flip(h, 999_999, 1);

                // vpi_get_value / vpi_put_value with null value_p and null inner union pointers
                vpi_get_value(h, ptr::null_mut());
                let _ = vpi_put_value(h, ptr::null_mut(), ptr::null_mut(), VPI_NO_DELAY);
                for fmt in [
                    VPI_BIN_STR_VAL,
                    VPI_HEX_STR_VAL,
                    VPI_OCT_STR_VAL,
                    VPI_STRING_VAL,
                    VPI_VECTOR_VAL,
                    VPI_INT_VAL,
                    -1,
                    9999,
                ] {
                    let mut v = SVpiValue {
                        format: fmt,
                        value: VpiValueUnion {
                            str_val: ptr::null_mut(),
                        },
                    };
                    vpi_get_value(h, &mut v);
                    let _ = vpi_put_value(h, &mut v, ptr::null_mut(), VPI_NO_DELAY);
                    let _ = vpi_put_value(h, &mut v, ptr::null_mut(), VPI_FORCE_FLAG);
                    let _ = vpi_put_value(h, &mut v, ptr::null_mut(), VPI_RELEASE_FLAG);
                }
            }

            // Invalid UTF-8 & null filter on xguard, invalid control ops
            let _ = forkline_vpi_xguard_json(ptr::null());
            let _ = forkline_vpi_xguard_json(bad_cstr);
            let _ = vpi_control(-999);
            let _ = forkline_vpi_settle_deltas(ptr::null_mut(), 0);
            let _ = forkline_vpi_step_slot(0, ptr::null_mut(), 0);
        }
    }

    #[test]
    fn vpi_real_signal_and_record_xguard_without_false_positives() {
        let _guard = TEST_LOCK.lock().unwrap_or_else(|p| p.into_inner());
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity rec_real_dut is
  port (
    i_clk  : in  std_logic;
    i_vld  : in  std_logic;
    o_real : out real
  );
end entity rec_real_dut;

architecture rtl of rec_real_dut is
  type t_fsm is (ST_WAIT_VSYNC, ST_RUN);
  type t_status is record
    valid : std_logic;
    count : natural;
    state : t_fsm;
  end record;
  signal r_stat : t_status := (valid => 'U', count => 0, state => ST_WAIT_VSYNC);
  signal r_real : real := 1.25;
begin
  o_real <= r_real;
  process (i_clk)
  begin
    if rising_edge(i_clk) then
      r_stat.valid <= i_vld;
      r_stat.count <= 0;
      r_stat.state <= ST_WAIT_VSYNC;
    end if;
  end process;
end architecture rtl;
"#;
        let tmp = std::env::temp_dir().join("forkline_vpi_rec_real_test.vhd");
        std::fs::write(&tmp, src).unwrap();

        let top_c = CString::new("rec_real_dut").unwrap();
        let path_c = CString::new(tmp.to_string_lossy().as_ref()).unwrap();
        assert_eq!(unsafe { forkline_vpi_load(top_c.as_ptr(), path_c.as_ptr()) }, 0);

        let h_clk = unsafe {
            vpi_handle_by_name(CString::new("rec_real_dut.i_clk").unwrap().as_ptr(), ptr::null_mut())
        };
        let h_vld = unsafe {
            vpi_handle_by_name(CString::new("rec_real_dut.i_vld").unwrap().as_ptr(), ptr::null_mut())
        };
        let h_real = unsafe {
            vpi_handle_by_name(
                CString::new("rec_real_dut.r_real").unwrap().as_ptr(),
                ptr::null_mut(),
            )
        };
        assert!(!h_real.is_null());
        assert_eq!(unsafe { forkline_vpi_sig_kind(h_real) }, FL_KIND_REAL);

        // Before clock edge, `r_stat.valid` is `'U'` inside the record — xguard MUST catch `r_stat`!
        let xg0 = unsafe { CStr::from_ptr(forkline_vpi_xguard_json(ptr::null())) }
            .to_str()
            .unwrap()
            .to_owned();
        assert!(
            xg0.contains("r_stat"),
            "expected record with valid='U' in xguard: {xg0}"
        );

        // Drive inputs cleanly and clock once so `r_stat` becomes `('0', 0, ST_WAIT_VSYNC)`
        let zero_c = CString::new("0").unwrap();
        let one_c = CString::new("1").unwrap();
        let mut v_zero = SVpiValue {
            format: VPI_BIN_STR_VAL,
            value: VpiValueUnion {
                str_val: zero_c.as_ptr() as *mut c_char,
            },
        };
        let mut v_one = SVpiValue {
            format: VPI_BIN_STR_VAL,
            value: VpiValueUnion {
                str_val: one_c.as_ptr() as *mut c_char,
            },
        };
        let mut changed = [0usize; 8];
        unsafe {
            vpi_put_value(h_vld, &mut v_zero, ptr::null_mut(), VPI_NO_DELAY);
            vpi_put_value(h_clk, &mut v_zero, ptr::null_mut(), VPI_NO_DELAY);
            let _ = forkline_vpi_settle_deltas(changed.as_mut_ptr(), changed.len());
            vpi_put_value(h_clk, &mut v_one, ptr::null_mut(), VPI_NO_DELAY);
            let _ = forkline_vpi_settle_deltas(changed.as_mut_ptr(), changed.len());
        }

        // Now `r_stat` has `count=0` (zero bytes!) and `state=ST_WAIT_VSYNC` (variant 0 + 'W' in name):
        // xguard MUST report `[]` (no false positive on zero scalar/enum bytes inside records)!
        let xg1 = unsafe { CStr::from_ptr(forkline_vpi_xguard_json(ptr::null())) }
            .to_str()
            .unwrap()
            .to_owned();
        assert_eq!(xg1, "[]", "expected clean xguard after settling record: {xg1}");

        // Round-trip `real` signal via `VPI_REAL_VAL`, `VPI_STRING_VAL`, and `VPI_DEC_STR_VAL`
        let mut v_real = SVpiValue {
            format: VPI_REAL_VAL,
            value: VpiValueUnion { real: -6.5 },
        };
        unsafe {
            vpi_put_value(h_real, &mut v_real, ptr::null_mut(), VPI_NO_DELAY);
            let _ = forkline_vpi_settle_deltas(changed.as_mut_ptr(), changed.len());
        }
        let mut rd_real = SVpiValue {
            format: VPI_REAL_VAL,
            value: VpiValueUnion { real: 0.0 },
        };
        unsafe { vpi_get_value(h_real, &mut rd_real) };
        assert!((unsafe { rd_real.value.real } - (-6.5)).abs() < 1e-12);

        let str_real_c = CString::new("3.75").unwrap();
        let mut put_str_real = SVpiValue {
            format: VPI_STRING_VAL,
            value: VpiValueUnion {
                str_val: str_real_c.as_ptr() as *mut c_char,
            },
        };
        let mut rd_dec = SVpiValue {
            format: VPI_DEC_STR_VAL,
            value: VpiValueUnion {
                str_val: ptr::null_mut(),
            },
        };
        unsafe {
            vpi_put_value(h_real, &mut put_str_real, ptr::null_mut(), VPI_NO_DELAY);
            let _ = forkline_vpi_settle_deltas(changed.as_mut_ptr(), changed.len());
            vpi_get_value(h_real, &mut rd_dec);
            let dec_s = CStr::from_ptr(rd_dec.value.str_val).to_str().unwrap();
            assert_eq!(dec_s, "3.75");
        }
        let _ = std::fs::remove_file(&tmp);
    }
}
