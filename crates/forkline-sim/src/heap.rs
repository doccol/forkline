//! Pointer-free, CoW-cloneable VHDL-2008 runtime arenas for `access` pointers,
//! `protected` objects (`shared variable`), and `file` / `std.textio` handles.
//!
//! Because all handles are dense integer indices (`u32`) rather than raw heap
//! pointers, `SimState::clone()` snapshots even VUnit / `tbf` testbenches safely.

use std::fs;
use std::io::Write;
use std::path::PathBuf;

use forkline_base::{FastHashMap as HashMap, Symbol};

use crate::value::SimVal;

/// 1-based access handle (`0` = VHDL `null`).
pub type AccessId = u32;
/// 0-based protected object handle.
pub type ProtObjId = u32;

/// Default maximum live `access` heap allocations before failing loudly (DoS/OOM guard).
pub const DEFAULT_MAX_HEAP_CELLS: usize = 1_000_000;
/// Run mark-and-sweep GC once this many live access cells exist (NVC access9).
pub const ACCESS_GC_THRESHOLD: usize = 2_048;

/// Cloneable heap arena for VHDL `access` types (`new`, `.all`, `deallocate`).
#[derive(Clone, Debug)]
pub struct AccessHeap {
    /// Slot `id - 1` holds `Some(val)` while live, `None` after `deallocate`.
    slots: Vec<Option<SimVal>>,
    free_list: Vec<u32>,
    /// Maximum number of live heap cells allowed before `try_alloc` returns `None`.
    pub max_cells: usize,
    /// Next live-count watermark at which to run GC. Doubles after a fruitless
    /// collection so a fully-reachable graph (NVC access10) is not rescanned
    /// every `ACCESS_GC_THRESHOLD` allocations.
    next_gc_at: usize,
    /// Test/stress hook: collect on every allocation (`FORKLINE_ACCESS_GC_STRESS=1` or set directly).
    pub gc_always: bool,
    /// Number of collections run (diagnostics / tests).
    pub gc_runs: u64,
}

impl Default for AccessHeap {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            free_list: Vec::new(),
            max_cells: DEFAULT_MAX_HEAP_CELLS,
            next_gc_at: ACCESS_GC_THRESHOLD,
            gc_runs: 0,
            gc_always: std::env::var_os("FORKLINE_ACCESS_GC_STRESS").is_some(),
        }
    }
}

impl AccessHeap {
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocate a new heap cell, returning `None` if `max_cells` live cells would be exceeded.
    pub fn try_alloc(&mut self, val: SimVal) -> Option<AccessId> {
        let live = self.slots.len().saturating_sub(self.free_list.len());
        if live >= self.max_cells {
            return None;
        }
        Some(self.alloc(val))
    }

    /// Allocate a new heap cell and return its 1-based handle (`!= 0`).
    pub fn alloc(&mut self, val: SimVal) -> AccessId {
        if let Some(slot_idx) = self.free_list.pop() {
            self.slots[slot_idx as usize] = Some(val);
            slot_idx + 1
        } else {
            let slot_idx = self.slots.len() as u32;
            self.slots.push(Some(val));
            slot_idx + 1
        }
    }

    pub fn get(&self, id: AccessId) -> Option<&SimVal> {
        if id == 0 {
            return None;
        }
        self.slots.get((id - 1) as usize)?.as_ref()
    }

    pub fn get_mut(&mut self, id: AccessId) -> Option<&mut SimVal> {
        if id == 0 {
            return None;
        }
        self.slots.get_mut((id - 1) as usize)?.as_mut()
    }

    pub fn deallocate(&mut self, id: AccessId) {
        if id == 0 {
            return;
        }
        let idx = (id - 1) as usize;
        if idx < self.slots.len() && self.slots[idx].is_some() {
            self.slots[idx] = None;
            self.free_list.push(idx as u32);
        }
    }

    pub fn live_count(&self) -> usize {
        self.slots.iter().filter(|s| s.is_some()).count()
    }

    /// O(1) live cell count (`slots.len() - free_list.len()`).
    pub fn live_len(&self) -> usize {
        self.slots.len().saturating_sub(self.free_list.len())
    }

    /// Whether a mark-and-sweep pass is due (watermark or hard cap).
    pub fn should_gc(&self) -> bool {
        let live = self.live_len();
        self.gc_always || live >= self.max_cells || live >= self.next_gc_at
    }

    /// Mark-and-sweep: keep cells reachable from `roots` (and pointers stored in those cells).
    /// Returns the number of cells collected.
    pub fn gc(&mut self, roots: impl IntoIterator<Item = AccessId>) -> usize {
        if self.slots.is_empty() {
            return 0;
        }
        self.gc_runs += 1;
        let mut marked = vec![false; self.slots.len()];
        let mut stack: Vec<AccessId> = roots.into_iter().filter(|&id| id != 0).collect();
        while let Some(id) = stack.pop() {
            let idx = (id - 1) as usize;
            if idx >= marked.len() || marked[idx] {
                continue;
            }
            let Some(val) = self.slots[idx].as_ref() else {
                continue;
            };
            marked[idx] = true;
            val.for_each_access_id(&mut |child| stack.push(child));
        }
        let mut n = 0usize;
        for (i, slot) in self.slots.iter_mut().enumerate() {
            if slot.is_some() && !marked[i] {
                *slot = None;
                self.free_list.push(i as u32);
                n += 1;
            }
        }
        let live = self.live_len();
        if n == 0 {
            let doubled = live.saturating_mul(2);
            self.next_gc_at = if doubled > live {
                doubled.min(self.max_cells)
            } else {
                live.saturating_add(ACCESS_GC_THRESHOLD).min(self.max_cells)
            };
        } else {
            self.next_gc_at = ACCESS_GC_THRESHOLD;
        }
        n
    }
}

/// Live instance of a VHDL-2008 `protected` type body.
#[derive(Clone, Debug)]
pub struct ProtectedObj {
    pub type_name: Symbol,
    pub file_idx: usize,
    /// Package instance this object was created for (`int_counter.var`), so
    /// methods see that instance's generics and operator formals.
    pub pkg_inst: Option<Symbol>,
    pub fields: HashMap<Symbol, SimVal>,
    /// VM field cache indexed by the compiled program's `prot_fields` pool index:
    /// (value, field symbol, dirty). `VmVal::Null` = not cached. Written back into
    /// `fields` by `bytecode::flush_prot_vm_fields` before the interpreter touches them.
    pub vm_fields: Vec<(crate::bytecode::VmVal, Symbol, bool)>,
}

/// Cloneable arena of `protected` type instances + named `shared variable` bindings.
#[derive(Clone, Debug, Default)]
pub struct ProtectedStore {
    pub objs: Vec<Option<ProtectedObj>>,
    free_list: Vec<u32>,
    /// Global/package/architecture shared variable bindings (`var_sym -> ProtObjId`).
    pub shared_vars: HashMap<Symbol, ProtObjId>,
    /// Package-instance shared variables: `(declaring_scope, pkg_inst, var) -> obj`.
    pub inst_shared_vars: HashMap<(Option<forkline_elab::InstId>, Symbol, Symbol), ProtObjId>,
}

impl ProtectedStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn alloc(&mut self, type_name: Symbol, file_idx: usize, fields: HashMap<Symbol, SimVal>) -> ProtObjId {
        self.alloc_in_pkg(type_name, file_idx, None, fields)
    }

    pub fn alloc_in_pkg(
        &mut self,
        type_name: Symbol,
        file_idx: usize,
        pkg_inst: Option<Symbol>,
        fields: HashMap<Symbol, SimVal>,
    ) -> ProtObjId {
        let obj = ProtectedObj {
            type_name,
            file_idx,
            pkg_inst,
            fields,
            vm_fields: Vec::new(),
        };
        if let Some(id) = self.free_list.pop() {
            self.objs[id as usize] = Some(obj);
            return id;
        }
        let id = self.objs.len() as u32;
        self.objs.push(Some(obj));
        id
    }

    pub fn get(&self, id: ProtObjId) -> Option<&ProtectedObj> {
        self.objs.get(id as usize)?.as_ref()
    }

    pub fn get_mut(&mut self, id: ProtObjId) -> Option<&mut ProtectedObj> {
        self.objs.get_mut(id as usize)?.as_mut()
    }

    pub fn free(&mut self, id: ProtObjId) {
        let Some(slot) = self.objs.get_mut(id as usize) else {
            return;
        };
        let Some(obj) = slot.take() else {
            return;
        };
        self.free_list.push(id);
        for val in obj.fields.into_values() {
            self.free_nested_val(&val);
        }
    }

    fn free_nested_val(&mut self, val: &SimVal) {
        match val {
            SimVal::Protected(child) => self.free(*child),
            SimVal::Array { elems, .. } => {
                for e in elems {
                    self.free_nested_val(e);
                }
            }
            SimVal::Record(fields) => {
                for (_, f) in fields {
                    self.free_nested_val(f);
                }
            }
            _ => {}
        }
    }

    pub fn live_count(&self) -> usize {
        self.objs.iter().filter(|o| o.is_some()).count()
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum FileMode {
    Read,
    Write,
    Append,
}

const WRITE_FLUSH_THRESHOLD: usize = 65_536;

#[derive(Clone, Debug)]
pub struct FileHandle {
    pub path: PathBuf,
    pub mode: FileMode,
    pub is_open: bool,
    pub read_lines: Vec<String>,
    pub lines_loaded: bool,
    pub read_pos: usize,
    pub raw_bytes: Vec<u8>,
    pub raw_pos: usize,
    pub typed_pos: usize,
    pub write_buf: Vec<u8>,
}

/// Cloneable VHDL `file` / `std.textio` handle table.
#[derive(Clone, Default)]
pub struct FileTable {
    pub files: HashMap<Symbol, FileHandle>,
    pub typed_records: HashMap<PathBuf, Vec<SimVal>>,
    pub path_confine: Option<crate::state::PathConfineFn>,
}

impl std::fmt::Debug for FileTable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FileTable")
            .field("files", &self.files)
            .field("has_path_confine", &self.path_confine.is_some())
            .finish()
    }
}

impl FileTable {
    pub fn new() -> Self {
        Self::default()
    }

    /// Open a VHDL file, enforcing `path_confine` first if installed.
    /// Returns `Err(reason)` if `path_confine` rejected `path` (without touching host disk),
    /// or `Ok(status)` (`0` = `open_ok`, `2` = `name_error`).
    pub fn open_checked(&mut self, sym: Symbol, path: &str, mode: FileMode) -> Result<u32, String> {
        let must_exist = matches!(mode, FileMode::Read);
        let pb = if let Some(ref confine) = self.path_confine {
            confine(path, must_exist)?
        } else {
            PathBuf::from(path)
        };
        Ok(self.open_resolved(sym, pb, mode))
    }

    /// Open a VHDL file (`read_mode` / `write_mode` / `append_mode`).
    /// Returns VHDL `file_open_status` ordinal: `0` = `open_ok`, `1` = `status_error`, `2` = `name_error`.
    pub fn open(&mut self, sym: Symbol, path: &str, mode: FileMode) -> u32 {
        self.open_checked(sym, path, mode).unwrap_or(2)
    }

    fn open_resolved(&mut self, sym: Symbol, pb: PathBuf, mode: FileMode) -> u32 {
        match mode {
            FileMode::Read => {
                // Ensure any buffered writes to the same path are flushed before reading.
                for h in self.files.values_mut() {
                    if h.path == pb && matches!(h.mode, FileMode::Write | FileMode::Append) && !h.write_buf.is_empty() {
                        Self::flush_handle(h);
                    }
                }
                let Ok(raw_bytes) = fs::read(&pb) else {
                    return 2; // name_error
                };
                self.files.insert(
                    sym,
                    FileHandle {
                        path: pb,
                        mode,
                        is_open: true,
                        read_lines: Vec::new(),
                        lines_loaded: false,
                        read_pos: 0,
                        raw_bytes,
                        raw_pos: 0,
                        typed_pos: 0,
                        write_buf: Vec::new(),
                    },
                );
                0
            }
            FileMode::Write | FileMode::Append => {
                if let Some(parent) = pb.parent()
                    && !parent.as_os_str().is_empty() {
                        let _ = fs::create_dir_all(parent);
                    }
                if mode == FileMode::Write {
                    if fs::write(&pb, b"").is_err() {
                        return 2;
                    }
                    self.typed_records.remove(&pb);
                }
                self.files.insert(
                    sym,
                    FileHandle {
                        path: pb,
                        mode,
                        is_open: true,
                        read_lines: Vec::new(),
                        lines_loaded: false,
                        read_pos: 0,
                        raw_bytes: Vec::new(),
                        raw_pos: 0,
                        typed_pos: 0,
                        write_buf: Vec::new(),
                    },
                );
                0
            }
        }
    }

    pub fn close(&mut self, sym: Symbol) {
        if let Some(h) = self.files.get_mut(&sym) {
            if h.is_open && matches!(h.mode, FileMode::Write | FileMode::Append) {
                Self::flush_handle(h);
            }
            h.is_open = false;
        }
    }

    pub fn flush(&mut self, sym: Symbol) {
        if let Some(h) = self.files.get_mut(&sym)
            && h.is_open
            && matches!(h.mode, FileMode::Write | FileMode::Append)
        {
            Self::flush_handle(h);
        }
    }

    pub fn flush_all(&mut self) {
        for h in self.files.values_mut() {
            if h.is_open && matches!(h.mode, FileMode::Write | FileMode::Append) {
                Self::flush_handle(h);
            }
        }
    }

    pub fn endfile(&self, sym: Symbol) -> bool {
        match self.files.get(&sym) {
            Some(h) if h.is_open => {
                if h.lines_loaded {
                    h.read_pos >= h.read_lines.len() && h.raw_pos >= h.raw_bytes.len()
                } else {
                    h.raw_pos >= h.raw_bytes.len()
                }
            }
            _ => true,
        }
    }

    pub fn readline(&mut self, sym: Symbol) -> Option<String> {
        let h = self.files.get_mut(&sym)?;
        if !h.is_open {
            return None;
        }
        if !h.lines_loaded {
            let text = String::from_utf8_lossy(&h.raw_bytes);
            h.read_lines = text
                .lines()
                .map(|l| l.trim_end_matches('\r').to_owned())
                .collect();
            h.lines_loaded = true;
        }
        if h.read_pos >= h.read_lines.len() {
            return None;
        }
        let line = h.read_lines[h.read_pos].clone();
        h.read_pos += 1;
        h.raw_pos = h.raw_bytes.len();
        Some(line)
    }

    pub fn read_byte(&mut self, sym: Symbol) -> Option<u8> {
        let h = self.files.get_mut(&sym)?;
        if !h.is_open || h.raw_pos >= h.raw_bytes.len() {
            return None;
        }
        let b = h.raw_bytes[h.raw_pos];
        h.raw_pos += 1;
        if h.lines_loaded {
            h.read_pos = h.read_lines.len();
        }
        Some(b)
    }

    pub fn writeline(&mut self, sym: Symbol, line: &str) {
        if let Some(h) = self.files.get_mut(&sym) {
            if !h.is_open {
                return;
            }
            h.write_buf.extend_from_slice(line.as_bytes());
            h.write_buf.push(b'\n');
            Self::flush_handle(h);
        }
    }

    pub fn write_bytes(&mut self, sym: Symbol, bytes: &[u8]) {
        if let Some(h) = self.files.get_mut(&sym) {
            if !h.is_open {
                return;
            }
            h.write_buf.extend_from_slice(bytes);
            if h.write_buf.len() >= WRITE_FLUSH_THRESHOLD {
                Self::flush_handle(h);
            }
        }
    }

    pub fn write_typed(&mut self, sym: Symbol, val: SimVal) {
        let Some(path) = self
            .files
            .get(&sym)
            .filter(|h| h.is_open)
            .map(|h| h.path.clone())
        else {
            return;
        };
        self.typed_records.entry(path).or_default().push(val);
        self.write_bytes(sym, &[1u8]);
    }

    pub fn read_typed(&mut self, sym: Symbol) -> Option<SimVal> {
        let h = self.files.get_mut(&sym)?;
        if !h.is_open {
            return None;
        }
        let recs = self.typed_records.get(&h.path)?;
        let v = recs.get(h.typed_pos)?.clone();
        h.typed_pos += 1;
        if h.raw_pos < h.raw_bytes.len() {
            h.raw_pos += 1;
        }
        h.read_pos = h.read_lines.len();
        Some(v)
    }

    fn flush_handle(h: &mut FileHandle) {
        if h.write_buf.is_empty() {
            return;
        }
        let open_res = match h.mode {
            FileMode::Write | FileMode::Append => fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&h.path),
            FileMode::Read => return,
        };
        if let Ok(mut f) = open_res {
            let _ = f.write_all(&h.write_buf);
            let _ = f.flush();
            h.write_buf.clear();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::SimVal;
    use forkline_base::SymbolInterner;

    #[test]
    fn gc_keeps_reachable_graph_and_frees_orphans() {
        let mut h = AccessHeap::new();
        let leaf = h.alloc(SimVal::Int(7));
        let mut interner = SymbolInterner::new();
        let pfield = interner.intern_vhdl("p");
        let rec = h.alloc(SimVal::Record(vec![(pfield, SimVal::Access(leaf))]));
        let orphan = h.alloc(SimVal::Int(99));
        assert_eq!(h.live_len(), 3);
        assert_eq!(h.gc([rec]), 1);
        assert_eq!(h.get(leaf), Some(&SimVal::Int(7)));
        assert!(h.get(rec).is_some());
        assert_eq!(h.get(orphan), None);
        assert_eq!(h.live_len(), 2);
        assert_eq!(h.gc(std::iter::empty()), 2);
        assert_eq!(h.live_len(), 0);
    }

    #[test]
    fn gc_backs_off_when_everything_is_reachable() {
        let mut h = AccessHeap::new();
        let mut interner = SymbolInterner::new();
        let pfield = interner.intern_vhdl("p");
        let mut head = h.alloc(SimVal::Record(vec![(pfield, SimVal::Access(0))]));
        for _ in 0..ACCESS_GC_THRESHOLD {
            let nxt = h.alloc(SimVal::Record(vec![(pfield, SimVal::Access(head))]));
            head = nxt;
        }
        let before = h.live_len();
        assert_eq!(h.gc([head]), 0);
        assert_eq!(h.live_len(), before);
        assert!(!h.should_gc(), "fruitless GC must raise the watermark");
        assert!(h.live_len() < h.max_cells);
    }
}
