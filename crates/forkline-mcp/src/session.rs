//! Compiled-design cache and named copy-on-write simulation sessions.
//!
//! [`SimSession::rewind_to_time`] replaces the active branch with the restored
//! timeline and then advances it to the requested time. Callers that need to
//! keep the previous head should [`SimSession::checkpoint`] first.

use std::collections::{HashMap, VecDeque};
use std::path::PathBuf;
use std::sync::Arc;

use forkline_base::{Sha256, SourceDb, sha256_file};
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::{ConstVal, SemaWorkspace};
use forkline_sim::state::{EventKind, ForceEntry};
use forkline_sim::value::{encode_signal, Logic9};
use forkline_sim::{SimPlan, SimState, SimVal, Simulator};

use crate::path_jail::PathJail;

pub type SessionId = String;

pub const MAX_COMPILED_CACHE: usize = 32;
pub const MAX_CHECKPOINTS_PER_SESSION: usize = 256;
pub const MAX_BRANCHES_PER_SESSION: usize = 256;

/// Configure a `Simulator` created inside an MCP session (quiet mode and `PathJail` confinement).
///
/// NOTE for coordinator integration: wire `Simulator::set_path_confine` right here once
/// `forkline-sim` exposes `set_path_confine`.
pub(crate) fn configure_session_sim(sim: &mut Simulator<'_>, jail: Option<&PathJail>) {
    sim.set_quiet(true);
    if let Some(jail) = jail.cloned() {
        let confine: forkline_sim::PathConfineFn =
            Arc::new(move |raw_path, must_exist| jail.confine(raw_path, must_exist).map_err(|e| e.to_string()));
        sim.set_path_confine(confine);
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct DesignKey {
    pub top: String,
    pub generics: Vec<(String, String)>,
    pub files_hash: String,
}

pub struct CompiledDesign {
    pub db: SourceDb,
    pub design: forkline_elab::ElaboratedDesign,
    pub plan: Arc<SimPlan>,
    pub source_fingerprint: String,
    pub files: Vec<PathBuf>,
}

pub struct BranchHead {
    pub state: SimState,
    pub created_from: Option<String>,
}

pub struct Checkpoint {
    pub name: String,
    pub time_fs: u64,
    pub state: SimState,
    pub note: String,
}

pub struct SimSession {
    pub id: SessionId,
    pub compiled: Arc<CompiledDesign>,
    pub jail: Option<PathJail>,
    pub active_branch: String,
    pub branches: HashMap<String, BranchHead>,
    pub checkpoints: HashMap<String, Checkpoint>,
    pub auto_ring: VecDeque<(u64, SimState)>,
    pub auto_checkpoint_fs: u64, // 0 = off
    pub ring_max: usize,         // default 64
    /// Optional pre-compiled coverage plan & instrumented bytecode for live branch coverage.
    pub cov: Option<(Arc<forkline_sim::CoveragePlan>, Arc<forkline_sim::CompiledProgram>)>,
}

pub struct SessionManager {
    pub compiled_cache: HashMap<DesignKey, Arc<CompiledDesign>>,
    compiled_order: VecDeque<DesignKey>,
    pub sessions: HashMap<SessionId, SimSession>,
    pub max_sessions: usize,
    pub jail: Option<PathJail>,
    next_id: u64,
}

impl SessionManager {
    pub fn new(max_sessions: usize) -> Self {
        Self {
            compiled_cache: HashMap::new(),
            compiled_order: VecDeque::new(),
            sessions: HashMap::new(),
            max_sessions,
            jail: None,
            next_id: 1,
        }
    }

    pub fn with_jail(jail: PathJail, max_sessions: usize) -> Self {
        Self {
            compiled_cache: HashMap::new(),
            compiled_order: VecDeque::new(),
            sessions: HashMap::new(),
            max_sessions,
            jail: Some(jail),
            next_id: 1,
        }
    }

    pub fn compile_or_get(
        &mut self,
        top: &str,
        generics: &[(String, String)],
        files: &[PathBuf],
    ) -> Result<Arc<CompiledDesign>, String> {
        let files_hash = hash_sources(files)?;
        let key = DesignKey {
            top: top.to_owned(),
            generics: generics.to_vec(),
            files_hash: files_hash.clone(),
        };
        if let Some(hit) = self.compiled_cache.get(&key) {
            return Ok(Arc::clone(hit));
        }
        let compiled = Arc::new(compile_design(top, generics, files, files_hash)?);
        while self.compiled_cache.len() >= MAX_COMPILED_CACHE {
            if let Some(evict) = self.compiled_order.pop_front() {
                self.compiled_cache.remove(&evict);
            } else {
                self.compiled_cache.clear();
                break;
            }
        }
        self.compiled_order.push_back(key.clone());
        self.compiled_cache.insert(key, Arc::clone(&compiled));
        Ok(compiled)
    }

    pub fn open_session(
        &mut self,
        compiled: Arc<CompiledDesign>,
        auto_checkpoint_fs: u64,
        provenance: bool,
    ) -> Result<SessionId, String> {
        self.open_session_with_options(compiled, auto_checkpoint_fs, provenance, false)
    }

    pub fn open_session_with_options(
        &mut self,
        compiled: Arc<CompiledDesign>,
        auto_checkpoint_fs: u64,
        provenance: bool,
        coverage: bool,
    ) -> Result<SessionId, String> {
        if self.sessions.len() >= self.max_sessions {
            return Err("max sessions".to_owned());
        }
        let id = format!("s{}", self.next_id);
        self.next_id += 1;
        let mut sim = Simulator::with_plan(&compiled.design, Arc::clone(&compiled.plan));
        configure_session_sim(&mut sim, self.jail.as_ref());
        if provenance {
            sim.enable_provenance();
        }
        let cov = if coverage {
            let plan = sim.enable_coverage(Some(&compiled.db));
            sim.coverage_bytecode()
                .map(|bc| (plan, Arc::clone(bc)))
        } else {
            None
        };
        let state = sim.snapshot();
        let mut branches = HashMap::new();
        branches.insert(
            "main".to_owned(),
            BranchHead {
                state,
                created_from: None,
            },
        );
        self.sessions.insert(
            id.clone(),
            SimSession {
                id: id.clone(),
                compiled,
                jail: self.jail.clone(),
                active_branch: "main".to_owned(),
                branches,
                checkpoints: HashMap::new(),
                auto_ring: VecDeque::new(),
                auto_checkpoint_fs,
                ring_max: 64,
                cov,
            },
        );
        Ok(id)
    }

    pub fn session(&self, id: &str) -> Result<&SimSession, String> {
        self.sessions
            .get(id)
            .ok_or_else(|| format!("unknown session: {id}"))
    }

    pub fn session_mut(&mut self, id: &str) -> Result<&mut SimSession, String> {
        self.sessions
            .get_mut(id)
            .ok_or_else(|| format!("unknown session: {id}"))
    }

    pub fn close_session(&mut self, id: &str) -> Result<(), String> {
        self.sessions
            .remove(id)
            .map(|_| ())
            .ok_or_else(|| format!("unknown session: {id}"))
    }
}

impl SimSession {
    pub fn now_fs(&self) -> u64 {
        self.active_state().now_fs
    }

    pub fn active_state(&self) -> &SimState {
        &self
            .branches
            .get(&self.active_branch)
            .expect("active branch")
            .state
    }

    pub fn run_until(&mut self, stop_fs: u64) -> Result<(), String> {
        let interval = self.auto_checkpoint_fs;
        if interval == 0 {
            self.advance_to(stop_fs);
            return Ok(());
        }
        loop {
            let now = self.now_fs();
            if now >= stop_fs || self.active_state().stopped {
                break;
            }
            let next_mark = now / interval * interval + interval;
            let target = next_mark.min(stop_fs);
            self.advance_to(target);
            if self.now_fs() >= next_mark {
                self.push_auto_ring(self.now_fs());
            }
            if self.active_state().stopped || self.now_fs() >= stop_fs {
                break;
            }
        }
        Ok(())
    }

    pub fn checkpoint(&mut self, name: &str, note: &str) -> Result<(), String> {
        if name.is_empty() {
            return Err("empty checkpoint name".to_owned());
        }
        if !self.checkpoints.contains_key(name)
            && self.checkpoints.len() >= MAX_CHECKPOINTS_PER_SESSION
        {
            return Err(format!(
                "max checkpoints ({MAX_CHECKPOINTS_PER_SESSION}) reached"
            ));
        }
        let state = self.active_state().clone();
        let time_fs = state.now_fs;
        self.checkpoints.insert(
            name.to_owned(),
            Checkpoint {
                name: name.to_owned(),
                time_fs,
                state,
                note: note.to_owned(),
            },
        );
        Ok(())
    }

    pub fn rewind(&mut self, name: &str) -> Result<(), String> {
        let cp = self
            .checkpoints
            .get(name)
            .ok_or_else(|| format!("unknown checkpoint: {name}"))?;
        let state = cp.state.clone();
        self.store_active(state);
        Ok(())
    }

    /// Restore the active branch from the nearest named checkpoint or auto-ring
    /// entry at or before `at_fs` (named checkpoints win ties), then advance
    /// that same active branch to `at_fs`.
    pub fn rewind_to_time(&mut self, at_fs: u64) -> Result<(), String> {
        let mut best_time: Option<u64> = None;
        let mut best_named = false;
        let mut best: Option<SimState> = None;
        for cp in self.checkpoints.values() {
            if cp.time_fs > at_fs {
                continue;
            }
            let take = match best_time {
                None => true,
                Some(t) if cp.time_fs > t => true,
                Some(t) if cp.time_fs == t && !best_named => true,
                _ => false,
            };
            if take {
                best_time = Some(cp.time_fs);
                best_named = true;
                best = Some(cp.state.clone());
            }
        }
        for (t, st) in &self.auto_ring {
            if *t > at_fs {
                continue;
            }
            let take = match best_time {
                None => true,
                Some(bt) if *t > bt => true,
                Some(bt) if *t == bt && !best_named => true,
                _ => false,
            };
            if take {
                best_time = Some(*t);
                best_named = false;
                best = Some(st.clone());
            }
        }
        let Some(state) = best else {
            return Err(format!("no checkpoint at or before {at_fs} fs"));
        };
        self.store_active(state);
        self.run_until(at_fs)
    }

    pub fn branch(&mut self, new_name: &str, from: Option<&str>) -> Result<(), String> {
        if new_name.is_empty() {
            return Err("empty branch name".to_owned());
        }
        if self.branches.contains_key(new_name) {
            return Err(format!("branch exists: {new_name}"));
        }
        if self.branches.len() >= MAX_BRANCHES_PER_SESSION {
            return Err(format!("max branches ({MAX_BRANCHES_PER_SESSION}) reached"));
        }
        let (state, created_from) = if let Some(src) = from {
            let cp = self
                .checkpoints
                .get(src)
                .ok_or_else(|| format!("unknown checkpoint: {src}"))?;
            (cp.state.clone(), Some(src.to_owned()))
        } else {
            (
                self.active_state().clone(),
                Some(self.active_branch.clone()),
            )
        };
        self.branches.insert(
            new_name.to_owned(),
            BranchHead {
                state,
                created_from,
            },
        );
        self.active_branch = new_name.to_owned();
        Ok(())
    }

    pub fn switch_branch(&mut self, name: &str) -> Result<(), String> {
        if !self.branches.contains_key(name) {
            return Err(format!("unknown branch: {name}"));
        }
        self.active_branch = name.to_owned();
        Ok(())
    }

    pub fn read_path(&self, path: &str) -> Result<String, String> {
        let sig = self.resolve_sig(path)?;
        let state = self.active_state().clone();
        let mut sim = Simulator::from_snapshot_with_plan(
            &self.compiled.design,
            Arc::clone(&self.compiled.plan),
            state,
        );
        configure_session_sim(&mut sim, self.jail.as_ref());
        Ok(sim.read_signal_str(sig))
    }

    /// Read a signal at `at_fs` WITHOUT mutating the active branch (true read-only query!).
    pub fn read_path_at(&self, path: &str, at_fs: u64) -> Result<(String, u64), String> {
        let sig = self.resolve_sig(path)?;
        let start = if self.now_fs() <= at_fs {
            self.active_state().clone()
        } else {
            self.nearest_state_at_or_before(at_fs)?
        };
        let mut sim = Simulator::from_snapshot_with_plan(
            &self.compiled.design,
            Arc::clone(&self.compiled.plan),
            start,
        );
        configure_session_sim(&mut sim, self.jail.as_ref());
        if sim.state.now_fs < at_fs {
            sim.run_until(at_fs);
        }
        Ok((sim.read_signal_str(sig), sim.state.now_fs))
    }

    pub fn nearest_state_at_or_before(&self, at_fs: u64) -> Result<SimState, String> {
        let mut best_time: Option<u64> = None;
        let mut best_named = false;
        let mut best: Option<&SimState> = None;
        for cp in self.checkpoints.values() {
            if cp.time_fs > at_fs {
                continue;
            }
            let take = match best_time {
                None => true,
                Some(t) if cp.time_fs > t => true,
                Some(t) if cp.time_fs == t && !best_named => true,
                _ => false,
            };
            if take {
                best_time = Some(cp.time_fs);
                best_named = true;
                best = Some(&cp.state);
            }
        }
        for (t, st) in &self.auto_ring {
            if *t > at_fs {
                continue;
            }
            let take = match best_time {
                None => true,
                Some(bt) if *t > bt => true,
                Some(bt) if *t == bt && !best_named => true,
                _ => false,
            };
            if take {
                best_time = Some(*t);
                best_named = false;
                best = Some(st);
            }
        }
        best.cloned()
            .ok_or_else(|| format!("no checkpoint at or before {at_fs} fs"))
    }

    /// Event-driven cycle stepping on a single `Simulator` instance (no 1ns polling grid,
    /// handles arbitrary clock frequencies including >500 MHz and avoids per-ns SimState clones).
    pub fn run_cycles_fast(
        &mut self,
        cycles: u64,
        clock: &str,
        until_fs: Option<u64>,
    ) -> Result<bool, String> {
        use std::cmp::Reverse;
        let clk_sig = self.resolve_sig(clock)?;
        let state = self.active_state().clone();
        let mut sim = Simulator::from_snapshot_with_plan(
            &self.compiled.design,
            Arc::clone(&self.compiled.plan),
            state,
        );
        configure_session_sim(&mut sim, self.jail.as_ref());
        let mut prev_high = is_logic_high(&sim.read_signal_str(clk_sig));
        let mut seen = 0u64;
        const MAX_EVENTS: u64 = 4_000_000;
        let mut steps = 0u64;
        while seen < cycles {
            if sim.state.stopped || steps >= MAX_EVENTS {
                break;
            }
            let next_t = match sim.state.queue.peek() {
                Some(Reverse(ev)) => ev.time_fs,
                None => break,
            };
            if let Some(limit) = until_fs
                && next_t > limit
            {
                sim.run_until(limit);
                break;
            }
            steps += 1;
            sim.run_until(next_t);
            let cur_high = is_logic_high(&sim.read_signal_str(clk_sig));
            if !prev_high && cur_high {
                seen += 1;
            }
            prev_high = cur_high;
        }
        let new_state = sim.snapshot();
        self.store_active(new_state);
        Ok(seen >= cycles)
    }

    pub fn force_path(
        &mut self,
        path: &str,
        value: &str,
        bit: Option<usize>,
        release_at_fs: Option<u64>,
    ) -> Result<(), String> {
        self.write_path(path, value, bit, true, release_at_fs)
    }

    pub fn deposit_path(
        &mut self,
        path: &str,
        value: &str,
        bit: Option<usize>,
    ) -> Result<(), String> {
        self.write_path(path, value, bit, false, None)
    }

    pub fn release_path(&mut self, path: &str) -> Result<(), String> {
        let sig = self.resolve_sig(path)?;
        self.edit_active(|sim| {
            let idx = sig.0 as usize;
            if idx >= sim.state.forces.len() {
                return Err(format!("signal id out of range for {path}"));
            }
            sim.state.forces[idx] = None;
            Ok(())
        })
    }

    fn write_path(
        &mut self,
        path: &str,
        value: &str,
        bit: Option<usize>,
        force: bool,
        release_at_fs: Option<u64>,
    ) -> Result<(), String> {
        let sig = self.resolve_sig(path)?;
        let signed = self.compiled.design.signal(sig).is_signed;
        let val = parse_sim_val(value, signed)?;
        self.edit_active(|sim| {
            let info = sim.design.signal(sig);
            let bytes = if let Some(bit_lsb) = bit {
                let len = info.state_bytes;
                if bit_lsb >= len {
                    return Err(format!("bit {bit_lsb} out of range for {path} ({len} bits)"));
                }
                let bit_val = first_logic_bit(&val)?;
                let mut bytes = forkline_sim::SmallBytes::from_slice(sim.state.sig_bytes(sim.design, sig));
                let byte_idx = len - 1 - bit_lsb;
                bytes[byte_idx] = bit_val as u8;
                bytes
            } else {
                encode_signal(info, &val)
            };
            let kind = if force {
                let saved_bytes = forkline_sim::SmallBytes::from_slice(
                    sim.state.sig_bytes(sim.design, sig),
                );
                sim.state.forces[sig.0 as usize] = Some(ForceEntry {
                    bytes: bytes.clone(),
                    saved_bytes,
                    release_at_fs,
                    mask: None,
                });
                if let Some(at) = release_at_fs {
                    sim.state
                        .schedule_event(at, EventKind::ForceRelease { sig });
                }
                forkline_sim::WriteKind::Force
            } else {
                forkline_sim::WriteKind::Deposit
            };
            sim.state.push_delta_assign(
                sig,
                bytes,
                true,
                forkline_sim::NO_ASSIGN,
                kind,
            );
            Ok(())
        })
    }

    fn resolve_sig(&self, path: &str) -> Result<forkline_elab::SigId, String> {
        let map = &self.compiled.design.path_to_sig;
        let low = path.to_ascii_lowercase();
        if let Some(id) = map.get(&low) {
            return Ok(*id);
        }
        if !low.starts_with('.') {
            let qualified = format!(".{}.{}", self.compiled.design.top_name, low);
            if let Some(id) = map.get(&qualified) {
                return Ok(*id);
            }
            let dotted = format!(".{low}");
            if let Some(id) = map.get(&dotted) {
                return Ok(*id);
            }
        }
        // Deterministic `.`-boundary suffix match (rejects ambiguous short names)
        let suffix = if low.starts_with('.') {
            low.clone()
        } else {
            format!(".{low}")
        };
        let mut hits: Vec<(&String, forkline_elab::SigId)> = map
            .iter()
            .filter(|(k, _)| k.ends_with(&suffix))
            .map(|(k, id)| (k, *id))
            .collect();
        hits.sort_by(|a, b| a.0.cmp(b.0));
        match hits.len() {
            1 => Ok(hits[0].1),
            0 => Err(format!("unknown path: {path}")),
            _ => {
                let sample: Vec<&str> = hits.iter().take(4).map(|(k, _)| k.as_str()).collect();
                Err(format!(
                    "ambiguous path '{path}' matches {} signals ({})",
                    hits.len(),
                    sample.join(", ")
                ))
            }
        }
    }

    fn advance_to(&mut self, stop_fs: u64) {
        let state = self.active_state().clone();
        let mut sim = Simulator::from_snapshot_with_plan(
            &self.compiled.design,
            Arc::clone(&self.compiled.plan),
            state,
        );
        if let Some((ref plan, ref bc)) = self.cov {
            sim.attach_precompiled_coverage(Arc::clone(plan), Arc::clone(bc));
        }
        configure_session_sim(&mut sim, self.jail.as_ref());
        sim.run_until(stop_fs);
        let new_state = sim.snapshot();
        self.store_active(new_state);
    }

    fn edit_active(&mut self, f: impl FnOnce(&mut Simulator) -> Result<(), String>) -> Result<(), String> {
        let state = self.active_state().clone();
        let mut sim = Simulator::from_snapshot_with_plan(
            &self.compiled.design,
            Arc::clone(&self.compiled.plan),
            state,
        );
        if let Some((ref plan, ref bc)) = self.cov {
            sim.attach_precompiled_coverage(Arc::clone(plan), Arc::clone(bc));
        }
        configure_session_sim(&mut sim, self.jail.as_ref());
        f(&mut sim)?;
        let new_state = sim.snapshot();
        self.store_active(new_state);
        Ok(())
    }

    pub(crate) fn restore_state_and_ring(
        &mut self,
        state: SimState,
        ring: VecDeque<(u64, SimState)>,
    ) {
        self.store_active(state);
        self.auto_ring = ring;
    }

    fn store_active(&mut self, state: SimState) {
        if let Some(head) = self.branches.get_mut(&self.active_branch) {
            head.state = state;
        }
    }

    fn push_auto_ring(&mut self, time_fs: u64) {
        if self.auto_ring.back().is_some_and(|(t, _)| *t == time_fs) {
            return;
        }
        let state = self.active_state().clone();
        self.auto_ring.push_back((time_fs, state));
        while self.auto_ring.len() > self.ring_max {
            self.auto_ring.pop_front();
        }
    }
}

/// Parse a time. A bare integer is nanoseconds. Suffixes: `fs`, `ps`, `ns`, `us`, `ms`, `s`.
pub fn parse_time_fs(raw: &str) -> Result<u64, String> {
    let s = raw.trim();
    if s.is_empty() {
        return Err("empty time".to_owned());
    }
    let split = s
        .find(|c: char| c.is_ascii_alphabetic())
        .unwrap_or(s.len());
    let (num, suf) = s.split_at(split);
    let num = num.trim();
    let suf = suf.trim();
    if num.is_empty() {
        return Err(format!("missing time magnitude in '{raw}'"));
    }
    if suf.chars().any(|c| !c.is_ascii_alphabetic()) {
        return Err(format!("unknown time suffix '{suf}'"));
    }
    let mag: u64 = num
        .parse()
        .map_err(|_| format!("bad time magnitude '{num}'"))?;
    let mult = if suf.is_empty() {
        1_000_000
    } else {
        match suf.to_ascii_lowercase().as_str() {
            "fs" => 1,
            "ps" => 1_000,
            "ns" => 1_000_000,
            "us" => 1_000_000_000,
            "ms" => 1_000_000_000_000,
            "s" => 1_000_000_000_000_000,
            other => return Err(format!("unknown time suffix '{other}'")),
        }
    };
    mag.checked_mul(mult)
        .ok_or_else(|| format!("time overflow '{raw}'"))
}

/// Per-file and aggregate source size caps for untrusted MCP sessions (DoS/OOM guard).
pub const MAX_SOURCE_FILE_BYTES: u64 = 32 * 1024 * 1024;
pub const MAX_TOTAL_SOURCE_BYTES: u64 = 128 * 1024 * 1024;

fn hash_sources(files: &[PathBuf]) -> Result<String, String> {
    use std::fmt::Write as _;
    let mut sha = Sha256::new();
    let mut total_bytes: u64 = 0;
    for path in files {
        let canon = path.canonicalize().map_err(|e| {
            format!("cannot canonicalize {}: {e}", path.display())
        })?;
        let meta = std::fs::metadata(&canon)
            .map_err(|e| format!("cannot stat {}: {e}", canon.display()))?;
        if meta.len() > MAX_SOURCE_FILE_BYTES {
            return Err(format!(
                "source file `{}` ({} bytes) exceeds limit ({MAX_SOURCE_FILE_BYTES} bytes)",
                canon.display(),
                meta.len()
            ));
        }
        total_bytes = total_bytes.saturating_add(meta.len());
        if total_bytes > MAX_TOTAL_SOURCE_BYTES {
            return Err(format!(
                "total source size ({total_bytes} bytes) exceeds limit ({MAX_TOTAL_SOURCE_BYTES} bytes)"
            ));
        }
        let file_sha = sha256_file(&canon)
            .map_err(|e| format!("cannot hash {}: {e}", canon.display()))?;
        sha.update(canon.to_string_lossy().as_bytes());
        sha.update(b"\0");
        sha.update(file_sha.as_bytes());
        sha.update(b"\n");
    }
    let digest = sha.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        let _ = write!(hex, "{b:02x}");
    }
    Ok(hex)
}

fn parse_generic(raw: &str) -> ConstVal {
    if let Ok(n) = raw.parse::<i64>() {
        ConstVal::Int(n)
    } else if raw.eq_ignore_ascii_case("true") {
        ConstVal::Bool(true)
    } else if raw.eq_ignore_ascii_case("false") {
        ConstVal::Bool(false)
    } else {
        ConstVal::Str(raw.to_owned())
    }
}

fn compile_design(
    top: &str,
    generics: &[(String, String)],
    files: &[PathBuf],
    files_hash: String,
) -> Result<CompiledDesign, String> {
    if files.is_empty() {
        return Err("no source files".to_owned());
    }
    let mut db = SourceDb::new();
    let mut ws = SemaWorkspace::new();
    for path in files {
        let fid = db
            .load_file(path)
            .map_err(|e| format!("load {}: {e}", path.display()))?;
        let text = db
            .get(fid)
            .map(|f| f.text.clone())
            .ok_or_else(|| format!("missing source text for {}", path.display()))?;
        let parsed = forkline_syntax::parse(fid, &text);
        if parsed.diags.has_errors() {
            ws.diags.extend(parsed.diags);
        }
        ws.add_parsed_file("work", &parsed.tree, &text);
    }
    ws.analyze_all();
    if ws.diags.has_errors() {
        return Err(format_diags(&db, &ws.diags));
    }
    let mut opts = ElabOptions::new();
    for (k, v) in generics {
        opts.top_generics
            .insert(k.to_ascii_lowercase(), parse_generic(v));
    }
    let design = match elaborate(&mut ws, &db, top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            ws.diags.extend(diags);
            let text = format_diags(&db, &ws.diags);
            return Err(if text.is_empty() {
                format!("elaborate failed for '{top}'")
            } else {
                text
            });
        }
    };
    let plan = SimPlan::build(&design);
    Ok(CompiledDesign {
        db,
        design,
        plan,
        source_fingerprint: files_hash,
        files: files.to_vec(),
    })
}

fn format_diags(db: &SourceDb, bag: &forkline_base::DiagBag) -> String {
    bag.items()
        .iter()
        .map(|d| d.format(db))
        .collect::<Vec<_>>()
        .join("\n")
}

fn parse_sim_val(raw: &str, signed: bool) -> Result<SimVal, String> {
    let norm = normalize_logic_literal(raw);
    if norm.is_empty() {
        return Err(format!("empty logic value '{raw}'"));
    }
    SimVal::from_bin_str(&norm, signed).ok_or_else(|| format!("bad logic value '{raw}'"))
}

fn normalize_logic_literal(raw: &str) -> String {
    let mut s = raw.trim().to_owned();
    strip_wrapping_quotes(&mut s);
    let bytes = s.as_bytes();
    if bytes.len() > 1 {
        let p = bytes[0];
        if p == b'b' || p == b'B' || p == b'x' || p == b'X' {
            s = s[1..].to_owned();
            strip_wrapping_quotes(&mut s);
        }
    }
    s
}

fn strip_wrapping_quotes(s: &mut String) {
    loop {
        let b = s.as_bytes();
        if b.len() >= 2
            && ((b[0] == b'"' && b[b.len() - 1] == b'"')
                || (b[0] == b'\'' && b[b.len() - 1] == b'\''))
        {
            *s = s[1..s.len() - 1].to_owned();
            continue;
        }
        break;
    }
}

fn is_logic_high(raw: &str) -> bool {
    let t = raw.trim().trim_matches('"').trim_matches('\'');
    matches!(t.chars().rev().find(|c| *c != '_'), Some('1' | 'H' | 'h'))
}

fn first_logic_bit(val: &SimVal) -> Result<Logic9, String> {
    let text = val.to_bit_string();
    let ch = text
        .chars()
        .find(|c| *c != '_')
        .ok_or_else(|| "empty bit value".to_owned())?;
    match ch {
        '0' | 'L' => Ok(Logic9::Zero),
        '1' | 'H' => Ok(Logic9::One),
        other => Logic9::from_char(other).ok_or_else(|| format!("not a logic bit '{other}'")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TB: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity dut is
  port (
    i_clk : in std_logic;
    i_rst : in std_logic
  );
end entity dut;

architecture rtl of dut is
  signal r_cnt : unsigned(7 downto 0) := (others => '0');
begin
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

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity tb is
end entity tb;

architecture sim of tb is
  signal clk  : std_logic := '0';
  signal rst  : std_logic := '1';
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut port map (i_clk => clk, i_rst => rst);

  process
  begin
    wait until rising_edge(clk);
    rst <= '0';
    for i in 1 to 5 loop
      wait until rising_edge(clk);
    end loop;
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#;

    #[test]
    fn session_compile_run_checkpoint_rewind_branch_force() {
        assert_eq!(parse_time_fs("20ns").unwrap(), 20_000_000);
        assert_eq!(parse_time_fs("1us").unwrap(), 1_000_000_000);
        assert!(parse_time_fs("").is_err());
        assert!(parse_time_fs("1foo").is_err());

        let dir = std::env::temp_dir().join(format!(
            "forkline-mcp-session-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let vhd = dir.join("tb.vhd");
        std::fs::write(&vhd, TB).unwrap();

        let mut mgr = SessionManager::new(4);
        let compiled = mgr
            .compile_or_get("tb", &[], std::slice::from_ref(&vhd))
            .expect("compile");
        let again = mgr
            .compile_or_get("tb", &[], std::slice::from_ref(&vhd))
            .expect("cache");
        assert!(Arc::ptr_eq(&compiled, &again));

        let id = mgr.open_session(compiled, 0, false).unwrap();
        let sess = mgr.session_mut(&id).unwrap();
        sess.run_until(20_000_000).unwrap();
        sess.checkpoint("c20", "").unwrap();
        let at_c20 = sess.read_path(".tb.u_dut.r_cnt").unwrap();
        sess.run_until(80_000_000).unwrap();
        let later = sess.read_path(".tb.u_dut.r_cnt").unwrap();
        assert_ne!(at_c20, later, "counter should advance between 20 ns and 80 ns");
        sess.rewind("c20").unwrap();
        let rewound = sess.read_path(".tb.u_dut.r_cnt").unwrap();
        assert_eq!(rewound, at_c20);
        assert_ne!(rewound, later);
        sess.branch("fix", Some("c20")).unwrap();
        sess.force_path(".tb.u_dut.r_cnt", "1", Some(7), None)
            .unwrap();
        sess.run_until(80_000_000).unwrap();
        let forced = sess.read_path(".tb.u_dut.r_cnt").unwrap();
        assert!(
            forced.starts_with('1'),
            "forced MSB should stay 1, got {forced}"
        );
        sess.switch_branch("main").unwrap();
        let main_now = sess.read_path(".tb.u_dut.r_cnt").unwrap();
        assert_eq!(main_now, rewound);
        assert_ne!(main_now, forced);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
