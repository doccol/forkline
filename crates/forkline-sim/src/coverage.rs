//! Native statement, branch (with AST guard text), 2-bit toggle, and FSM edge
//! coverage engine.
//!
//! Zero cost when disabled: [`crate::state::SimState::coverage`] is `None` (8 bytes),
//! default bytecode has no coverage instructions, and `apply_delta_updates` stays
//! untouched. When enabled (`--cov`), counters live in flat vectors inside `SimState`
//! so CoW snapshots and multi-threaded merges are O(N) bitwise/additive reductions.

use std::collections::HashMap;
use std::io::Write;

use forkline_base::{Json, SourceDb, Span};
use forkline_elab::{ElabProcKind, ElaboratedDesign, InstId, ProcId, SigId, ValueLayout};
use forkline_hir::{Choice, FileHir, SeqStmt};

use crate::state::PackedKind;
use crate::value::Logic9;

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum BranchKind {
    IfTrue,
    IfFalse,
    Elsif,
    Else,
    CaseAlt,
}

impl BranchKind {
    pub fn as_str(self) -> &'static str {
        match self {
            BranchKind::IfTrue => "if_true",
            BranchKind::IfFalse => "if_false",
            BranchKind::Elsif => "elsif",
            BranchKind::Else => "else",
            BranchKind::CaseAlt => "case_alt",
        }
    }
}

#[derive(Clone, Debug)]
pub struct StmtPoint {
    pub id: u32,
    pub proc: ProcId,
    pub inst: InstId,
    pub file_idx: usize,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct BranchPoint {
    pub id: u32,
    pub proc: ProcId,
    pub inst: InstId,
    pub file_idx: usize,
    pub span: Span,
    pub kind: BranchKind,
    pub guard: String,
}

#[derive(Clone, Debug)]
pub struct TogglePoint {
    pub id: u32,
    pub sig: SigId,
    pub bit_lsb: u16,
}

#[derive(Clone, Debug)]
pub struct FsmEdgePoint {
    pub id: u32,
    pub fsm_idx: u32,
    pub sig: SigId,
    pub from_idx: u16,
    pub to_idx: u16,
    pub from_name: String,
    pub to_name: String,
    pub file: String,
    pub line: u32,
}

#[derive(Clone, Debug)]
pub struct FsmTrackMeta {
    pub fsm_idx: u32,
    pub state_base: u32,
    pub n_states: u16,
    pub edge_lookup: HashMap<(u16, u16), u32>,
}

/// Immutable coverage point registry built from an [`ElaboratedDesign`].
#[derive(Clone, Debug)]
pub struct CoveragePlan {
    pub stmts: Vec<StmtPoint>,
    pub branches: Vec<BranchPoint>,
    pub toggles: Vec<TogglePoint>,
    pub fsm_edges: Vec<FsmEdgePoint>,
    pub total_fsm_states: usize,
    /// Lookup `(proc, stmt_span) -> stmt_id` for bytecode & interpreter hooks.
    pub stmt_lookup: HashMap<(ProcId, Span), u32>,
    /// Lookup `(proc, branch_span, kind) -> branch_id`.
    pub branch_lookup: HashMap<(ProcId, Span, BranchKind), u32>,
    /// Per-signal toggle slice `(base_toggle_id, n_bits)` for O(1) toggle tracking.
    pub sig_toggle_base: Vec<Option<(u32, u16)>>,
    /// Per-signal FSM tracking metadata for O(1) state/edge updates.
    pub sig_fsm: Vec<Option<FsmTrackMeta>>,
    /// Per-process `(outer_if_stmt_id, outer_if_false_branch_id)` for pure clock-edge processes,
    /// allowing `wake_sensitive` to record non-matching edge hits in O(1) without waking the process.
    pub proc_edge_false_cov: Vec<Option<(Option<u32>, Option<u32>)>>,
}

impl CoveragePlan {
    pub fn build(design: &ElaboratedDesign, db: Option<&SourceDb>) -> Self {
        let mut plan = Self {
            stmts: Vec::new(),
            branches: Vec::new(),
            toggles: Vec::new(),
            fsm_edges: Vec::new(),
            total_fsm_states: 0,
            stmt_lookup: HashMap::new(),
            branch_lookup: HashMap::new(),
            sig_toggle_base: vec![None; design.signals.len()],
            sig_fsm: vec![None; design.signals.len()],
            proc_edge_false_cov: vec![None; design.processes.len()],
        };

        // 1. Collect executable statements & branches from all sequential processes
        for proc in &design.processes {
            if let ElabProcKind::Sequential { body, .. } = &proc.kind {
                let hir = &design.hir_files[proc.file_idx];
                plan.collect_stmts(design, db, proc.id, proc.inst, proc.file_idx, hir, body);
                if body.len() == 1
                    && let SeqStmt::If {
                        cond,
                        elsifs,
                        else_stmts,
                        span,
                        ..
                    } = &body[0]
                    && elsifs.is_empty()
                    && else_stmts.is_empty()
                {
                    let cond_span = hir.expr(*cond).span;
                    let true_span = if cond_span != Span::DUMMY {
                        cond_span
                    } else {
                        *span
                    };
                    let sid = plan.lookup_stmt(proc.id, *span);
                    let bid = plan.lookup_branch(proc.id, true_span, BranchKind::IfFalse);
                    plan.proc_edge_false_cov[proc.id.0 as usize] = Some((sid, bid));
                }
            }
        }

        // 2. Collect 2-bit toggle points for scalar logic & logic vectors <= 64 bits
        for sig in &design.signals {
            let n_bits = match &sig.layout {
                ValueLayout::Logic9 => 1usize,
                ValueLayout::Array { elem, .. }
                    if matches!(**elem, ValueLayout::Logic9) && sig.state_bytes <= 64 =>
                {
                    sig.state_bytes
                }
                _ => 0,
            };
            if n_bits > 0 {
                let base = plan.toggles.len() as u32;
                for b in 0..n_bits {
                    let id = plan.toggles.len() as u32;
                    plan.toggles.push(TogglePoint {
                        id,
                        sig: sig.id,
                        bit_lsb: b as u16,
                    });
                }
                plan.sig_toggle_base[sig.id.0 as usize] = Some((base, n_bits as u16));
            }
        }

        // 3. Wire FSM state & transition edge tracking from `design.fsms`
        for (fi, fsm) in design.fsms.iter().enumerate() {
            let low_path = fsm.signal_path.to_ascii_lowercase();
            let Some(&sig) = design
                .path_to_sig
                .get(&fsm.signal_path)
                .or_else(|| design.path_to_sig.get(&low_path))
            else {
                continue;
            };
            let state_names: Vec<String> = match &design.signal(sig).layout {
                ValueLayout::Enum { variants } => variants.clone(),
                _ => fsm.states.clone(),
            };
            let state_idx_map: HashMap<String, u16> = state_names
                .iter()
                .enumerate()
                .map(|(i, s)| (s.to_ascii_lowercase(), i as u16))
                .collect();
            let state_base = plan.total_fsm_states as u32;
            plan.total_fsm_states += state_names.len();
            let mut edge_lookup = HashMap::new();
            for tr in &fsm.transitions {
                let Some(&from_idx) = state_idx_map.get(&tr.from.to_ascii_lowercase()) else {
                    continue;
                };
                let Some(&to_idx) = state_idx_map.get(&tr.to.to_ascii_lowercase()) else {
                    continue;
                };
                if edge_lookup.contains_key(&(from_idx, to_idx)) {
                    continue;
                }
                let id = plan.fsm_edges.len() as u32;
                plan.fsm_edges.push(FsmEdgePoint {
                    id,
                    fsm_idx: fi as u32,
                    sig,
                    from_idx,
                    to_idx,
                    from_name: tr.from.clone(),
                    to_name: tr.to.clone(),
                    file: fsm.file.clone(),
                    line: tr.line,
                });
                edge_lookup.insert((from_idx, to_idx), id);
            }
            plan.sig_fsm[sig.0 as usize] = Some(FsmTrackMeta {
                fsm_idx: fi as u32,
                state_base,
                n_states: state_names.len() as u16,
                edge_lookup,
            });
        }

        plan
    }

    fn span_text(db: Option<&SourceDb>, span: Span) -> String {
        let Some(db) = db else {
            return String::new();
        };
        let Some(file) = db.get(span.file) else {
            return String::new();
        };
        file.slice(span).trim().to_owned()
    }

    #[allow(clippy::too_many_arguments, clippy::only_used_in_recursion)]
    fn collect_stmts(
        &mut self,
        design: &ElaboratedDesign,
        db: Option<&SourceDb>,
        proc: ProcId,
        inst: InstId,
        file_idx: usize,
        hir: &FileHir,
        stmts: &[SeqStmt],
    ) {
        for stmt in stmts {
            let span = stmt_span(stmt);
            if span != Span::DUMMY && !matches!(stmt, SeqStmt::Null { .. }) {
                self.add_stmt(proc, inst, file_idx, span);
            }
            match stmt {
                SeqStmt::If {
                    cond,
                    then_stmts,
                    elsifs,
                    else_stmts,
                    span,
                } => {
                    let cond_span = hir.expr(*cond).span;
                    let cond_txt = Self::span_text(db, cond_span);
                    let true_span = if cond_span != Span::DUMMY {
                        cond_span
                    } else {
                        *span
                    };
                    self.add_branch(proc, inst, file_idx, true_span, BranchKind::IfTrue, cond_txt.clone());
                    self.collect_stmts(design, db, proc, inst, file_idx, hir, then_stmts);

                    for (ec, eb) in elsifs {
                        let ec_span = hir.expr(*ec).span;
                        let ec_txt = Self::span_text(db, ec_span);
                        let bspan = if ec_span != Span::DUMMY { ec_span } else { *span };
                        self.add_branch(proc, inst, file_idx, bspan, BranchKind::Elsif, ec_txt);
                        self.collect_stmts(design, db, proc, inst, file_idx, hir, eb);
                    }

                    if !else_stmts.is_empty() {
                        let es = stmt_span(&else_stmts[0]);
                        let bspan = if es != Span::DUMMY { es } else { *span };
                        let guard = if cond_txt.is_empty() {
                            "else".to_owned()
                        } else {
                            format!("not ({cond_txt})")
                        };
                        self.add_branch(proc, inst, file_idx, bspan, BranchKind::Else, guard);
                        self.collect_stmts(design, db, proc, inst, file_idx, hir, else_stmts);
                    } else {
                        let guard = if cond_txt.is_empty() {
                            "false".to_owned()
                        } else {
                            format!("not ({cond_txt})")
                        };
                        self.add_branch(proc, inst, file_idx, true_span, BranchKind::IfFalse, guard);
                    }
                }
                SeqStmt::Case {
                    selector,
                    alts,
                    span,
                    ..
                } => {
                    let sel_txt = Self::span_text(db, hir.expr(*selector).span);
                    for (choices, body) in alts {
                        let alt_span = body
                            .first()
                            .map(stmt_span)
                            .filter(|s| *s != Span::DUMMY)
                            .unwrap_or(*span);
                        let choice_txt = format_choices(db, hir, choices);
                        let guard = if sel_txt.is_empty() {
                            choice_txt
                        } else {
                            format!("{sel_txt} = {choice_txt}")
                        };
                        self.add_branch(proc, inst, file_idx, alt_span, BranchKind::CaseAlt, guard);
                        self.collect_stmts(design, db, proc, inst, file_idx, hir, body);
                    }
                }
                SeqStmt::Loop { body, .. } => {
                    self.collect_stmts(design, db, proc, inst, file_idx, hir, body);
                }
                _ => {}
            }
        }
    }

    fn add_stmt(&mut self, proc: ProcId, inst: InstId, file_idx: usize, span: Span) -> u32 {
        if let Some(&id) = self.stmt_lookup.get(&(proc, span)) {
            return id;
        }
        let id = self.stmts.len() as u32;
        self.stmts.push(StmtPoint {
            id,
            proc,
            inst,
            file_idx,
            span,
        });
        self.stmt_lookup.insert((proc, span), id);
        id
    }

    fn add_branch(
        &mut self,
        proc: ProcId,
        inst: InstId,
        file_idx: usize,
        span: Span,
        kind: BranchKind,
        guard: String,
    ) -> u32 {
        if let Some(&id) = self.branch_lookup.get(&(proc, span, kind)) {
            return id;
        }
        let id = self.branches.len() as u32;
        self.branches.push(BranchPoint {
            id,
            proc,
            inst,
            file_idx,
            span,
            kind,
            guard,
        });
        self.branch_lookup.insert((proc, span, kind), id);
        id
    }

    pub fn lookup_stmt(&self, proc: ProcId, span: Span) -> Option<u32> {
        self.stmt_lookup.get(&(proc, span)).copied()
    }

    pub fn lookup_branch(&self, proc: ProcId, span: Span, kind: BranchKind) -> Option<u32> {
        self.branch_lookup.get(&(proc, span, kind)).copied()
    }
}

/// Mutable runtime coverage counters inside [`crate::state::SimState`].
#[derive(Clone, Debug)]
pub struct CoverageState {
    pub stmt_hits: Vec<u32>,
    pub branch_hits: Vec<u32>,
    /// Per toggle bit: bit 0 (`0b01`) = saw 0->1, bit 1 (`0b10`) = saw 1->0.
    pub toggle_bits: Vec<u8>,
    /// Per-signal 64-bit bitmasks of bits that have already seen 0->1 / 1->0 (O(1) steady-state toggle check!).
    pub sig_toggle_rise: Vec<u64>,
    pub sig_toggle_fall: Vec<u64>,
    pub fsm_state_hits: Vec<u32>,
    pub fsm_edge_hits: Vec<u32>,
    pub fsm_prev_state: Vec<u16>,
}

impl CoverageState {
    pub fn new(plan: &CoveragePlan, n_fsms: usize) -> Self {
        let n_sigs = plan.sig_toggle_base.len();
        Self {
            stmt_hits: vec![0; plan.stmts.len()],
            branch_hits: vec![0; plan.branches.len()],
            toggle_bits: vec![0; plan.toggles.len()],
            sig_toggle_rise: vec![0u64; n_sigs],
            sig_toggle_fall: vec![0u64; n_sigs],
            fsm_state_hits: vec![0; plan.total_fsm_states],
            fsm_edge_hits: vec![0; plan.fsm_edges.len()],
            fsm_prev_state: vec![u16::MAX; n_fsms],
        }
    }

    #[inline(always)]
    pub fn hit_stmt(&mut self, id: u32) {
        if let Some(c) = self.stmt_hits.get_mut(id as usize) {
            *c = c.saturating_add(1);
        }
    }

    #[inline(always)]
    pub fn hit_branch(&mut self, id: u32) {
        if let Some(c) = self.branch_hits.get_mut(id as usize) {
            *c = c.saturating_add(1);
        }
    }

    /// Fast packed O(1) toggle & FSM coverage update (zero byte sync, zero per-bit loop in steady state!).
    #[inline]
    #[allow(clippy::too_many_arguments)]
    pub fn record_signal_change_packed(
        &mut self,
        plan: &CoveragePlan,
        sig: SigId,
        kind: PackedKind,
        prev_val: u64,
        prev_xmask: u64,
        cur_val: u64,
        cur_xmask: u64,
    ) {
        let si = sig.0 as usize;
        if let Some((base, n_bits)) = plan.sig_toggle_base.get(si).copied().flatten() {
            match kind {
                PackedKind::Logic9 => {
                    let p = Logic9::from_byte(prev_val as u8).to_x01();
                    let c = Logic9::from_byte(cur_val as u8).to_x01();
                    if p != c {
                        if p == Logic9::Zero && c == Logic9::One {
                            if (self.sig_toggle_rise[si] & 1) == 0 {
                                self.sig_toggle_rise[si] |= 1;
                                if let Some(slot) = self.toggle_bits.get_mut(base as usize) {
                                    *slot |= 0b01;
                                }
                            }
                        } else if p == Logic9::One && c == Logic9::Zero
                            && (self.sig_toggle_fall[si] & 1) == 0
                        {
                            self.sig_toggle_fall[si] |= 1;
                            if let Some(slot) = self.toggle_bits.get_mut(base as usize) {
                                *slot |= 0b10;
                            }
                        }
                    }
                }
                PackedKind::LogicVec64 => {
                    let nb = n_bits as u32;
                    let mask = if nb >= 64 {
                        u64::MAX
                    } else if nb == 0 {
                        0
                    } else {
                        (1u64 << nb) - 1
                    };
                    let known_both = !(prev_xmask | cur_xmask) & mask;
                    let rise = (!prev_val & cur_val) & known_both;
                    let fall = (prev_val & !cur_val) & known_both;
                    let new_r = rise & !self.sig_toggle_rise[si];
                    let new_f = fall & !self.sig_toggle_fall[si];
                    if (new_r | new_f) != 0 {
                        self.sig_toggle_rise[si] |= new_r;
                        self.sig_toggle_fall[si] |= new_f;
                        let mut m = new_r;
                        while m != 0 {
                            let b = m.trailing_zeros() as usize;
                            m &= m - 1;
                            if let Some(slot) = self.toggle_bits.get_mut(base as usize + b) {
                                *slot |= 0b01;
                            }
                        }
                        let mut m = new_f;
                        while m != 0 {
                            let b = m.trailing_zeros() as usize;
                            m &= m - 1;
                            if let Some(slot) = self.toggle_bits.get_mut(base as usize + b) {
                                *slot |= 0b10;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some(Some(meta)) = plan.sig_fsm.get(si) {
            let cur = cur_val as u16;
            if cur < meta.n_states {
                let sidx = meta.state_base as usize + cur as usize;
                if let Some(c) = self.fsm_state_hits.get_mut(sidx) {
                    *c = c.saturating_add(1);
                }
                let fidx = meta.fsm_idx as usize;
                if let Some(prev_slot) = self.fsm_prev_state.get_mut(fidx) {
                    let prev = *prev_slot;
                    *prev_slot = cur;
                    if prev != u16::MAX
                        && prev != cur
                        && let Some(&eid) = meta.edge_lookup.get(&(prev, cur))
                        && let Some(ec) = self.fsm_edge_hits.get_mut(eid as usize)
                    {
                        *ec = ec.saturating_add(1);
                    }
                }
            }
        }
    }

    pub fn record_signal_change(
        &mut self,
        plan: &CoveragePlan,
        sig: SigId,
        prev_bytes: &[u8],
        new_bytes: &[u8],
    ) {
        let si = sig.0 as usize;
        if let Some((base, n_bits)) = plan.sig_toggle_base.get(si).copied().flatten() {
            let n = (n_bits as usize).min(prev_bytes.len()).min(new_bytes.len());
            for pos in 0..n {
                let p = Logic9::from_byte(prev_bytes[pos]).to_x01();
                let c = Logic9::from_byte(new_bytes[pos]).to_x01();
                if p == c {
                    continue;
                }
                let bit_lsb = n - 1 - pos;
                let tid = base as usize + bit_lsb;
                if let Some(slot) = self.toggle_bits.get_mut(tid) {
                    if p == Logic9::Zero && c == Logic9::One {
                        *slot |= 0b01;
                        if bit_lsb < 64 {
                            self.sig_toggle_rise[si] |= 1u64 << bit_lsb;
                        }
                    } else if p == Logic9::One && c == Logic9::Zero {
                        *slot |= 0b10;
                        if bit_lsb < 64 {
                            self.sig_toggle_fall[si] |= 1u64 << bit_lsb;
                        }
                    }
                }
            }
        }
        if let Some(Some(meta)) = plan.sig_fsm.get(si)
            && !new_bytes.is_empty() {
                let cur = if new_bytes.len() == 1 {
                    new_bytes[0] as u16
                } else if new_bytes.len() == 2 {
                    u16::from_le_bytes([new_bytes[0], new_bytes[1]])
                } else {
                    u32::from_le_bytes([new_bytes[0], new_bytes[1], new_bytes[2], new_bytes[3]])
                        as u16
                };
                if cur < meta.n_states {
                    let sidx = meta.state_base as usize + cur as usize;
                    if let Some(c) = self.fsm_state_hits.get_mut(sidx) {
                        *c = c.saturating_add(1);
                    }
                    let fidx = meta.fsm_idx as usize;
                    if let Some(prev_slot) = self.fsm_prev_state.get_mut(fidx) {
                        let prev = *prev_slot;
                        *prev_slot = cur;
                        if prev != u16::MAX && prev != cur
                            && let Some(&eid) = meta.edge_lookup.get(&(prev, cur))
                                && let Some(ec) = self.fsm_edge_hits.get_mut(eid as usize) {
                                    *ec = ec.saturating_add(1);
                                }
                    }
                }
            }
    }

    pub fn merge(&mut self, other: &CoverageState) {
        for (a, &b) in self.stmt_hits.iter_mut().zip(&other.stmt_hits) {
            *a = a.saturating_add(b);
        }
        for (a, &b) in self.branch_hits.iter_mut().zip(&other.branch_hits) {
            *a = a.saturating_add(b);
        }
        for (a, &b) in self.toggle_bits.iter_mut().zip(&other.toggle_bits) {
            *a |= b;
        }
        for (a, &b) in self.sig_toggle_rise.iter_mut().zip(&other.sig_toggle_rise) {
            *a |= b;
        }
        for (a, &b) in self.sig_toggle_fall.iter_mut().zip(&other.sig_toggle_fall) {
            *a |= b;
        }
        for (a, &b) in self.fsm_state_hits.iter_mut().zip(&other.fsm_state_hits) {
            *a = a.saturating_add(b);
        }
        for (a, &b) in self.fsm_edge_hits.iter_mut().zip(&other.fsm_edge_hits) {
            *a = a.saturating_add(b);
        }
    }

    /// Count total covered bins and compute a fast FNV-1a bitmap hash (for fuzzing / `tbf_cov_delta`).
    pub fn bin_summary(&self) -> (u32, u64) {
        let mut hits = 0u32;
        let mut h = 0xcbf29ce484222325u64;
        let mix = |h: &mut u64, v: u64| {
            *h ^= v;
            *h = h.wrapping_mul(0x100000001b3);
        };
        for (i, &c) in self.stmt_hits.iter().enumerate() {
            if c > 0 {
                hits += 1;
                mix(&mut h, (i as u64) | (1 << 40));
            }
        }
        for (i, &c) in self.branch_hits.iter().enumerate() {
            if c > 0 {
                hits += 1;
                mix(&mut h, (i as u64) | (2 << 40));
            }
        }
        for (i, &b) in self.toggle_bits.iter().enumerate() {
            if b != 0 {
                hits += b.count_ones();
                mix(&mut h, (i as u64) | ((b as u64) << 32) | (3 << 40));
            }
        }
        for (i, &c) in self.fsm_edge_hits.iter().enumerate() {
            if c > 0 {
                hits += 1;
                mix(&mut h, (i as u64) | (4 << 40));
            }
        }
        (hits, h)
    }

    pub fn reset(&mut self) {
        self.stmt_hits.fill(0);
        self.branch_hits.fill(0);
        self.toggle_bits.fill(0);
        self.sig_toggle_rise.fill(0);
        self.sig_toggle_fall.fill(0);
        self.fsm_state_hits.fill(0);
        self.fsm_edge_hits.fill(0);
    }
}

/// Summary totals returned by [`write_coverage_json`].
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct CoverageSummary {
    pub stmt_hit: usize,
    pub stmt_total: usize,
    pub br_hit: usize,
    pub br_total: usize,
    pub tog_hit: usize,
    pub tog_total: usize,
    pub fsm_hit: usize,
    pub fsm_total: usize,
}

fn write_json_str(out: &mut impl Write, s: &str) -> std::io::Result<()> {
    out.write_all(b"\"")?;
    for ch in s.chars() {
        match ch {
            '"' => out.write_all(b"\\\"")?,
            '\\' => out.write_all(b"\\\\")?,
            '\n' => out.write_all(b"\\n")?,
            '\r' => out.write_all(b"\\r")?,
            '\t' => out.write_all(b"\\t")?,
            c if (c as u32) < 0x20 => write!(out, "\\u{:04x}", c as u32)?,
            c => {
                let mut buf = [0u8; 4];
                out.write_all(c.encode_utf8(&mut buf).as_bytes())?;
            }
        }
    }
    out.write_all(b"\"")
}

fn write_metric_json(out: &mut impl Write, hit: usize, total: usize) -> std::io::Result<()> {
    let pct = if total == 0 {
        100.0
    } else {
        (hit as f64 / total as f64) * 100.0
    };
    let rounded = (pct * 100.0).round() / 100.0;
    write!(out, "{{\"hit\":{hit},\"total\":{total},\"pct\":{rounded}}}")
}

/// Stream structured coverage JSON directly to `out` with O(1) memory overhead
/// (exact same JSON schema as [`coverage_to_json`], eliminating ~200 MB AST blowup on large SoCs).
pub fn write_coverage_json(
    out: &mut impl Write,
    design: &ElaboratedDesign,
    db: Option<&SourceDb>,
    plan: &CoveragePlan,
    state: &CoverageState,
) -> std::io::Result<CoverageSummary> {
    let stmt_total = plan.stmts.len();
    let stmt_hit = state.stmt_hits.iter().filter(|&&c| c > 0).count();
    let br_total = plan.branches.len();
    let br_hit = state.branch_hits.iter().filter(|&&c| c > 0).count();
    let tog_total = plan.toggles.len() * 2;
    let tog_hit: usize = state
        .toggle_bits
        .iter()
        .map(|b| b.count_ones() as usize)
        .sum();
    let fsm_total = plan.fsm_edges.len();
    let fsm_hit = state.fsm_edge_hits.iter().filter(|&&c| c > 0).count();

    out.write_all(b"{\"ok\":true,\"version\":1,\"top\":")?;
    write_json_str(out, &design.top_name)?;
    out.write_all(b",\"summary\":{\"statements\":")?;
    write_metric_json(out, stmt_hit, stmt_total)?;
    out.write_all(b",\"branches\":")?;
    write_metric_json(out, br_hit, br_total)?;
    out.write_all(b",\"toggles\":")?;
    write_metric_json(out, tog_hit, tog_total)?;
    out.write_all(b",\"fsm_edges\":")?;
    write_metric_json(out, fsm_hit, fsm_total)?;
    out.write_all(b"},\"statements\":[")?;

    for (i, pt) in plan.stmts.iter().enumerate() {
        if i > 0 {
            out.write_all(b",")?;
        }
        let hits = state.stmt_hits.get(i).copied().unwrap_or(0);
        let (file, line, col, snippet) = span_meta(db, pt.span);
        let hier = &design.instances[pt.inst.0 as usize].path;
        let key = format!("stmt|{hier}|{file}:{line}:{col}");
        out.write_all(b"{\"key\":")?;
        write_json_str(out, &key)?;
        out.write_all(b",\"hier\":")?;
        write_json_str(out, hier)?;
        out.write_all(b",\"file\":")?;
        write_json_str(out, &file)?;
        write!(out, ",\"line\":{line},\"col\":{col},\"snippet\":")?;
        write_json_str(out, &snippet)?;
        write!(out, ",\"hits\":{hits}}}")?;
    }

    out.write_all(b"],\"branches\":[")?;
    for (i, pt) in plan.branches.iter().enumerate() {
        if i > 0 {
            out.write_all(b",")?;
        }
        let hits = state.branch_hits.get(i).copied().unwrap_or(0);
        let (file, line, col, _snippet) = span_meta(db, pt.span);
        let hier = &design.instances[pt.inst.0 as usize].path;
        let kind_s = pt.kind.as_str();
        let key = format!("branch|{kind_s}|{hier}|{file}:{line}:{col}");
        out.write_all(b"{\"key\":")?;
        write_json_str(out, &key)?;
        out.write_all(b",\"kind\":")?;
        write_json_str(out, kind_s)?;
        out.write_all(b",\"hier\":")?;
        write_json_str(out, hier)?;
        out.write_all(b",\"file\":")?;
        write_json_str(out, &file)?;
        write!(out, ",\"line\":{line},\"col\":{col},\"guard\":")?;
        write_json_str(out, &pt.guard)?;
        write!(out, ",\"hits\":{hits}}}")?;
    }

    out.write_all(b"],\"toggles\":[")?;
    for (i, pt) in plan.toggles.iter().enumerate() {
        if i > 0 {
            out.write_all(b",")?;
        }
        let mask = state.toggle_bits.get(i).copied().unwrap_or(0);
        let path = &design.signal(pt.sig).path;
        let bit = pt.bit_lsb;
        let rise = (mask & 0b01) != 0;
        let fall = (mask & 0b10) != 0;
        out.write_all(b"{\"key\":\"toggle|")?;
        // Inline-escaped path without allocating a temporary `key` String per bit!
        for ch in path.chars() {
            match ch {
                '"' => out.write_all(b"\\\"")?,
                '\\' => out.write_all(b"\\\\")?,
                c => {
                    let mut buf = [0u8; 4];
                    out.write_all(c.encode_utf8(&mut buf).as_bytes())?;
                }
            }
        }
        write!(out, "[{bit}]\",\"path\":")?;
        write_json_str(out, path)?;
        write!(
            out,
            ",\"bit\":{bit},\"mask\":{mask},\"rise\":{rise},\"fall\":{fall}}}"
        )?;
    }

    out.write_all(b"],\"fsm_edges\":[")?;
    for (i, pt) in plan.fsm_edges.iter().enumerate() {
        if i > 0 {
            out.write_all(b",")?;
        }
        let hits = state.fsm_edge_hits.get(i).copied().unwrap_or(0);
        let path = &design.signal(pt.sig).path;
        let key = format!("fsm|{path}|{}->{}", pt.from_name, pt.to_name);
        out.write_all(b"{\"key\":")?;
        write_json_str(out, &key)?;
        out.write_all(b",\"path\":")?;
        write_json_str(out, path)?;
        out.write_all(b",\"from\":")?;
        write_json_str(out, &pt.from_name)?;
        out.write_all(b",\"to\":")?;
        write_json_str(out, &pt.to_name)?;
        out.write_all(b",\"file\":")?;
        write_json_str(out, &pt.file)?;
        write!(out, ",\"line\":{},\"hits\":{hits}}}", pt.line)?;
    }

    out.write_all(b"],\"uncovered\":[")?;
    let mut uncov_n = 0usize;
    for (i, pt) in plan.stmts.iter().enumerate() {
        if state.stmt_hits.get(i).copied().unwrap_or(0) != 0 {
            continue;
        }
        if uncov_n > 0 {
            out.write_all(b",")?;
        }
        uncov_n += 1;
        let (file, line, col, snippet) = span_meta(db, pt.span);
        let hier = &design.instances[pt.inst.0 as usize].path;
        let key = format!("stmt|{hier}|{file}:{line}:{col}");
        out.write_all(b"{\"kind\":\"statement\",\"key\":")?;
        write_json_str(out, &key)?;
        out.write_all(b",\"hier\":")?;
        write_json_str(out, hier)?;
        out.write_all(b",\"f\":")?;
        write_json_str(out, &file)?;
        write!(out, ",\"r\":\"{line}:{col}\",\"s\":")?;
        write_json_str(out, &snippet)?;
        out.write_all(b"}")?;
    }
    for (i, pt) in plan.branches.iter().enumerate() {
        if state.branch_hits.get(i).copied().unwrap_or(0) != 0 {
            continue;
        }
        if uncov_n > 0 {
            out.write_all(b",")?;
        }
        uncov_n += 1;
        let (file, line, col, snippet) = span_meta(db, pt.span);
        let hier = &design.instances[pt.inst.0 as usize].path;
        let kind_s = pt.kind.as_str();
        let key = format!("branch|{kind_s}|{hier}|{file}:{line}:{col}");
        out.write_all(b"{\"kind\":\"branch\",\"branch_kind\":")?;
        write_json_str(out, kind_s)?;
        out.write_all(b",\"key\":")?;
        write_json_str(out, &key)?;
        out.write_all(b",\"hier\":")?;
        write_json_str(out, hier)?;
        out.write_all(b",\"f\":")?;
        write_json_str(out, &file)?;
        write!(out, ",\"r\":\"{line}:{col}\",\"guard\":")?;
        write_json_str(out, &pt.guard)?;
        out.write_all(b",\"s\":")?;
        write_json_str(out, &snippet)?;
        out.write_all(b"}")?;
    }
    for (i, pt) in plan.fsm_edges.iter().enumerate() {
        if state.fsm_edge_hits.get(i).copied().unwrap_or(0) != 0 {
            continue;
        }
        if uncov_n > 0 {
            out.write_all(b",")?;
        }
        uncov_n += 1;
        let path = &design.signal(pt.sig).path;
        let key = format!("fsm|{path}|{}->{}", pt.from_name, pt.to_name);
        let guard = format!("{} -> {}", pt.from_name, pt.to_name);
        out.write_all(b"{\"kind\":\"fsm\",\"key\":")?;
        write_json_str(out, &key)?;
        out.write_all(b",\"hier\":")?;
        write_json_str(out, path)?;
        out.write_all(b",\"f\":")?;
        write_json_str(out, &pt.file)?;
        write!(out, ",\"r\":\"{}\",\"guard\":", pt.line)?;
        write_json_str(out, &guard)?;
        out.write_all(b"}")?;
    }
    out.write_all(b"]}\n")?;

    Ok(CoverageSummary {
        stmt_hit,
        stmt_total,
        br_hit,
        br_total,
        tog_hit,
        tog_total,
        fsm_hit,
        fsm_total,
    })
}

/// Export structured coverage JSON (consumable directly by `probe close` & `forkline cov merge`).
pub fn coverage_to_json(
    design: &ElaboratedDesign,
    db: Option<&SourceDb>,
    plan: &CoveragePlan,
    state: &CoverageState,
) -> Json {
    let stmt_total = plan.stmts.len();
    let stmt_hit = state.stmt_hits.iter().filter(|&&c| c > 0).count();
    let br_total = plan.branches.len();
    let br_hit = state.branch_hits.iter().filter(|&&c| c > 0).count();
    let tog_total = plan.toggles.len() * 2;
    let tog_hit: usize = state
        .toggle_bits
        .iter()
        .map(|b| b.count_ones() as usize)
        .sum();
    let fsm_total = plan.fsm_edges.len();
    let fsm_hit = state.fsm_edge_hits.iter().filter(|&&c| c > 0).count();

    let mut stmts_json = Vec::with_capacity(plan.stmts.len());
    let mut uncovered = Vec::new();
    for (i, pt) in plan.stmts.iter().enumerate() {
        let hits = state.stmt_hits.get(i).copied().unwrap_or(0);
        let (file, line, col, snippet) = span_meta(db, pt.span);
        let hier = design.instances[pt.inst.0 as usize].path.clone();
        let key = format!("stmt|{hier}|{file}:{line}:{col}");
        stmts_json.push(Json::obj(vec![
            ("key", Json::from(key.clone())),
            ("hier", Json::from(hier.clone())),
            ("file", Json::from(file.clone())),
            ("line", Json::UInt(line as u64)),
            ("col", Json::UInt(col as u64)),
            ("snippet", Json::from(snippet.clone())),
            ("hits", Json::UInt(hits as u64)),
        ]));
        if hits == 0 {
            uncovered.push(Json::obj(vec![
                ("kind", Json::from("statement")),
                ("key", Json::from(key)),
                ("hier", Json::from(hier)),
                ("f", Json::from(file)),
                ("r", Json::from(format!("{line}:{col}"))),
                ("s", Json::from(snippet)),
            ]));
        }
    }

    let mut branches_json = Vec::with_capacity(plan.branches.len());
    for (i, pt) in plan.branches.iter().enumerate() {
        let hits = state.branch_hits.get(i).copied().unwrap_or(0);
        let (file, line, col, snippet) = span_meta(db, pt.span);
        let hier = design.instances[pt.inst.0 as usize].path.clone();
        let key = format!("branch|{}|{hier}|{file}:{line}:{col}", pt.kind.as_str());
        branches_json.push(Json::obj(vec![
            ("key", Json::from(key.clone())),
            ("kind", Json::from(pt.kind.as_str())),
            ("hier", Json::from(hier.clone())),
            ("file", Json::from(file.clone())),
            ("line", Json::UInt(line as u64)),
            ("col", Json::UInt(col as u64)),
            ("guard", Json::from(pt.guard.clone())),
            ("hits", Json::UInt(hits as u64)),
        ]));
        if hits == 0 {
            uncovered.push(Json::obj(vec![
                ("kind", Json::from("branch")),
                ("branch_kind", Json::from(pt.kind.as_str())),
                ("key", Json::from(key)),
                ("hier", Json::from(hier)),
                ("f", Json::from(file)),
                ("r", Json::from(format!("{line}:{col}"))),
                ("guard", Json::from(pt.guard.clone())),
                ("s", Json::from(snippet)),
            ]));
        }
    }

    let mut toggles_json = Vec::with_capacity(plan.toggles.len());
    for (i, pt) in plan.toggles.iter().enumerate() {
        let mask = state.toggle_bits.get(i).copied().unwrap_or(0);
        let path = design.signal(pt.sig).path.clone();
        let key = format!("toggle|{path}[{}]", pt.bit_lsb);
        toggles_json.push(Json::obj(vec![
            ("key", Json::from(key)),
            ("path", Json::from(path)),
            ("bit", Json::UInt(pt.bit_lsb as u64)),
            ("mask", Json::UInt(mask as u64)),
            ("rise", Json::Bool((mask & 0b01) != 0)),
            ("fall", Json::Bool((mask & 0b10) != 0)),
        ]));
    }

    let mut fsm_json = Vec::with_capacity(plan.fsm_edges.len());
    for (i, pt) in plan.fsm_edges.iter().enumerate() {
        let hits = state.fsm_edge_hits.get(i).copied().unwrap_or(0);
        let path = design.signal(pt.sig).path.clone();
        let key = format!("fsm|{path}|{}->{}", pt.from_name, pt.to_name);
        fsm_json.push(Json::obj(vec![
            ("key", Json::from(key.clone())),
            ("path", Json::from(path.clone())),
            ("from", Json::from(pt.from_name.clone())),
            ("to", Json::from(pt.to_name.clone())),
            ("file", Json::from(pt.file.clone())),
            ("line", Json::UInt(pt.line as u64)),
            ("hits", Json::UInt(hits as u64)),
        ]));
        if hits == 0 {
            uncovered.push(Json::obj(vec![
                ("kind", Json::from("fsm")),
                ("key", Json::from(key)),
                ("hier", Json::from(path)),
                ("f", Json::from(pt.file.clone())),
                ("r", Json::from(pt.line.to_string())),
                ("guard", Json::from(format!("{} -> {}", pt.from_name, pt.to_name))),
            ]));
        }
    }

    Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("version", Json::UInt(1)),
        ("top", Json::from(design.top_name.clone())),
        (
            "summary",
            Json::obj(vec![
                ("statements", metric_json(stmt_hit, stmt_total)),
                ("branches", metric_json(br_hit, br_total)),
                ("toggles", metric_json(tog_hit, tog_total)),
                ("fsm_edges", metric_json(fsm_hit, fsm_total)),
            ]),
        ),
        ("statements", Json::Array(stmts_json)),
        ("branches", Json::Array(branches_json)),
        ("toggles", Json::Array(toggles_json)),
        ("fsm_edges", Json::Array(fsm_json)),
        ("uncovered", Json::Array(uncovered)),
    ])
}

/// Merge multiple `.fcov.json` reports by stable key (additive hit counts, ORed toggle masks).
pub fn merge_coverage_reports(reports: &[Json]) -> Result<Json, String> {
    if reports.is_empty() {
        return Err("no coverage reports to merge".to_owned());
    }
    let top = reports[0]
        .get("top")
        .and_then(Json::as_str)
        .unwrap_or("merged")
        .to_owned();

    let mut stmts: HashMap<String, (Json, u64)> = HashMap::new();
    let mut branches: HashMap<String, (Json, u64)> = HashMap::new();
    let mut toggles: HashMap<String, (Json, u64)> = HashMap::new();
    let mut fsms: HashMap<String, (Json, u64)> = HashMap::new();

    for rep in reports {
        if let Some(arr) = rep.get("statements").and_then(Json::as_array) {
            for item in arr {
                let Some(key) = item.get("key").and_then(Json::as_str) else {
                    continue;
                };
                let hits = item.get("hits").and_then(Json::as_u64).unwrap_or(0);
                stmts
                    .entry(key.to_owned())
                    .and_modify(|e| e.1 = e.1.saturating_add(hits))
                    .or_insert_with(|| (item.clone(), hits));
            }
        }
        if let Some(arr) = rep.get("branches").and_then(Json::as_array) {
            for item in arr {
                let Some(key) = item.get("key").and_then(Json::as_str) else {
                    continue;
                };
                let hits = item.get("hits").and_then(Json::as_u64).unwrap_or(0);
                branches
                    .entry(key.to_owned())
                    .and_modify(|e| e.1 = e.1.saturating_add(hits))
                    .or_insert_with(|| (item.clone(), hits));
            }
        }
        if let Some(arr) = rep.get("toggles").and_then(Json::as_array) {
            for item in arr {
                let Some(key) = item.get("key").and_then(Json::as_str) else {
                    continue;
                };
                let mask = item.get("mask").and_then(Json::as_u64).unwrap_or(0);
                toggles
                    .entry(key.to_owned())
                    .and_modify(|e| e.1 |= mask)
                    .or_insert_with(|| (item.clone(), mask));
            }
        }
        if let Some(arr) = rep.get("fsm_edges").and_then(Json::as_array) {
            for item in arr {
                let Some(key) = item.get("key").and_then(Json::as_str) else {
                    continue;
                };
                let hits = item.get("hits").and_then(Json::as_u64).unwrap_or(0);
                fsms.entry(key.to_owned())
                    .and_modify(|e| e.1 = e.1.saturating_add(hits))
                    .or_insert_with(|| (item.clone(), hits));
            }
        }
    }

    let mut stmt_list: Vec<(String, Json, u64)> =
        stmts.into_iter().map(|(k, (j, h))| (k, j, h)).collect();
    stmt_list.sort_by(|a, b| a.0.cmp(&b.0));
    let mut br_list: Vec<(String, Json, u64)> =
        branches.into_iter().map(|(k, (j, h))| (k, j, h)).collect();
    br_list.sort_by(|a, b| a.0.cmp(&b.0));
    let mut tog_list: Vec<(String, Json, u64)> =
        toggles.into_iter().map(|(k, (j, m))| (k, j, m)).collect();
    tog_list.sort_by(|a, b| a.0.cmp(&b.0));
    let mut fsm_list: Vec<(String, Json, u64)> =
        fsms.into_iter().map(|(k, (j, h))| (k, j, h)).collect();
    fsm_list.sort_by(|a, b| a.0.cmp(&b.0));

    let stmt_hit = stmt_list.iter().filter(|(_, _, h)| *h > 0).count();
    let br_hit = br_list.iter().filter(|(_, _, h)| *h > 0).count();
    let tog_hit: usize = tog_list
        .iter()
        .map(|(_, _, m)| (*m as u8 & 0b11).count_ones() as usize)
        .sum();
    let fsm_hit = fsm_list.iter().filter(|(_, _, h)| *h > 0).count();

    let mut uncovered = Vec::new();
    let stmts_out: Vec<Json> = stmt_list
        .into_iter()
        .map(|(key, j, h)| {
            let out = with_field(j, "hits", Json::UInt(h));
            if h == 0 {
                uncovered.push(Json::obj(vec![
                    ("kind", Json::from("statement")),
                    ("key", Json::from(key)),
                    ("hier", out.get("hier").cloned().unwrap_or(Json::Null)),
                    ("f", out.get("file").cloned().unwrap_or(Json::Null)),
                    (
                        "r",
                        Json::from(format!(
                            "{}:{}",
                            out.get("line").and_then(Json::as_u64).unwrap_or(0),
                            out.get("col").and_then(Json::as_u64).unwrap_or(0)
                        )),
                    ),
                    ("s", out.get("snippet").cloned().unwrap_or(Json::Null)),
                ]));
            }
            out
        })
        .collect();
    let branches_out: Vec<Json> = br_list
        .into_iter()
        .map(|(key, j, h)| {
            let out = with_field(j, "hits", Json::UInt(h));
            if h == 0 {
                uncovered.push(Json::obj(vec![
                    ("kind", Json::from("branch")),
                    ("branch_kind", out.get("kind").cloned().unwrap_or(Json::Null)),
                    ("key", Json::from(key)),
                    ("hier", out.get("hier").cloned().unwrap_or(Json::Null)),
                    ("f", out.get("file").cloned().unwrap_or(Json::Null)),
                    (
                        "r",
                        Json::from(format!(
                            "{}:{}",
                            out.get("line").and_then(Json::as_u64).unwrap_or(0),
                            out.get("col").and_then(Json::as_u64).unwrap_or(0)
                        )),
                    ),
                    ("guard", out.get("guard").cloned().unwrap_or(Json::Null)),
                ]));
            }
            out
        })
        .collect();
    let toggles_out: Vec<Json> = tog_list
        .into_iter()
        .map(|(_, j, m)| {
            let j = with_field(j, "mask", Json::UInt(m & 0b11));
            let j = with_field(j, "rise", Json::Bool((m & 0b01) != 0));
            with_field(j, "fall", Json::Bool((m & 0b10) != 0))
        })
        .collect();
    let fsms_out: Vec<Json> = fsm_list
        .into_iter()
        .map(|(key, j, h)| {
            let out = with_field(j, "hits", Json::UInt(h));
            if h == 0 {
                uncovered.push(Json::obj(vec![
                    ("kind", Json::from("fsm")),
                    ("key", Json::from(key)),
                    ("hier", out.get("path").cloned().unwrap_or(Json::Null)),
                    ("f", out.get("file").cloned().unwrap_or(Json::Null)),
                    (
                        "r",
                        Json::from(
                            out.get("line")
                                .and_then(Json::as_u64)
                                .unwrap_or(0)
                                .to_string(),
                        ),
                    ),
                    (
                        "guard",
                        Json::from(format!(
                            "{} -> {}",
                            out.get("from").and_then(Json::as_str).unwrap_or(""),
                            out.get("to").and_then(Json::as_str).unwrap_or("")
                        )),
                    ),
                ]));
            }
            out
        })
        .collect();

    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("version", Json::UInt(1)),
        ("top", Json::from(top)),
        ("merged_count", Json::from(reports.len())),
        (
            "summary",
            Json::obj(vec![
                ("statements", metric_json(stmt_hit, stmts_out.len())),
                ("branches", metric_json(br_hit, branches_out.len())),
                ("toggles", metric_json(tog_hit, toggles_out.len() * 2)),
                ("fsm_edges", metric_json(fsm_hit, fsms_out.len())),
            ]),
        ),
        ("statements", Json::Array(stmts_out)),
        ("branches", Json::Array(branches_out)),
        ("toggles", Json::Array(toggles_out)),
        ("fsm_edges", Json::Array(fsms_out)),
        ("uncovered", Json::Array(uncovered)),
    ]))
}

fn with_field(mut j: Json, key: &str, val: Json) -> Json {
    if let Json::Object(ref mut entries) = j {
        if let Some((_, existing)) = entries.iter_mut().find(|(k, _)| k == key) {
            *existing = val;
        } else {
            entries.push((key.to_owned(), val));
        }
    }
    j
}

fn metric_json(hit: usize, total: usize) -> Json {
    let pct = if total == 0 {
        100.0
    } else {
        (hit as f64 / total as f64) * 100.0
    };
    Json::obj(vec![
        ("hit", Json::from(hit)),
        ("total", Json::from(total)),
        ("pct", Json::Float((pct * 100.0).round() / 100.0)),
    ])
}

fn span_meta(db: Option<&SourceDb>, span: Span) -> (String, u32, u32, String) {
    let Some(db) = db else {
        return (String::new(), 0, 0, String::new());
    };
    let (file, line, col) = db
        .location(span)
        .map(|(p, lc)| (p.display().to_string(), lc.line, lc.col))
        .unwrap_or_default();
    let snippet = db
        .get(span.file)
        .map(|f| f.slice(span).lines().next().unwrap_or("").trim().to_owned())
        .unwrap_or_default();
    (file, line, col, snippet)
}

fn stmt_span(stmt: &SeqStmt) -> Span {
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

fn format_choices(db: Option<&SourceDb>, hir: &FileHir, choices: &[Choice]) -> String {
    let mut parts = Vec::with_capacity(choices.len());
    for c in choices {
        match c {
            Choice::Others => parts.push("others".to_owned()),
            Choice::Expr(e) => {
                let t = CoveragePlan::span_text(db, hir.expr(*e).span);
                parts.push(if t.is_empty() { "expr".to_owned() } else { t });
            }
            Choice::Range(_) => parts.push("range".to_owned()),
        }
    }
    parts.join(" | ")
}

/// Export a coverage JSON report (from [`coverage_to_json`] or [`merge_coverage_reports`])
/// into standard **LCOV `.info`** format (statement `DA:` + branch `BRDA:` records).
pub fn coverage_to_lcov(rep: &Json) -> String {
    use std::collections::BTreeMap;
    use std::fmt::Write as _;

    let top = rep.get("top").and_then(Json::as_str).unwrap_or("forkline");
    // Group by source file: lines -> max hits, branches -> Vec<(line, idx, hits)>
    type FileCovEntry = (BTreeMap<u64, u64>, Vec<(u64, usize, u64)>);
    let mut by_file: BTreeMap<String, FileCovEntry> = BTreeMap::new();

    if let Some(stmts) = rep.get("statements").and_then(Json::as_array) {
        for s in stmts {
            let file = s.get("file").and_then(Json::as_str).unwrap_or("");
            let line = s.get("line").and_then(Json::as_u64).unwrap_or(0);
            let hits = s.get("hits").and_then(Json::as_u64).unwrap_or(0);
            if file.is_empty() || line == 0 {
                continue;
            }
            let entry = by_file.entry(file.to_owned()).or_default();
            let slot = entry.0.entry(line).or_insert(0);
            *slot = (*slot).max(hits);
        }
    }
    if let Some(branches) = rep.get("branches").and_then(Json::as_array) {
        for (bi, b) in branches.iter().enumerate() {
            let file = b.get("file").and_then(Json::as_str).unwrap_or("");
            let line = b.get("line").and_then(Json::as_u64).unwrap_or(0);
            let hits = b.get("hits").and_then(Json::as_u64).unwrap_or(0);
            if file.is_empty() || line == 0 {
                continue;
            }
            let entry = by_file.entry(file.to_owned()).or_default();
            entry.1.push((line, bi, hits));
        }
    }

    let mut out = String::new();
    for (file, (lines, branches)) in by_file {
        let _ = writeln!(out, "TN:{top}");
        let _ = writeln!(out, "SF:{file}");
        let mut lf = 0usize;
        let mut lh = 0usize;
        for (line, hits) in &lines {
            let _ = writeln!(out, "DA:{line},{hits}");
            lf += 1;
            if *hits > 0 {
                lh += 1;
            }
        }
        let _ = writeln!(out, "LF:{lf}");
        let _ = writeln!(out, "LH:{lh}");
        let mut brf = 0usize;
        let mut brh = 0usize;
        for (line, idx, hits) in &branches {
            let _ = writeln!(out, "BRDA:{line},0,{idx},{hits}");
            brf += 1;
            if *hits > 0 {
                brh += 1;
            }
        }
        let _ = writeln!(out, "BRF:{brf}");
        let _ = writeln!(out, "BRH:{brh}");
        let _ = writeln!(out, "end_of_record");
    }
    out
}

/// Export a coverage JSON report into standard **Cobertura XML** format.
pub fn coverage_to_cobertura_xml(rep: &Json) -> String {
    use std::collections::BTreeMap;
    use std::fmt::Write as _;

    let top = rep.get("top").and_then(Json::as_str).unwrap_or("forkline");
    let mut by_file: BTreeMap<String, BTreeMap<u64, u64>> = BTreeMap::new();
    let mut total_lines = 0usize;
    let mut covered_lines = 0usize;

    if let Some(stmts) = rep.get("statements").and_then(Json::as_array) {
        for s in stmts {
            let file = s.get("file").and_then(Json::as_str).unwrap_or("");
            let line = s.get("line").and_then(Json::as_u64).unwrap_or(0);
            let hits = s.get("hits").and_then(Json::as_u64).unwrap_or(0);
            if file.is_empty() || line == 0 {
                continue;
            }
            let lines = by_file.entry(file.to_owned()).or_default();
            let slot = lines.entry(line).or_insert(0);
            *slot = (*slot).max(hits);
        }
    }
    for lines in by_file.values() {
        for &h in lines.values() {
            total_lines += 1;
            if h > 0 {
                covered_lines += 1;
            }
        }
    }
    let line_rate = if total_lines == 0 {
        1.0
    } else {
        covered_lines as f64 / total_lines as f64
    };
    let br_hit = rep
        .get("summary")
        .and_then(|s| s.get("branches"))
        .and_then(|b| b.get("hit"))
        .and_then(Json::as_u64)
        .unwrap_or(0);
    let br_tot = rep
        .get("summary")
        .and_then(|s| s.get("branches"))
        .and_then(|b| b.get("total"))
        .and_then(Json::as_u64)
        .unwrap_or(0);
    let branch_rate = if br_tot == 0 {
        1.0
    } else {
        br_hit as f64 / br_tot as f64
    };

    let mut out = String::new();
    let _ = writeln!(out, "<?xml version=\"1.0\" ?>");
    let _ = writeln!(
        out,
        "<coverage lines-valid=\"{total_lines}\" lines-covered=\"{covered_lines}\" \
         line-rate=\"{line_rate:.4}\" branches-valid=\"{br_tot}\" branches-covered=\"{br_hit}\" \
         branch-rate=\"{branch_rate:.4}\" version=\"forkline-{}\">",
        env!("CARGO_PKG_VERSION")
    );
    let _ = writeln!(out, "  <packages>");
    let _ = writeln!(
        out,
        "    <package name=\"{}\" line-rate=\"{line_rate:.4}\" branch-rate=\"{branch_rate:.4}\">",
        xml_escape(top)
    );
    let _ = writeln!(out, "      <classes>");
    for (file, lines) in &by_file {
        let f_tot = lines.len();
        let f_hit = lines.values().filter(|&&h| h > 0).count();
        let f_rate = if f_tot == 0 {
            1.0
        } else {
            f_hit as f64 / f_tot as f64
        };
        let cname = std::path::Path::new(file)
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or(file);
        let _ = writeln!(
            out,
            "        <class name=\"{}\" filename=\"{}\" line-rate=\"{f_rate:.4}\">",
            xml_escape(cname),
            xml_escape(file)
        );
        let _ = writeln!(out, "          <lines>");
        for (ln, hits) in lines {
            let _ = writeln!(out, "            <line number=\"{ln}\" hits=\"{hits}\"/>");
        }
        let _ = writeln!(out, "          </lines>");
        let _ = writeln!(out, "        </class>");
    }
    let _ = writeln!(out, "      </classes>");
    let _ = writeln!(out, "    </package>");
    let _ = writeln!(out, "  </packages>");
    let _ = writeln!(out, "</coverage>");
    out
}

fn xml_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            _ => out.push(c),
        }
    }
    out
}

/// Apply ISO 26262 / DO-254 source-bound coverage exclusion waivers to a coverage JSON report.
///
/// Each waiver entry in `waivers_json["waivers"]` has:
/// - `key`: exact uncovered key (e.g. `"branch|.tb.u_dut|dut.vhd:42:5|false"`)
/// - `rationale`: non-empty justification string
/// - `author`: optional reviewer / engineer identifier
/// - `file` + `source_sha256`: optional SHA-256 integrity binding; if present, verified against
///   the file on disk and rejected if the source file has been modified since the waiver was signed!
pub fn apply_coverage_waivers(rep: &Json, waivers_json: &Json) -> Result<Json, String> {
    let Some(waiver_arr) = waivers_json.get("waivers").and_then(Json::as_array) else {
        return Err("waiver file must contain a top-level `waivers` array".to_owned());
    };
    let mut waiver_map: HashMap<String, Json> = HashMap::new();
    for (idx, w) in waiver_arr.iter().enumerate() {
        let Some(key) = w.get("key").and_then(Json::as_str).filter(|s| !s.is_empty()) else {
            return Err(format!("waiver #{idx} missing non-empty `key`"));
        };
        let Some(rationale) = w
            .get("rationale")
            .and_then(Json::as_str)
            .filter(|s| !s.trim().is_empty())
        else {
            return Err(format!("waiver `{key}` missing non-empty `rationale`"));
        };
        if let Some(expected_hash) = w.get("source_sha256").and_then(Json::as_str) {
            let Some(file_path) = w.get("file").and_then(Json::as_str) else {
                return Err(format!(
                    "waiver `{key}` specifies `source_sha256` without `file`"
                ));
            };
            let actual_hash = forkline_base::sha256_file(std::path::Path::new(file_path))
                .map_err(|e| format!("waiver `{key}` cannot hash `{file_path}`: {e}"))?;
            if !actual_hash.eq_ignore_ascii_case(expected_hash.trim()) {
                return Err(format!(
                    "stale coverage waiver `{key}`: `{file_path}` SHA-256 mismatch (expected {expected_hash}, actual {actual_hash})"
                ));
            }
        }
        let author = w.get("author").and_then(Json::as_str).unwrap_or("unspecified");
        waiver_map.insert(
            key.to_owned(),
            Json::obj(vec![
                ("key", Json::from(key)),
                ("rationale", Json::from(rationale)),
                ("author", Json::from(author)),
                (
                    "source_sha256",
                    w.get("source_sha256").cloned().unwrap_or(Json::Null),
                ),
            ]),
        );
    }

    let mut remaining_uncovered = Vec::new();
    let mut applied_waivers = Vec::new();
    if let Some(unc) = rep.get("uncovered").and_then(Json::as_array) {
        for item in unc {
            let key = item.get("key").and_then(Json::as_str).unwrap_or("");
            if let Some(w) = waiver_map.get(key) {
                applied_waivers.push(Json::obj(vec![
                    ("item", item.clone()),
                    ("waiver", w.clone()),
                ]));
            } else {
                remaining_uncovered.push(item.clone());
            }
        }
    }

    let mut out = rep.clone();
    out = with_field(out, "uncovered", Json::Array(remaining_uncovered));
    out = with_field(out, "waived_count", Json::from(applied_waivers.len()));
    out = with_field(out, "waived", Json::Array(applied_waivers));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exports_lcov_cobertura_and_enforces_sha256_coverage_waivers() {
        let tmp = std::env::temp_dir().join("forkline_waiver_test.vhd");
        std::fs::write(&tmp, "-- dummy rtl\n").unwrap();
        let good_sha = forkline_base::sha256_file(&tmp).unwrap();
        let path_str = tmp.display().to_string();

        let cov = Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("top", Json::from("tb_demo")),
            (
                "summary",
                Json::obj(vec![
                    ("statements", metric_json(1, 2)),
                    ("branches", metric_json(1, 2)),
                ]),
            ),
            (
                "statements",
                Json::Array(vec![
                    Json::obj(vec![
                        ("key", Json::from("stmt|tb|a:10:1")),
                        ("file", Json::from(path_str.clone())),
                        ("line", Json::UInt(10)),
                        ("hits", Json::UInt(5)),
                    ]),
                    Json::obj(vec![
                        ("key", Json::from("stmt|tb|a:12:1")),
                        ("file", Json::from(path_str.clone())),
                        ("line", Json::UInt(12)),
                        ("hits", Json::UInt(0)),
                    ]),
                ]),
            ),
            (
                "branches",
                Json::Array(vec![Json::obj(vec![
                    ("key", Json::from("branch|tb|a:11:1|false")),
                    ("file", Json::from(path_str.clone())),
                    ("line", Json::UInt(11)),
                    ("hits", Json::UInt(0)),
                ])]),
            ),
            (
                "uncovered",
                Json::Array(vec![Json::obj(vec![
                    ("kind", Json::from("branch")),
                    ("key", Json::from("branch|tb|a:11:1|false")),
                ])]),
            ),
        ]);

        // 1. LCOV export
        let lcov = coverage_to_lcov(&cov);
        assert!(lcov.contains("TN:tb_demo"));
        assert!(lcov.contains("DA:10,5"));
        assert!(lcov.contains("DA:12,0"));
        assert!(lcov.contains("BRDA:11,0,0,0"));
        assert!(lcov.contains("end_of_record"));

        // 2. Cobertura XML export
        let xml = coverage_to_cobertura_xml(&cov);
        assert!(xml.contains("<coverage "));
        assert!(xml.contains("line-rate=\"0.5000\""));
        assert!(xml.contains("<line number=\"10\" hits=\"5\"/>"));

        // 3. Valid SHA-256 waiver removes the uncovered item cleanly
        let good_waiver = Json::obj(vec![(
            "waivers",
            Json::Array(vec![Json::obj(vec![
                ("key", Json::from("branch|tb|a:11:1|false")),
                ("rationale", Json::from("Proven unreachable by Z3")),
                ("author", Json::from("qa")),
                ("file", Json::from(path_str.clone())),
                ("source_sha256", Json::from(good_sha)),
            ])]),
        )]);
        let waived = apply_coverage_waivers(&cov, &good_waiver).unwrap();
        assert_eq!(waived.get("waived_count").and_then(Json::as_u64), Some(1));
        assert_eq!(
            waived
                .get("uncovered")
                .and_then(Json::as_array)
                .map(|a| a.len()),
            Some(0)
        );

        // 4. Stale SHA-256 waiver MUST be rejected!
        let stale_waiver = Json::obj(vec![(
            "waivers",
            Json::Array(vec![Json::obj(vec![
                ("key", Json::from("branch|tb|a:11:1|false")),
                ("rationale", Json::from("Old hash")),
                ("file", Json::from(path_str)),
                ("source_sha256", Json::from("0000000000000000")),
            ])]),
        )]);
        let err = apply_coverage_waivers(&cov, &stale_waiver).unwrap_err();
        assert!(err.contains("stale coverage waiver"), "err: {err}");

        let _ = std::fs::remove_file(&tmp);
    }

    #[test]
    fn streaming_coverage_json_matches_in_memory_json_exactly() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cov_stream_tb is end entity;
architecture sim of cov_stream_tb is
  type t_st is (S0, S1);
  signal clk : std_logic := '0';
  signal st  : t_st := S0;
  signal cnt : unsigned(3 downto 0) := (others => '0');
begin
  clk <= not clk after 5 ns;
  process(clk)
  begin
    if rising_edge(clk) then
      cnt <= cnt + 1;
      if st = S0 then
        st <= S1;
      else
        st <= S0;
      end if;
    end if;
  end process;
end architecture;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("cov_stream.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors());
        let mut ws = forkline_sema::SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = forkline_elab::elaborate(
            &mut ws,
            &db,
            "cov_stream_tb",
            &forkline_elab::ElabOptions::new(),
        )
        .expect("elab");

        let mut sim = crate::kernel::Simulator::new(&design);
        sim.set_quiet(true);
        let plan = sim.enable_coverage(Some(&db));
        sim.run_until(100_000_000);
        let cov = sim.state.coverage.as_deref().expect("cov state");

        let expected = coverage_to_json(&design, Some(&db), &plan, cov).to_string_compact();
        let mut streamed = Vec::new();
        let summary =
            write_coverage_json(&mut streamed, &design, Some(&db), &plan, cov).expect("stream");
        let streamed_str = String::from_utf8(streamed).expect("utf8");
        let parsed_streamed = Json::parse(&streamed_str).expect("valid streamed json");
        let parsed_expected = Json::parse(&expected).expect("valid expected json");
        assert_eq!(parsed_streamed.to_string_compact(), parsed_expected.to_string_compact());
        assert!(summary.stmt_hit > 0 && summary.tog_hit > 0);
    }
}
