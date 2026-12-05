//! Backward causal slice and lockstep two-timeline diff.
//!
//! Walks [`crate::provenance::ProvenanceState`] recorded when
//! [`crate::kernel::Simulator::enable_provenance`] was used. Source locations
//! need the same [`forkline_base::SourceDb`] that elaborated the design so
//! `FileId`s match.

use std::cmp::Reverse;
use std::collections::{HashSet, VecDeque};

use forkline_elab::{AssignId, ElaboratedDesign, SigId};

use crate::kernel::Simulator;
use crate::provenance::{CausalEvent, ProvenanceState, WriteKind, NO_ASSIGN};

#[derive(Clone, Debug)]
pub struct SliceHop {
    pub time_fs: u64,
    pub delta: u32,
    pub path: String,
    pub value: Option<String>,
    pub kind: WriteKind,
    pub assign: u32,
    pub file: Option<String>,
    pub line: Option<u32>,
    pub col: Option<u32>,
    pub snippet: Option<String>,
}

/// Walk the causal graph backward from `sig`.
///
/// `at_fs == None` starts at the signal's latest event. Otherwise the chain
/// starts at the latest event with `time_fs <= at_fs` (via `prev_event_for_sig`).
/// Dependencies are followed first; `prev_event_for_sig` is used only when an
/// event recorded no dependencies. Event indices are de-duplicated. `max_hops`
/// of 0 means 64.
///
/// `value` is [`Simulator::read_signal_str`] only for hops whose event time is
/// the simulator's current `now_fs`. Earlier hops leave `value` as `None`
/// because the value trace is not stored on the event.
pub fn backward_slice(
    design: &ElaboratedDesign,
    db: Option<&forkline_base::SourceDb>,
    sim: &Simulator<'_>,
    sig: SigId,
    at_fs: Option<u64>,
    max_hops: usize,
) -> Result<Vec<SliceHop>, String> {
    let prov = sim
        .state
        .provenance
        .as_deref()
        .ok_or_else(|| "provenance is not enabled".to_owned())?;
    let max_hops = if max_hops == 0 { 64 } else { max_hops };
    let Some(start) = event_at(prov, sig, at_fs) else {
        return Ok(Vec::new());
    };

    let mut hops = Vec::new();
    let mut seen = HashSet::new();
    let mut queue = VecDeque::new();
    queue.push_back(start);

    while let Some(idx) = queue.pop_front() {
        if hops.len() >= max_hops {
            break;
        }
        if !seen.insert(idx) {
            continue;
        }
        let Some(ev) = prov.event(idx) else {
            continue;
        };
        hops.push(hop_from_event(design, db, sim, ev));
        let deps = prov.deps(ev);
        if deps.is_empty() {
            if ev.prev_event_for_sig != NO_ASSIGN {
                queue.push_back(ev.prev_event_for_sig);
            }
        } else {
            for &dep in deps {
                if dep != NO_ASSIGN {
                    queue.push_back(dep);
                }
            }
        }
    }
    Ok(hops)
}

fn event_at(prov: &ProvenanceState, sig: SigId, at_fs: Option<u64>) -> Option<u32> {
    let mut idx = prov.last(sig).event_idx;
    if let Some(at) = at_fs {
        while let Some(ev) = prov.event(idx) {
            if ev.time_fs <= at {
                break;
            }
            idx = ev.prev_event_for_sig;
        }
    }
    if idx == NO_ASSIGN || prov.event(idx).is_none() {
        None
    } else {
        Some(idx)
    }
}

fn hop_from_event(
    design: &ElaboratedDesign,
    db: Option<&forkline_base::SourceDb>,
    sim: &Simulator<'_>,
    ev: &CausalEvent,
) -> SliceHop {
    let path = design.signal(ev.sig).path.clone();
    let value = if ev.time_fs == sim.state.now_fs {
        Some(sim.read_signal_str(ev.sig))
    } else {
        None
    };
    let mut hop = SliceHop {
        time_fs: ev.time_fs,
        delta: ev.delta,
        path,
        value,
        kind: ev.kind,
        assign: ev.assign,
        file: None,
        line: None,
        col: None,
        snippet: None,
    };
    if ev.assign != NO_ASSIGN
        && let Some(site) = design.assign_site(AssignId(ev.assign))
            && let Some(db) = db {
                if let Some((path, lc)) = db.location(site.span) {
                    hop.file = Some(path.display().to_string());
                    hop.line = Some(lc.line);
                    hop.col = Some(lc.col);
                }
                if let Some(file) = db.get(site.span.file) {
                    hop.snippet = Some(file.slice(site.span).to_owned());
                }
            }
    hop
}

#[derive(Clone, Debug)]
pub struct Divergence {
    pub time_fs: u64,
    pub delta: u32,
    pub sigs: Vec<SigId>,
}

/// Advance both sims to the same times until some signal's bytes differ, or
/// `stop_fs` is reached.
///
/// Both must already be provenance-enabled and at the same `now_fs` before the
/// first step after an injection. Pending delta updates (a deposit/force that
/// has not been applied yet) are settled before the next timed event.
pub fn lockstep_until_diverge(
    golden: &mut Simulator<'_>,
    other: &mut Simulator<'_>,
    stop_fs: u64,
) -> Option<Divergence> {
    if golden.state.now_fs != other.state.now_fs {
        let t = golden.state.now_fs.max(other.state.now_fs).min(stop_fs);
        step_to(golden, t);
        step_to(other, t);
    }

    for _ in 0..1_000_000 {
        if let Some(div) = divergence_now(golden, other) {
            return Some(div);
        }
        if golden.state.now_fs >= stop_fs && other.state.now_fs >= stop_fs {
            return None;
        }

        let pending = golden.state.has_pending_deltas() || other.state.has_pending_deltas();
        if pending {
            let t = golden.state.now_fs.max(other.state.now_fs);
            if t > stop_fs {
                return None;
            }
            let before = stall_key(golden, other);
            step_to(golden, t);
            step_to(other, t);
            if stall_key(golden, other) == before {
                return divergence_now(golden, other);
            }
            continue;
        }

        let next = match (next_event_time(golden), next_event_time(other)) {
            (Some(a), Some(b)) => a.min(b),
            (Some(a), None) => a,
            (None, Some(b)) => b,
            (None, None) => {
                let t = stop_fs;
                if golden.state.now_fs < t || other.state.now_fs < t {
                    step_to(golden, t);
                    step_to(other, t);
                    return divergence_now(golden, other);
                }
                return None;
            }
        };
        if next > stop_fs {
            step_to(golden, stop_fs);
            step_to(other, stop_fs);
            return divergence_now(golden, other);
        }
        let before = stall_key(golden, other);
        step_to(golden, next);
        step_to(other, next);
        if stall_key(golden, other) == before {
            return divergence_now(golden, other);
        }
    }
    divergence_now(golden, other)
}

fn step_to(sim: &mut Simulator<'_>, t: u64) {
    if !sim.state.stopped {
        sim.run_until(t);
    }
}

fn next_event_time(sim: &Simulator<'_>) -> Option<u64> {
    sim.state.queue.peek().map(|Reverse(ev)| ev.time_fs)
}

fn stall_key(golden: &Simulator<'_>, other: &Simulator<'_>) -> (u64, u64, usize, usize, bool, bool) {
    (
        golden.state.now_fs,
        other.state.now_fs,
        golden.state.delta_updates.len() + golden.state.packed_updates.len(),
        other.state.delta_updates.len() + other.state.packed_updates.len(),
        golden.state.stopped,
        other.state.stopped,
    )
}

fn divergence_now(golden: &Simulator<'_>, other: &Simulator<'_>) -> Option<Divergence> {
    let design = golden.design;
    let mut sigs = Vec::new();
    let n = design.signals.len().min(other.design.signals.len());
    for i in 0..n {
        let sig = SigId(i as u32);
        if golden.state.sig_bytes(design, sig) != other.state.sig_bytes(other.design, sig) {
            sigs.push(sig);
        }
    }
    if sigs.is_empty() {
        return None;
    }
    let time_fs = other.state.now_fs;
    let mut delta = other.state.delta;
    if let Some(prov) = other.state.provenance.as_deref() {
        for &sig in &sigs {
            let lw = prov.last(sig);
            if lw.event_idx != NO_ASSIGN && lw.time_fs == time_fs {
                delta = delta.min(lw.delta);
            }
        }
    }
    Some(Divergence {
        time_fs,
        delta,
        sigs,
    })
}

/// Among diverging signals, pick the writes that introduced the mismatch.
///
/// Force and deposit events on `other` win. Otherwise a diverging signal whose
/// assignment reads (or, if the site lists none, every dependency signal) still
/// match byte-for-byte between `golden` and `other` is a root: inputs agree and
/// the output does not.
pub fn root_sites(
    design: &ElaboratedDesign,
    db: Option<&forkline_base::SourceDb>,
    golden: &Simulator<'_>,
    other: &Simulator<'_>,
    div: &Divergence,
) -> Vec<SliceHop> {
    let Some(prov) = other.state.provenance.as_deref() else {
        return Vec::new();
    };
    let mut forced = Vec::new();
    let mut structural = Vec::new();
    for &sig in &div.sigs {
        let lw = prov.last(sig);
        let Some(ev) = prov.event(lw.event_idx) else {
            continue;
        };
        if matches!(ev.kind, WriteKind::Force | WriteKind::Deposit) {
            forced.push(hop_from_event(design, db, other, ev));
        } else if inputs_still_match(design, golden, other, prov, ev) {
            structural.push(hop_from_event(design, db, other, ev));
        }
    }
    if !forced.is_empty() {
        forced
    } else {
        structural
    }
}

/// Diff two provenance-enabled states that have ALREADY diverged (e.g., two MCP
/// branches after stepping past an injection). Scans their recorded event logs
/// to find the earliest causal divergence and its root hop(s).
pub fn diff_recorded_states(
    design: &ElaboratedDesign,
    db: Option<&forkline_base::SourceDb>,
    left: &Simulator<'_>,
    right: &Simulator<'_>,
) -> Option<(Divergence, Vec<SliceHop>)> {
    if let (Some(l_prov), Some(r_prov)) = (
        left.state.provenance.as_deref(),
        right.state.provenance.as_deref(),
    ) {
        // Find common prefix length in event logs (CoW branches share an identical prefix!).
        let common = l_prov
            .events
            .iter()
            .zip(r_prov.events.iter())
            .take_while(|(a, b)| {
                a.sig == b.sig
                    && a.time_fs == b.time_fs
                    && a.delta == b.delta
                    && a.assign == b.assign
                    && a.kind == b.kind
            })
            .count();

        let mut earliest_key: Option<(u64, u32)> = None;
        let mut earliest_events: Vec<&CausalEvent> = Vec::new();
        for ev in &r_prov.events[common..] {
            let key = (ev.time_fs, ev.delta);
            match earliest_key {
                None => {
                    earliest_key = Some(key);
                    earliest_events.push(ev);
                }
                Some(k) if key == k => earliest_events.push(ev),
                Some(k) if key < k => {
                    earliest_key = Some(key);
                    earliest_events.clear();
                    earliest_events.push(ev);
                }
                _ => {}
            }
        }

        if let Some((time_fs, delta)) = earliest_key {
            let mut sigs = Vec::new();
            let mut forced = Vec::new();
            let mut other_roots = Vec::new();
            for ev in earliest_events {
                if !sigs.contains(&ev.sig) {
                    sigs.push(ev.sig);
                }
                let hop = hop_from_event(design, db, right, ev);
                if matches!(ev.kind, WriteKind::Force | WriteKind::Deposit) {
                    forced.push(hop);
                } else {
                    other_roots.push(hop);
                }
            }
            let roots = if !forced.is_empty() {
                forced
            } else {
                other_roots
            };
            return Some((Divergence { time_fs, delta, sigs }, roots));
        }
    }

    let div_now = divergence_now(left, right)?;
    let roots = root_sites(design, db, left, right, &div_now);
    Some((div_now, roots))
}

fn inputs_still_match(
    design: &ElaboratedDesign,
    golden: &Simulator<'_>,
    other: &Simulator<'_>,
    prov: &ProvenanceState,
    ev: &CausalEvent,
) -> bool {
    if ev.assign != NO_ASSIGN
        && let Some(site) = design.assign_site(AssignId(ev.assign))
            && !site.read_sigs.is_empty() {
                return site
                    .read_sigs
                    .iter()
                    .all(|&sig| bytes_eq(design, golden, other, sig));
            }
    let deps = prov.deps(ev);
    if deps.is_empty() {
        return true;
    }
    deps.iter().all(|&idx| match prov.event(idx) {
        Some(dep) => bytes_eq(design, golden, other, dep.sig),
        None => true,
    })
}

fn bytes_eq(design: &ElaboratedDesign, golden: &Simulator<'_>, other: &Simulator<'_>, sig: SigId) -> bool {
    if design.signal(sig).state_bytes == 0 {
        return true;
    }
    golden.state.sig_bytes(golden.design, sig) == other.state.sig_bytes(other.design, sig)
}

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::SourceDb;
    use forkline_elab::{ElabOptions, elaborate};
    use forkline_sema::SemaWorkspace;

    #[test]
    fn slice_and_diff_pinpoint_injected_register_and_rtl_line() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (
    clk : in std_logic;
    i_d : in std_logic_vector(7 downto 0)
  );
end entity dut;

architecture rtl of dut is
  signal r_q   : std_logic_vector(7 downto 0) := (others => '0');
  signal r_out : std_logic_vector(7 downto 0) := (others => '0');
begin
  process(clk)
  begin
    if rising_edge(clk) then
      r_q <= i_d;
      r_out <= r_q;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb is
end entity tb;

architecture sim of tb is
  signal clk : std_logic := '0';
  signal i_d : std_logic_vector(7 downto 0) := (others => '0');
begin
  clk <= not clk after 5 ns;
  u_dut : entity work.dut port map (clk => clk, i_d => i_d);

  process
  begin
    i_d <= "10101010";
    wait;
  end process;
end architecture sim;
"#;
        let assign_line = src
            .lines()
            .position(|l| l.contains("r_out <= r_q"))
            .expect("r_out assignment") as u32
            + 1;

        let mut db = SourceDb::new();
        let fid = db.add_file("tb.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb", &ElabOptions::new()).expect("elab");

        let r_q = *design
            .path_to_sig
            .get(".tb.u_dut.r_q")
            .expect("r_q path");
        let r_out = *design
            .path_to_sig
            .get(".tb.u_dut.r_out")
            .expect("r_out path");

        let mut golden = Simulator::new(&design);
        golden.set_quiet(true);
        golden.enable_provenance();
        golden.run_until(15_000_000);

        let mut other = Simulator::new(&design);
        other.set_quiet(true);
        other.enable_provenance();
        other.run_until(15_000_000);

        let flipped = other.inject_bit_flip(r_q, 0, false);
        assert!(flipped.is_some(), "bit 0 of r_q must be a 0/1 to flip");

        let div = lockstep_until_diverge(&mut golden, &mut other, 40_000_000)
            .expect("injection must diverge before 40 ns");
        assert!(
            div.sigs.contains(&r_q),
            "diverging sigs missing r_q: {:?}",
            div.sigs
                .iter()
                .map(|s| design.signal(*s).path.clone())
                .collect::<Vec<_>>()
        );

        let roots = root_sites(&design, Some(&db), &golden, &other, &div);
        assert!(
            roots.iter().any(|h| h.path.ends_with("r_q")),
            "root sites: {:?}",
            roots.iter().map(|h| &h.path).collect::<Vec<_>>()
        );

        if golden.state.now_fs < 40_000_000 {
            golden.run_until(40_000_000);
        }
        if other.state.now_fs < 40_000_000 {
            other.run_until(40_000_000);
        }

        let chain = backward_slice(&design, Some(&db), &other, r_out, None, 64)
            .expect("slice");
        assert!(!chain.is_empty(), "backward slice of r_out is empty");
        assert!(
            chain.iter().any(|h| h.path.ends_with("r_q")),
            "slice paths: {:?}",
            chain.iter().map(|h| (&h.path, h.kind, h.line)).collect::<Vec<_>>()
        );

        let r_out_hop = chain.iter().find(|h| {
            h.path.ends_with("r_out") && h.kind == WriteKind::Normal && h.assign != NO_ASSIGN
        });
        if let Some(hop) = r_out_hop {
            assert_eq!(hop.line, Some(assign_line), "hop {hop:?}");
            assert!(hop.col.unwrap_or(0) > 0, "hop {hop:?}");
            let site = design
                .assign_site(AssignId(hop.assign))
                .expect("assign site");
            let (_path, lc) = db.location(site.span).expect("location");
            assert_eq!(lc.line, assign_line);
            assert_eq!(hop.col, Some(lc.col));
            let snippet = db.get(site.span.file).unwrap().slice(site.span);
            assert!(
                snippet.contains("r_out") && snippet.contains("r_q"),
                "snippet {snippet:?} does not cover r_out <= r_q"
            );
        }
    }
}
