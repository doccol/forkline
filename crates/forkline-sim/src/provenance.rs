//! Optional causal provenance. Absent (`SimState.provenance == None`) costs one
//! null pointer and does no recording. When present, events and the dependency
//! pool are `Arc` so a CoW snapshot shares them until the next `record`.
//!
//! The log is bounded by [`RING_CAP`]. Hitting the cap clears `events` and
//! `dep_pool` and sets every `last_write.event_idx` to [`NO_ASSIGN`] before the
//! new event is stored. Callers cannot walk a dependency slice across that
//! reset; indices from before the clear are stale.

use std::sync::Arc;

use forkline_elab::SigId;

pub const NO_ASSIGN: u32 = u32::MAX;
pub const RING_CAP: usize = 262_144;

#[derive(Copy, Clone, Debug)]
pub struct LastWrite {
    /// [`NO_ASSIGN`] means the value is initial, or a force/deposit with no site.
    pub assign: u32,
    pub time_fs: u64,
    pub delta: u32,
    /// Index into [`ProvenanceState::events`], or [`NO_ASSIGN`] if none.
    pub event_idx: u32,
}

impl Default for LastWrite {
    fn default() -> Self {
        Self {
            assign: NO_ASSIGN,
            time_fs: 0,
            delta: 0,
            event_idx: NO_ASSIGN,
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum WriteKind {
    Normal,
    Force,
    Deposit,
    PortLink,
}

#[derive(Copy, Clone, Debug)]
pub struct CausalEvent {
    pub sig: SigId,
    pub assign: u32,
    pub time_fs: u64,
    pub delta: u32,
    pub prev_event_for_sig: u32,
    pub dep_start: u32,
    pub dep_len: u16,
    pub kind: WriteKind,
}

#[derive(Clone, Debug)]
pub struct ProvenanceState {
    pub last_write: Vec<LastWrite>,
    /// CoW: clone increments the Arc; `record` must `make_mut` before append.
    pub events: Arc<Vec<CausalEvent>>,
    pub dep_pool: Arc<Vec<u32>>,
}

impl ProvenanceState {
    pub fn new(n_sigs: usize) -> Self {
        Self {
            last_write: vec![LastWrite::default(); n_sigs],
            events: Arc::new(Vec::new()),
            dep_pool: Arc::new(Vec::new()),
        }
    }

    /// Append a causal event. `dep_event_idxs` are event indices of dynamic
    /// upstream writes. Returns the new event index.
    ///
    /// If `events.len()` is already [`RING_CAP`], this clears the log and
    /// invalidates stored event indices, then records `this` event at index 0.
    pub fn record(
        &mut self,
        sig: SigId,
        assign: u32,
        time_fs: u64,
        delta: u32,
        kind: WriteKind,
        dep_event_idxs: &[u32],
    ) -> u32 {
        if self.events.len() >= RING_CAP {
            Arc::make_mut(&mut self.events).clear();
            Arc::make_mut(&mut self.dep_pool).clear();
            for lw in &mut self.last_write {
                lw.event_idx = NO_ASSIGN;
            }
        }

        let sig_i = sig.0 as usize;
        if self.last_write.len() <= sig_i {
            self.last_write.resize(sig_i + 1, LastWrite::default());
        }
        let prev = self.last_write[sig_i].event_idx;

        let dep_len = u16::try_from(dep_event_idxs.len()).unwrap_or(u16::MAX);
        let stored = &dep_event_idxs[..dep_len as usize];
        let dep_start = {
            let pool = Arc::make_mut(&mut self.dep_pool);
            let start = pool.len() as u32;
            pool.extend_from_slice(stored);
            start
        };

        let ev = CausalEvent {
            sig,
            assign,
            time_fs,
            delta,
            prev_event_for_sig: prev,
            dep_start,
            dep_len,
            kind,
        };
        let events = Arc::make_mut(&mut self.events);
        let idx = events.len() as u32;
        events.push(ev);

        let slot = &mut self.last_write[sig_i];
        slot.assign = assign;
        slot.time_fs = time_fs;
        slot.delta = delta;
        slot.event_idx = idx;
        idx
    }

    pub fn last(&self, sig: SigId) -> LastWrite {
        self.last_write
            .get(sig.0 as usize)
            .copied()
            .unwrap_or_default()
    }

    pub fn event(&self, idx: u32) -> Option<&CausalEvent> {
        if idx == NO_ASSIGN {
            return None;
        }
        self.events.get(idx as usize)
    }

    pub fn deps(&self, ev: &CausalEvent) -> &[u32] {
        let start = ev.dep_start as usize;
        let end = start.saturating_add(ev.dep_len as usize);
        self.dep_pool.get(start..end).unwrap_or(&[])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn provenance_record_and_prev_link() {
        let mut p = ProvenanceState::new(2);
        let a = p.record(SigId(0), 7, 10, 1, WriteKind::Normal, &[]);
        let b = p.record(SigId(0), 8, 20, 2, WriteKind::Normal, &[a]);
        assert_eq!(a, 0);
        assert_eq!(b, 1);
        assert_eq!(p.last(SigId(0)).event_idx, b);
        let ev = p.event(1).expect("second event");
        assert_eq!(ev.prev_event_for_sig, a);
        assert_eq!(p.deps(ev), &[a]);
        assert!(p.event(NO_ASSIGN).is_none());
        assert_eq!(p.last(SigId(1)).event_idx, NO_ASSIGN);
    }

    #[test]
    fn provenance_clone_is_cow() {
        let mut p = ProvenanceState::new(1);
        p.record(SigId(0), 1, 0, 0, WriteKind::Force, &[]);
        let mut q = p.clone();
        q.record(SigId(0), 2, 5, 1, WriteKind::Deposit, &[0]);
        assert_eq!(p.events.len(), 1);
        assert_eq!(q.events.len(), 2);
        assert_eq!(p.last(SigId(0)).event_idx, 0);
        assert_eq!(q.last(SigId(0)).event_idx, 1);
        assert_eq!(q.deps(q.event(1).unwrap()), &[0]);
        assert!(p.dep_pool.is_empty());
    }
}
