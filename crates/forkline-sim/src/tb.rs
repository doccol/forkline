//! First-class native Rust Custom Testbench SDK (`ForklineTb`).
//!
//! Allows writing ultra-fast, compiled Rust testbenches directly against VHDL-2008 RTL
//! with zero FFI overhead, CoW timeline snapshots/branching, fault injection, X-guard,
//! and live coverage collection.

use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use forkline_base::{Json, SourceDb};
use forkline_elab::{ElabOptions, ElaboratedDesign, SigId, elaborate};
use forkline_sema::SemaWorkspace;

use crate::bytecode::CompiledProgram;
use crate::coverage::{CoveragePlan, coverage_to_json};
use crate::kernel::{SimPlan, SimScratch, Simulator};
use crate::state::SimState;
use crate::value::{Logic9, SimVal, decode_signal_with_interner, encode_signal};

/// Self-contained compiled Rust testbench harness driving a VHDL-2008 entity.
pub struct ForklineTb {
    db: SourceDb,
    design: ElaboratedDesign,
    plan: Arc<SimPlan>,
    cov_plan: Option<Arc<CoveragePlan>>,
    cov_bc: Option<Arc<CompiledProgram>>,
    state: Option<SimState>,
    scratch: Option<SimScratch>,
    snapshots: HashMap<String, SimState>,
    quiet: bool,
}

impl ForklineTb {
    /// Load, analyze, elaborate, and initialize a VHDL design from in-memory source text.
    pub fn from_source(src: &str, top: &str, opts: &ElabOptions) -> Result<Self, String> {
        let mut db = SourceDb::new();
        let fid = db.add_file("inline.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        if parsed.diags.has_errors() {
            let msg = parsed
                .diags
                .items()
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
                .join("\n");
            return Err(msg);
        }
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, top, opts).map_err(|diags| {
            diags
                .items()
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
                .join("\n")
        })?;
        Ok(Self::from_elaborated(db, design))
    }

    /// Load, analyze, elaborate, and initialize a VHDL design from one or more file paths.
    pub fn from_files(
        files: &[impl AsRef<Path>],
        top: &str,
        opts: &ElabOptions,
    ) -> Result<Self, String> {
        let mut db = SourceDb::new();
        let mut ws = SemaWorkspace::new();
        for p in files {
            let fid = db
                .load_file(p.as_ref())
                .map_err(|e| format!("failed to load {}: {e}", p.as_ref().display()))?;
            let src = db.get(fid).unwrap().text.clone();
            let parsed = forkline_syntax::parse(fid, &src);
            if parsed.diags.has_errors() {
                let msg = parsed
                    .diags
                    .items()
                    .iter()
                    .map(|d| d.message.clone())
                    .collect::<Vec<_>>()
                    .join("\n");
                return Err(msg);
            }
            ws.add_parsed_file("work", &parsed.tree, &src);
        }
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, top, opts).map_err(|diags| {
            diags
                .items()
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
                .join("\n")
        })?;
        Ok(Self::from_elaborated(db, design))
    }

    fn from_elaborated(db: SourceDb, design: ElaboratedDesign) -> Self {
        let plan = SimPlan::build(&design);
        let mut sim = Simulator::with_plan(&design, Arc::clone(&plan));
        sim.set_quiet(true);
        let (state, scratch) = sim.into_state_and_scratch();
        Self {
            db,
            design,
            plan,
            cov_plan: None,
            cov_bc: None,
            state: Some(state),
            scratch: Some(scratch),
            snapshots: HashMap::new(),
            quiet: true,
        }
    }

    #[inline]
    fn state_ref(&self) -> &SimState {
        self.state.as_ref().expect("ForklineTb state must be present")
    }

    /// Enable live statement/branch/FSM/toggle coverage collection on this session.
    pub fn enable_coverage(&mut self) -> &mut Self {
        let state = self.state.take().expect("ForklineTb state must be present");
        let scratch = self.scratch.take().unwrap_or_default();
        let mut sim = Simulator::from_state_with_scratch(
            &self.design,
            Arc::clone(&self.plan),
            state,
            scratch,
        );
        let cp = sim.enable_coverage(Some(&self.db));
        let cbc = sim.coverage_bytecode().cloned();
        let (next_state, next_scratch) = sim.into_state_and_scratch();
        self.state = Some(next_state);
        self.scratch = Some(next_scratch);
        self.cov_plan = Some(cp);
        self.cov_bc = cbc;
        self
    }

    pub fn set_quiet(&mut self, quiet: bool) -> &mut Self {
        self.quiet = quiet;
        self
    }

    pub fn design(&self) -> &ElaboratedDesign {
        &self.design
    }

    pub fn now_fs(&self) -> u64 {
        self.state_ref().now_fs
    }

    /// Resolve a signal by relative name (e.g. `"i_clk"`) or full hierarchical path (`".dut.r_cnt"`).
    pub fn sig(&self, name: &str) -> Result<SigId, String> {
        let low = name.trim().to_ascii_lowercase();
        let cands = [
            low.clone(),
            format!(".{low}"),
            format!(".{}.{low}", self.design.top_name),
        ];
        for c in &cands {
            if let Some(&sid) = self.design.path_to_sig.get(c) {
                return Ok(sid);
            }
        }
        Err(format!("signal `{name}` not found in `{}`", self.design.top_name))
    }

    fn with_sim<R>(&mut self, f: impl FnOnce(&mut Simulator<'_>) -> R) -> R {
        let state = self.state.take().expect("ForklineTb state must be present");
        let scratch = self.scratch.take().unwrap_or_default();
        let mut sim = Simulator::from_state_with_scratch(
            &self.design,
            Arc::clone(&self.plan),
            state,
            scratch,
        );
        if let (Some(cp), Some(cbc)) = (&self.cov_plan, &self.cov_bc) {
            sim.attach_precompiled_coverage(Arc::clone(cp), Arc::clone(cbc));
        }
        sim.set_quiet(self.quiet);
        let res = f(&mut sim);
        let (next_state, next_scratch) = sim.into_state_and_scratch();
        self.state = Some(next_state);
        self.scratch = Some(next_scratch);
        res
    }

    fn encode_bits(&self, sid: SigId, bits: &str) -> crate::value::SmallBytes {
        let info = self.design.signal(sid);
        let val = if bits.len() == 1 {
            Logic9::from_char(bits.chars().next().unwrap())
                .map(SimVal::Logic)
                .unwrap_or_else(|| SimVal::Str(bits.to_owned()))
        } else {
            SimVal::from_bin_str(bits, info.is_signed)
                .unwrap_or_else(|| SimVal::Str(bits.to_owned()))
        };
        encode_signal(info, &val)
    }

    /// Deposit an integer value onto a pre-resolved [`SigId`] (zero string lookup).
    pub fn set_int_id(&mut self, sid: SigId, value: i64) {
        let bytes = encode_signal(self.design.signal(sid), &SimVal::Int(value));
        self.with_sim(|s| s.deposit_signal(sid, bytes));
    }

    /// Deposit an integer value onto `name`.
    pub fn set_int(&mut self, name: &str, value: i64) -> Result<(), String> {
        let sid = self.sig(name)?;
        self.set_int_id(sid, value);
        Ok(())
    }

    /// Deposit a binary/9-state string onto a pre-resolved [`SigId`].
    pub fn set_bits_id(&mut self, sid: SigId, bits: &str) {
        let bytes = self.encode_bits(sid, bits);
        self.with_sim(|s| s.deposit_signal(sid, bytes));
    }

    /// Deposit a binary/9-state string (`"1"`, `"0"`, `"1010"`, `"Z"`, etc.) onto `name`.
    pub fn set_bits(&mut self, name: &str, bits: &str) -> Result<(), String> {
        let sid = self.sig(name)?;
        self.set_bits_id(sid, bits);
        Ok(())
    }

    /// Force a pre-resolved [`SigId`] to `bits` until [`Self::release_id`].
    pub fn force_bits_id(&mut self, sid: SigId, bits: &str) {
        let bytes = self.encode_bits(sid, bits);
        self.with_sim(|s| s.force_signal(sid, bytes, None));
    }

    /// Force a signal to `bits` until [`Self::release`].
    pub fn force_bits(&mut self, name: &str, bits: &str) -> Result<(), String> {
        let sid = self.sig(name)?;
        self.force_bits_id(sid, bits);
        Ok(())
    }

    /// Release any active force on a pre-resolved [`SigId`].
    pub fn release_id(&mut self, sid: SigId) {
        self.with_sim(|s| s.release_signal(sid));
    }

    /// Release any active force on `name` (restoring the driven value).
    pub fn release(&mut self, name: &str) -> Result<(), String> {
        let sid = self.sig(name)?;
        self.release_id(sid);
        Ok(())
    }

    /// Read a pre-resolved [`SigId`]'s current integer value (or `None` if X/U/Z).
    pub fn get_int_id(&self, sid: SigId) -> Option<i64> {
        let info = self.design.signal(sid);
        let raw = self.state_ref().sig_bytes(&self.design, sid);
        decode_signal_with_interner(info, raw, &self.design.interner).to_int()
    }

    /// Read a signal's current integer value (or `None` if it contains X/U/Z).
    pub fn get_int(&self, name: &str) -> Result<Option<i64>, String> {
        let sid = self.sig(name)?;
        Ok(self.get_int_id(sid))
    }

    /// Read a pre-resolved [`SigId`]'s current 9-state bitstring representation.
    pub fn get_bits_id(&self, sid: SigId) -> String {
        let info = self.design.signal(sid);
        let raw = self.state_ref().sig_bytes(&self.design, sid);
        decode_signal_with_interner(info, raw, &self.design.interner).to_bit_string()
    }

    /// Read a signal's current 9-state bitstring representation.
    pub fn get_bits(&self, name: &str) -> Result<String, String> {
        let sid = self.sig(name)?;
        Ok(self.get_bits_id(sid))
    }

    /// Settle all pending delta cycles at `now_fs`.
    pub fn settle(&mut self) -> Vec<SigId> {
        self.with_sim(|s| s.settle_current_deltas())
    }

    /// Advance simulation time by `delta_fs` femtoseconds.
    pub fn step_fs(&mut self, delta_fs: u64) -> u64 {
        let target = self.state_ref().now_fs.saturating_add(delta_fs);
        self.with_sim(|s| s.run_until(target));
        self.state_ref().now_fs
    }

    /// Advance simulation time by `delta_ns` nanoseconds.
    pub fn step_ns(&mut self, delta_ns: u64) -> u64 {
        self.step_fs(delta_ns.saturating_mul(1_000_000))
    }

    /// Drive `cycles` full low->high clock cycles on a pre-resolved clock [`SigId`]
    /// inside a single zero-clone simulator activation.
    pub fn tick_clock_id(&mut self, clk: SigId, cycles: usize, half_period_ns: u64) -> u64 {
        if cycles == 0 {
            return self.state_ref().now_fs;
        }
        let half_fs = half_period_ns.saturating_mul(1_000_000);
        let low_bytes = self.encode_bits(clk, "0");
        let high_bytes = self.encode_bits(clk, "1");
        self.with_sim(|s| {
            for _ in 0..cycles {
                s.deposit_signal(clk, low_bytes.clone());
                let t1 = s.state.now_fs.saturating_add(half_fs);
                s.run_until(t1);
                s.deposit_signal(clk, high_bytes.clone());
                let t2 = s.state.now_fs.saturating_add(half_fs);
                s.run_until(t2);
            }
            s.state.now_fs
        })
    }

    /// Drive `cycles` full low->high clock cycles on `clk` with the given half-period in ns.
    pub fn tick_clock(&mut self, clk: &str, cycles: usize, half_period_ns: u64) -> Result<u64, String> {
        let sid = self.sig(clk)?;
        Ok(self.tick_clock_id(sid, cycles, half_period_ns))
    }

    /// Batched cycle-accurate vector execution inside a single zero-clone simulator call:
    /// on each cycle `c`, deposits `inputs[k].1[c]` onto `inputs[k].0`, ticks `clk` low->high
    /// with `half_period_ns`, and captures every `outputs[m]` as `Option<i64>`.
    /// Returns a vector of shape `[outputs.len()][n_cycles]`.
    pub fn run_cycles_batch(
        &mut self,
        clk: SigId,
        half_period_ns: u64,
        inputs: &[(SigId, &[i64])],
        outputs: &[SigId],
    ) -> Vec<Vec<Option<i64>>> {
        let n_cycles = inputs.iter().map(|(_, s)| s.len()).min().unwrap_or(0);
        let mut traces: Vec<Vec<Option<i64>>> = outputs
            .iter()
            .map(|_| Vec::with_capacity(n_cycles))
            .collect();
        if n_cycles == 0 {
            return traces;
        }
        let half_fs = half_period_ns.saturating_mul(1_000_000);
        let low_bytes = self.encode_bits(clk, "0");
        let high_bytes = self.encode_bits(clk, "1");
        self.with_sim(|s| {
            for c in 0..n_cycles {
                for &(in_sid, vals) in inputs {
                    let bytes = encode_signal(s.design.signal(in_sid), &SimVal::Int(vals[c]));
                    s.deposit_signal(in_sid, bytes);
                }
                s.deposit_signal(clk, low_bytes.clone());
                let t1 = s.state.now_fs.saturating_add(half_fs);
                s.run_until(t1);
                s.deposit_signal(clk, high_bytes.clone());
                let t2 = s.state.now_fs.saturating_add(half_fs);
                s.run_until(t2);
                for (oi, &out_sid) in outputs.iter().enumerate() {
                    let info = s.design.signal(out_sid);
                    let raw = s.state.sig_bytes(s.design, out_sid);
                    traces[oi].push(
                        decode_signal_with_interner(info, raw, &s.design.interner).to_int(),
                    );
                }
            }
        });
        traces
    }

    /// Save a named CoW timeline snapshot.
    pub fn snapshot(&mut self, tag: &str) {
        self.snapshots.insert(tag.to_owned(), self.state_ref().clone());
    }

    /// Restore a previously saved CoW timeline snapshot.
    pub fn restore(&mut self, tag: &str) -> Result<(), String> {
        let snap = self
            .snapshots
            .get(tag)
            .cloned()
            .ok_or_else(|| format!("snapshot `{tag}` not found"))?;
        self.state = Some(snap);
        Ok(())
    }

    /// Execute `f` inside an isolated CoW branch, automatically restoring the pre-branch state.
    pub fn branch<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.state_ref().clone();
        let res = f(self);
        self.state = Some(saved);
        res
    }

    /// Inject a single-bit SEU (`force=false`) or stuck-at fault (`force=true`) on `name[bit_lsb]`.
    pub fn inject_bit_flip(
        &mut self,
        name: &str,
        bit_lsb: usize,
        force: bool,
    ) -> Result<Option<(char, char)>, String> {
        let sid = self.sig(name)?;
        Ok(self.with_sim(|s| s.inject_bit_flip(sid, bit_lsb, force)))
    }

    /// Return `(path, bitstring)` for every signal currently holding `U`/`X`/`W`/`-`.
    pub fn xguard(&self, filter: Option<&str>) -> Vec<(String, String)> {
        let filter_low = filter.map(|s| s.to_ascii_lowercase());
        let state = self.state_ref();
        let mut out = Vec::new();
        for (idx, info) in self.design.signals.iter().enumerate() {
            if let Some(ref f) = filter_low
                && !info.path.to_ascii_lowercase().contains(f) {
                    continue;
                }
            let raw = state.sig_bytes(&self.design, SigId(idx as u32));
            let val = decode_signal_with_interner(info, raw, &self.design.interner);
            if val.has_unknown_logic() {
                out.push((info.path.clone(), val.to_bit_string()));
            }
        }
        out
    }

    /// Export structured live coverage JSON if [`Self::enable_coverage`] was called.
    pub fn coverage_json(&self) -> Option<Json> {
        let (Some(cp), Some(cs)) = (self.cov_plan.as_ref(), self.state_ref().coverage.as_deref()) else {
            return None;
        };
        Some(coverage_to_json(&self.design, Some(&self.db), cp, cs))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_native_tb_sdk_branch_fault_xguard_and_coverage() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity acc is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_inc : in  unsigned(7 downto 0);
    o_sum : out unsigned(7 downto 0)
  );
end entity acc;

architecture rtl of acc is
  signal r_sum : unsigned(7 downto 0) := (others => '0');
begin
  o_sum <= r_sum;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_sum <= (others => '0');
      else
        r_sum <= r_sum + i_inc;
      end if;
    end if;
  end process;
end architecture rtl;
"#;
        let mut tb = ForklineTb::from_source(src, "acc", &ElabOptions::new()).unwrap();
        tb.enable_coverage();
        tb.set_bits("i_rst", "1").unwrap();
        tb.set_int("i_inc", 3).unwrap();
        tb.tick_clock("i_clk", 2, 5).unwrap();
        tb.set_bits("i_rst", "0").unwrap();
        tb.tick_clock("i_clk", 2, 5).unwrap();
        assert_eq!(tb.get_int("o_sum").unwrap(), Some(6));
        assert!(tb.xguard(None).is_empty());

        // Isolated CoW branch: inject SEU bit flip + continue, then verify clean rollback!
        let branch_sum = tb.branch(|b| {
            b.inject_bit_flip("r_sum", 0, false).unwrap();
            b.settle();
            assert_eq!(b.get_int("o_sum").unwrap(), Some(7));
            b.tick_clock("i_clk", 1, 5).unwrap();
            b.get_int("o_sum").unwrap()
        });
        assert_eq!(branch_sum, Some(10));
        assert_eq!(tb.get_int("o_sum").unwrap(), Some(6));

        // Verify live coverage captured statement & branch hits
        let cov = tb.coverage_json().unwrap().to_string_compact();
        assert!(cov.contains("\"statements\""));
        assert!(cov.contains("\"branches\""));
    }

    #[test]
    fn tb_xguard_handles_enum_and_record_signals_accurately() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity rec_fsm_dut is
  port (
    i_clk : in std_logic;
    i_bit : in std_logic
  );
end entity rec_fsm_dut;

architecture rtl of rec_fsm_dut is
  type t_state is (ST_WAIT_WINDOW, ST_IDLE);
  type t_pkt is record
    vld : std_logic;
    cnt : natural;
    st  : t_state;
  end record;
  signal r_pkt : t_pkt := (vld => 'U', cnt => 0, st => ST_WAIT_WINDOW);
begin
  process (i_clk)
  begin
    if rising_edge(i_clk) then
      r_pkt.vld <= i_bit;
      r_pkt.cnt <= 0;
      r_pkt.st  <= ST_WAIT_WINDOW;
    end if;
  end process;
end architecture rtl;
"#;
        let mut tb = ForklineTb::from_source(src, "rec_fsm_dut", &ElabOptions::new()).unwrap();
        assert!(
            tb.xguard(Some("r_pkt")).iter().any(|(p, _)| p.contains("r_pkt")),
            "expected r_pkt with vld='U' to be reported by xguard"
        );
        tb.set_bits("i_bit", "0").unwrap();
        tb.tick_clock("i_clk", 1, 5).unwrap();
        assert!(
            tb.xguard(None).is_empty(),
            "expected clean xguard on settled enum+natural record, got {:?}",
            tb.xguard(None)
        );
    }

    #[test]
    fn tb_zero_clone_sig_handles_batched_cycles_and_deposit_dedup() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity batch_acc is
  port (
    i_clk : in  std_logic;
    i_inc : in  unsigned(7 downto 0);
    o_sum : out unsigned(7 downto 0)
  );
end entity batch_acc;

architecture rtl of batch_acc is
  signal r_sum : unsigned(7 downto 0) := (others => '0');
begin
  o_sum <= r_sum;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_sum <= r_sum + i_inc;
    end if;
  end process;
end architecture rtl;
"#;
        let mut tb = ForklineTb::from_source(src, "batch_acc", &ElabOptions::new()).unwrap();
        let clk = tb.sig("i_clk").unwrap();
        let inc = tb.sig("i_inc").unwrap();
        let sum = tb.sig("o_sum").unwrap();

        // Repeated same-time deposits must coalesce in O(1) to the last value (5).
        for v in 1..=5 {
            tb.set_int_id(inc, v);
        }
        assert!(
            tb.state_ref().delta_updates.len() <= 1,
            "expected O(1) deposit coalescing, got {} pending deltas",
            tb.state_ref().delta_updates.len()
        );
        tb.tick_clock_id(clk, 1, 5);
        assert_eq!(tb.get_int_id(sum), Some(5));

        // Batched vector execution across 4 cycles in a single zero-clone call.
        let incs = [1i64, 2, 3, 4];
        let traces = tb.run_cycles_batch(clk, 5, &[(inc, &incs)], &[sum]);
        assert_eq!(traces.len(), 1);
        assert_eq!(traces[0], vec![Some(6), Some(8), Some(11), Some(15)]);
        assert_eq!(tb.get_int_id(sum), Some(15));
    }
}
