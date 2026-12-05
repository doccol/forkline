pub mod aot;
pub mod bytecode;
pub mod cert;
pub mod chaos;
pub mod coverage;
pub mod eval;
pub mod fault;
pub mod fix;
pub mod fst;
pub mod fuzz;
pub mod heap;
pub mod hw_replay;
pub mod kernel;
pub mod mine;
pub mod mutate;
pub mod platform;
pub mod provenance;
pub mod slice;
pub mod state;
pub mod tb;
pub mod tbf;
pub mod value;
pub mod wave;
pub mod why;

pub use bytecode::{ProcCompileOutcome, VmStats};
pub use heap::{AccessHeap, AccessId, FileMode, FileTable, ProtObjId, ProtectedObj, ProtectedStore};
pub use tbf::{
    TBF_ABI_CAPS_ALL, TBF_ABI_VERSION, TbfRuntime, format_tbf_abi_discovery, monotonic_wall_ns,
};

pub use coverage::{
    BranchKind, BranchPoint, CoveragePlan, CoverageState, CoverageSummary, FsmEdgePoint, StmtPoint,
    TogglePoint, apply_coverage_waivers, coverage_to_cobertura_xml, coverage_to_json,
    coverage_to_lcov, merge_coverage_reports, write_coverage_json,
};

pub use provenance::{CausalEvent, LastWrite, ProvenanceState, WriteKind, NO_ASSIGN};
pub use slice::{
    Divergence, SliceHop, backward_slice, diff_recorded_states, lockstep_until_diverge, root_sites,
};

pub use aot::{AotEmission, emit_aot_c99};
pub use bytecode::CompiledProgram;
pub use chaos::{
    ChaosConfig, ChaosDivergence, ChaosReport, ChaosTarget, QualifierSpec, run_chaos_campaign,
};
pub use fault::{
    FaultCampaignReport, FaultClass, FaultCluster, FaultConfig, FaultModel, FaultRow,
    compute_structural_coi, run_cow_fault_campaign, run_cow_fault_campaign_with_plan,
    vhdl_bit_index, vhdl_signal_type_expr,
};
pub use fix::{FixConfig, FixReport, FormalPatchVerdict, VerifiedPatch, run_cegar_fix};
pub use fst::{FstWriter, WaveRingBuffer, WaveSink};
pub use fuzz::{
    FuzzConfig, FuzzFinding, FuzzFindingKind, FuzzPort, FuzzPortKind, FuzzReport, InputFrame,
    PortVal, boot_dut_cycles_snapshot, emit_fuzz_repro_vhdl, replay_finding_to_wave,
    run_cow_fuzz_campaign, snapshot_state_overrides,
};
pub use hw_replay::{
    CaptureData, CaptureSignal, HwMismatch, HwReplayConfig, HwReplayReport,
    emit_hw_replay_tb_vhdl, load_capture_file, parse_capture_json, parse_csv_capture,
    parse_vcd_capture, replay_capture_on_dut,
};
pub use kernel::{SimPlan, Simulator};
pub use mine::{
    InvariantKind, MineConfig, MineReport, MinedInvariant, emit_hw_monitor_vhdl, mine_invariants,
};
pub use mutate::{
    MutantEquivVerdict, MutantResult, MutantStatus, MutateConfig, MutateReport,
    run_mutation_campaign,
};
pub use state::{PathConfineFn, SimState, StopReason, with_default_path_confine};
pub use why::{
    CuringIntervention, WhatIfIntervention, WhatIfReport, WhatIfSignalDiff, WhyConfig, WhyReport,
    parse_signal_value_bytes, resolve_signal_path, run_whatif, run_why_root_cause,
};
pub use tb::ForklineTb;
pub use value::{Logic9, SimVal, SmallBits, SmallBytes};
pub use wave::VcdWriter;

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::SourceDb;
    use forkline_elab::{ElabOptions, elaborate};
    use forkline_sema::SemaWorkspace;

    fn elab_src(src: &str, top: &str) -> forkline_elab::ElaboratedDesign {
        let mut db = SourceDb::new();
        let fid = db.add_file("test.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab succeeds")
    }

    #[test]
    fn simulates_counter_force_release_deposit_and_cow_snapshots() {
        let src = r#"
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
        let design = elab_src(src, "tb");
        let cnt_sig = *design.path_to_sig.get(".tb.u_dut.r_cnt").unwrap();

        // 1. Run golden to 20 ns and snapshot
        let mut sim = Simulator::new(&design);
        sim.run_until(20_000_000);
        let snap = sim.snapshot();

        // 2. Finish golden -> r_cnt should count cleanly
        sim.run_until(200_000_000);
        let golden_val = sim.read_signal_str(cnt_sig);

        // 3. Fork timeline from 20 ns snapshot, flip bit 7 (MSB), resume!
        let mut branch = Simulator::from_snapshot(&design, snap);
        assert_eq!(branch.inject_bit_flip(cnt_sig, 7, false), Some(('0', '1')));
        branch.run_until(200_000_000);
        let forked_val = branch.read_signal_str(cnt_sig);

        assert_ne!(golden_val, forked_val);
        assert!(forked_val.starts_with('1'));
        assert!(golden_val.starts_with('0'));
    }

    #[test]
    fn simulates_ram_indexing_param_slice_normalization_and_nested_waiting_procs() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity ram_dut is
  port (
    i_clk  : in  std_logic;
    i_we   : in  std_logic;
    i_addr : in  unsigned(2 downto 0);
    i_wdat : in  std_logic_vector(7 downto 0);
    o_rdat : out std_logic_vector(7 downto 0)
  );
end entity ram_dut;

architecture rtl of ram_dut is
  type t_mem is array (0 to 7) of std_logic_vector(7 downto 0);
  signal r_mem : t_mem := (others => (others => '0'));
  signal r_out : std_logic_vector(7 downto 0) := x"00";
begin
  o_rdat <= r_out;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_we = '1' then
        r_mem(to_integer(i_addr)) <= i_wdat;
      end if;
      r_out <= r_mem(to_integer(i_addr));
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity tb_ram is
end entity tb_ram;

architecture sim of tb_ram is
  signal clk  : std_logic := '0';
  signal we   : std_logic := '0';
  signal addr : unsigned(2 downto 0) := (others => '0');
  signal wdat : std_logic_vector(7 downto 0) := x"00";
  signal rdat : std_logic_vector(7 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.ram_dut port map (
    i_clk => clk, i_we => we, i_addr => addr, i_wdat => wdat, o_rdat => rdat
  );

  process
    variable word32 : std_logic_vector(31 downto 0) := x"CAFE_BABE";

    procedure tick is
    begin
      wait until rising_edge(clk);
      wait for 1 ns;
    end procedure;

    procedure write_byte(a : natural; b : std_logic_vector(7 downto 0)) is
    begin
      addr <= to_unsigned(a, 3);
      wdat <= b(7 downto 4) & b(3 downto 0);
      we   <= '1';
      tick;
      we   <= '0';
    end procedure;
  begin
    write_byte(2, word32(15 downto 8));  -- 0xBA (exercises formal slice normalization!)
    write_byte(5, word32(31 downto 24)); -- 0xCA
    addr <= to_unsigned(2, 3);
    tick;
    assert rdat = x"BA" report "expected 0xBA" severity failure;
    addr <= to_unsigned(5, 3);
    tick;
    assert rdat = x"CA" report "expected 0xCA" severity failure;
    report "PASS: tb_ram" severity note;
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_ram");
        let mut sim = Simulator::new(&design);
        sim.run_until(1_000_000_000);
        assert_eq!(sim.state.errors, 0, "logs: {:?}", sim.state.output_lines);
        assert!(
            sim.state.output_lines.iter().any(|l| l.contains("PASS: tb_ram")),
            "logs: {:?}",
            sim.state.output_lines
        );
    }

    #[test]
    fn compiles_rtl_to_bytecode_and_streams_windowed_vcd() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity gray_cnt is
  port (
    i_clk  : in  std_logic;
    o_gray : out unsigned(3 downto 0)
  );
end entity gray_cnt;

architecture rtl of gray_cnt is
  function f_bin2gray(b : unsigned) return unsigned is
  begin
    return b xor shift_right(b, 1);
  end function;
  signal r_bin : unsigned(3 downto 0) := (others => '0');
begin
  o_gray <= f_bin2gray(r_bin);
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_bin <= r_bin + 1;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity tb_gray is
end entity tb_gray;

architecture sim of tb_gray is
  signal clk  : std_logic := '0';
  signal gray : unsigned(3 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.gray_cnt port map (i_clk => clk, o_gray => gray);
  process
  begin
    wait for 100 ns;
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_gray");
        let mut sim = Simulator::new(&design);
        assert!(
            sim.plan.bytecode.compiled_count >= 3,
            "expected RTL + clock procs to compile to bytecode, got {}",
            sim.plan.bytecode.compiled_count
        );

        let vcd_path = std::env::temp_dir().join("forkline_test_window.vcd");
        let writer = VcdWriter::create(&vcd_path, &design, 50_000_000).expect("vcd create");
        sim.attach_vcd(writer);
        sim.run_until(200_000_000);
        sim.finish_vcd();

        let text = std::fs::read_to_string(&vcd_path).expect("read vcd");
        let _ = std::fs::remove_file(&vcd_path);
        assert!(text.contains("$dumpvars"));
        assert!(text.contains("#50000"), "windowed VCD must start at 50ns");
        assert!(!text.contains("\n#5000\n"), "pre-window timestamps must be omitted");
    }

    #[test]
    fn vm_val_is_compact_copy_and_early_stop_matches_full_fault_campaign() {
        assert!(
            std::mem::size_of::<bytecode::VmVal>() <= 24,
            "VmVal grew beyond 24 bytes: {}",
            std::mem::size_of::<bytecode::VmVal>()
        );
        assert!(!std::mem::needs_drop::<bytecode::VmVal>());

        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity parity_dut is
  port (
    i_clk   : in  std_logic;
    o_alarm : out std_logic;
    o_val   : out unsigned(3 downto 0)
  );
end entity parity_dut;

architecture rtl of parity_dut is
  signal r_data : unsigned(3 downto 0) := "0000";
  signal r_par  : std_logic := '0';
begin
  o_val   <= r_data;
  o_alarm <= r_data(0) xor r_data(1) xor r_data(2) xor r_data(3) xor r_par;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_data <= r_data;
      r_par  <= r_par;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;
use std.textio.all;

entity tb_early is
end entity tb_early;

architecture sim of tb_early is
  signal clk   : std_logic := '0';
  signal alarm : std_logic := '0';
  signal val   : unsigned(3 downto 0);
  signal done  : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.parity_dut port map (i_clk => clk, o_alarm => alarm, o_val => val);

  process
  begin
    for i in 1 to 20 loop
      wait until rising_edge(clk);
      if alarm = '1' then
        write(output, "FI_ALARM" & LF);
      end if;
    end loop;
    write(output, "FI_OUT " & integer'image(to_integer(val)) & LF);
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_early");
        let base_cfg = FaultConfig {
            scope: ".tb_early.u_dut".to_owned(),
            include_prefix: "r_".to_owned(),
            exclude_substrings: Vec::new(),
            inject_times_ns: vec![20],
            stop_ns: 500,
            detect_substr: "FI_ALARM".to_owned(),
            out_substr: "FI_OUT".to_owned(),
            force_mode: false,
            early_stop: true,
            threads: 2,
            provenance: false,
            ..FaultConfig::default()
        };
        let mut full_cfg = base_cfg.clone();
        full_cfg.early_stop = false;

        let rep_early = run_cow_fault_campaign(&design, &base_cfg);
        let rep_full = run_cow_fault_campaign(&design, &full_cfg);

        assert_eq!(rep_early.total_faults, 5);
        assert_eq!(rep_early.detected, 5);
        assert_eq!(rep_early.detected, rep_full.detected);
        assert_eq!(rep_early.undetected, rep_full.undetected);
        assert_eq!(rep_early.masked, rep_full.masked);

        // Verify direct Simulator early-stop halts immediately at first FI_ALARM (< 50 ns, far before 500 ns)
        let mut sim = Simulator::new(&design);
        sim.set_quiet(true);
        sim.run_until(20_000_000);
        let mut branch = Simulator::from_snapshot(&design, sim.snapshot());
        branch.set_quiet(true);
        branch.set_stop_on_output(Some("FI_ALARM".to_owned()));
        let sig = *design.path_to_sig.get(".tb_early.u_dut.r_data").unwrap();
        branch.inject_bit_flip(sig, 0, false);
        branch.run_until(500_000_000);
        assert!(
            branch.state.now_fs < 50_000_000,
            "expected early stop well before 50 ns, stopped at {} ns",
            branch.state.now_fs / 1_000_000
        );
    }

    #[test]
    fn collects_stmt_branch_toggle_fsm_coverage_and_merges() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.env.all;

entity fsm_dut is
  port (
    i_clk : in std_logic;
    i_go  : in std_logic;
    o_hit : out std_logic
  );
end entity fsm_dut;

architecture rtl of fsm_dut is
  type t_state is (s_idle, s_run, s_done);
  signal r_state : t_state := s_idle;
  signal r_hit   : std_logic := '0';
begin
  o_hit <= r_hit;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      case r_state is
        when s_idle =>
          r_hit <= '0';
          if i_go = '1' then
            r_state <= s_run;
          end if;
        when s_run =>
          r_hit   <= '1';
          r_state <= s_done;
        when s_done =>
          r_state <= s_idle;
      end case;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use std.env.all;

entity tb_fsm_cov is
end entity tb_fsm_cov;

architecture sim of tb_fsm_cov is
  signal clk  : std_logic := '0';
  signal go   : std_logic := '0';
  signal hit  : std_logic := '0';
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.fsm_dut port map (i_clk => clk, i_go => go, o_hit => hit);
  process
  begin
    wait until rising_edge(clk);
    go <= '1';
    wait until rising_edge(clk);
    go <= '0';
    for i in 1 to 4 loop
      wait until rising_edge(clk);
    end loop;
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("fsm.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_fsm_cov", &ElabOptions::new()).expect("elab");

        let mut sim = Simulator::new(&design);
        sim.set_quiet(true);
        let plan = sim.enable_coverage(Some(&db));
        sim.run_until(200_000_000);

        let cov = sim.state.coverage.as_deref().expect("coverage enabled");
        let rep = coverage_to_json(&design, Some(&db), &plan, cov);
        let sum = rep.get("summary").expect("summary");
        let stmt_hit = sum.get("statements").unwrap().get("hit").unwrap().as_u64().unwrap();
        let br_hit = sum.get("branches").unwrap().get("hit").unwrap().as_u64().unwrap();
        let tog_hit = sum.get("toggles").unwrap().get("hit").unwrap().as_u64().unwrap();
        let fsm_hit = sum.get("fsm_edges").unwrap().get("hit").unwrap().as_u64().unwrap();
        assert!(stmt_hit > 0, "expected statement hits");
        assert!(br_hit >= 4, "expected branch hits, got {br_hit}");
        assert!(tog_hit >= 4, "expected toggle hits, got {tog_hit}");
        assert!(fsm_hit >= 3, "expected all 3 FSM transitions hit, got {fsm_hit}");

        // Verify branch AST guard text is preserved (no regex guessing!)
        let branches = rep.get("branches").unwrap().as_array().unwrap();
        assert!(
            branches.iter().any(|b| {
                b.get("guard")
                    .and_then(|g| g.as_str())
                    .unwrap_or("")
                    .contains("i_go = '1'")
            }),
            "expected AST guard text `i_go = '1'` in branches: {branches:?}"
        );

        // Verify JSON merge doubles statement hit counts cleanly
        let merged = merge_coverage_reports(&[rep.clone(), rep]).expect("merge");
        assert_eq!(merged.get("merged_count").unwrap().as_u64(), Some(2));
        let m_stmt_hit = merged
            .get("summary")
            .unwrap()
            .get("statements")
            .unwrap()
            .get("hit")
            .unwrap()
            .as_u64()
            .unwrap();
        assert_eq!(m_stmt_hit, stmt_hit);
    }

    #[test]
    fn executes_vhdl2008_protected_access_textio_context_alias_block_casegen_extname() {
        let tmp_file = std::env::temp_dir().join("forkline_m43b_textio.txt");
        let tmp_str = tmp_file.to_string_lossy().replace('\\', "/");
        let _ = std::fs::remove_file(&tmp_file);

        let src = format!(r#"
library ieee;
use ieee.std_logic_1164.all;

package base_pkg is
  type t_counter_pt is protected
    procedure inc(delta : integer);
    impure function value return integer;
  end protected t_counter_pt;
  shared variable g_ctrl : t_counter_pt;
end package base_pkg;

package body base_pkg is
  type t_counter_pt is protected body
    variable v_acc : integer := 0;
    procedure inc(delta : integer) is
    begin
      v_acc := v_acc + delta;
    end procedure;
    impure function value return integer is
    begin
      return v_acc;
    end function;
  end protected body t_counter_pt;
end package body base_pkg;

context inner_ctx is
  library ieee;
  use ieee.std_logic_1164.all;
  use work.base_pkg.all;
end context inner_ctx;

context outer_ctx is
  context work.inner_ctx;
  use std.textio.all;
  use std.env.all;
end context outer_ctx;

context work.outer_ctx;

entity sub_dut is
  generic (g_mode : integer := 1);
  port (i_clk : in std_logic);
end entity sub_dut;

architecture rtl of sub_dut is
  signal r_secret : std_logic_vector(7 downto 0) := x"5A";
  alias a_secret  : std_logic_vector(7 downto 0) is r_secret;
begin
  g_sel : case g_mode generate
    when 1 =>
      b_blk : block
        signal r_blk : std_logic := '1';
      begin
        process(i_clk)
        begin
          if rising_edge(i_clk) then
            r_blk <= not r_blk;
          end if;
        end process;
      end block b_blk;
    when others =>
  end generate g_sel;
end architecture rtl;

context work.outer_ctx;

entity tb_v2008 is
end entity tb_v2008;

architecture sim of tb_v2008 is
  signal clk  : std_logic := '0';
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.sub_dut generic map (g_mode => 1) port map (i_clk => clk);

  process
    type t_int_ptr is access integer;
    variable p   : t_int_ptr := null;
    variable l   : line;
    variable v   : integer := 0;
    variable hex : std_logic_vector(7 downto 0) := x"00";
    file f_out   : text;
    file f_in    : text;
  begin
    -- 1. Protected type shared variable
    g_ctrl.inc(10);
    g_ctrl.inc(32);
    assert g_ctrl.value = 42 report "protected value mismatch" severity failure;

    -- 2. Access heap: new, .all read/write, deallocate, = null
    assert p = null report "expected null" severity failure;
    p := new integer'(7);
    assert p /= null report "expected non-null" severity failure;
    assert p.all = 7 report "expected 7" severity failure;
    p.all := 99;
    assert p.all = 99 report "expected 99" severity failure;
    deallocate(p);
    assert p = null report "expected null after deallocate" severity failure;

    -- 3. External name read & force
    assert <<signal .tb_v2008.u_dut.r_secret : std_logic_vector(7 downto 0)>> = x"5A"
      report "extname mismatch" severity failure;
    <<signal .tb_v2008.u_dut.r_secret : std_logic_vector(7 downto 0)>> <= force x"A5";
    wait for 1 ns;
    assert <<signal .tb_v2008.u_dut.r_secret : std_logic_vector(7 downto 0)>> = x"A5"
      report "extname force mismatch" severity failure;

    -- 4. std.textio file write & read round-trip
    file_open(f_out, "{tmp_str}", write_mode);
    write(l, string'("123 AB"));
    writeline(f_out, l);
    file_close(f_out);

    file_open(f_in, "{tmp_str}", read_mode);
    assert not endfile(f_in) report "expected file data" severity failure;
    readline(f_in, l);
    read(l, v);
    hread(l, hex);
    file_close(f_in);
    assert v = 123 report "textio int mismatch" severity failure;
    assert hex = x"AB" report "textio hex mismatch" severity failure;

    report "PASS: tb_v2008" severity note;
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#);

        let design = elab_src(&src, "tb_v2008");
        // Verify case-generate + block elaborated `.tb_v2008.u_dut.g_sel.b_blk.r_blk`
        assert!(
            design.path_to_sig.contains_key(".tb_v2008.u_dut.g_sel.b_blk.r_blk"),
            "case-generate + block signal missing: {:?}",
            design.path_to_sig.keys().collect::<Vec<_>>()
        );

        let mut sim = Simulator::new(&design);
        sim.run_until(100_000_000);
        let _ = std::fs::remove_file(&tmp_file);
        assert_eq!(sim.state.errors, 0, "logs: {:?}", sim.state.output_lines);
        assert!(
            sim.state.output_lines.iter().any(|l| l.contains("PASS: tb_v2008")),
            "logs: {:?}",
            sim.state.output_lines
        );

        // Verify CoW snapshot independence on protected & access heap!
        let mut s1 = sim.snapshot();
        let s2 = s1.clone();
        let id = s1.heap.alloc(SimVal::Int(777));
        assert_eq!(s1.heap.get(id), Some(&SimVal::Int(777)));
        assert_eq!(s2.heap.get(id), None, "CoW clone must isolate AccessHeap");
    }

    #[test]
    fn tbf_abi_v1_all_nine_capabilities_work_natively() {
        let pcap_path = std::env::temp_dir().join("forkline_tbf_net_test.pcapng");
        let pcap_str = pcap_path.to_string_lossy().replace('\\', "/");
        let src = format!(
            r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity dut_tbf is
  port (
    i_clk : in  std_logic;
    i_en  : in  std_logic;
    o_cnt : out unsigned(7 downto 0)
  );
end entity dut_tbf;

architecture rtl of dut_tbf is
  signal r_cnt : unsigned(7 downto 0) := x"00";
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_en = '1' then
        r_cnt <= r_cnt + 1;
      end if;
    end if;
  end process;
  o_cnt <= r_cnt;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity tb_tbf_abi is
end entity tb_tbf_abi;

architecture sim of tb_tbf_abi is
  signal clk  : std_logic := '0';
  signal en   : std_logic := '1';
  signal cnt  : unsigned(7 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut_tbf port map (i_clk => clk, i_en => en, o_cnt => cnt);

  process
    variable ver      : integer;
    variable caps     : integer;
    variable w0, w1   : integer;
    variable rc, st   : integer;
    variable n_read   : integer;
    variable s_in     : string(1 to 4);
    variable new_hits : integer;
    variable cov_hash : integer;
    variable cone_js  : string(1 to 256);
    variable fault_rc : integer;
  begin
    ver := tbf_abi_version;
    assert ver = 1 report "abi version mismatch" severity failure;
    caps := tbf_abi_caps;
    assert caps = 511 report "abi caps expected 0x1FF (511)" severity failure;
    assert tbf_hal_has(0) and tbf_hal_has(8) report "expected all 9 caps" severity failure;

    w0 := tbf_abi_wall_ns;
    rc := tbf_shm_attach("tbf_test", 0);
    assert rc = 0 report "shm attach failed" severity failure;
    rc := tbf_shm_write_u8(0, 7, "ABCD");
    assert rc = 4 report "shm write u8 len mismatch" severity failure;
    s_in := "xxxx";
    n_read := tbf_shm_read_u8(0, 7, s_in);
    assert n_read = 4 and s_in = "ABCD" report "shm read u8 mismatch" severity failure;

    tbf_checkpoint("post_reset", st);
    assert st = 0 report "checkpoint failed" severity failure;

    wait until rising_edge(clk);
    wait until rising_edge(clk);
    tbf_cov_delta(new_hits, cov_hash, st);
    assert st = 0 and new_hits > 0 report "cov delta expected > 0" severity failure;

    tbf_cone_dump("u_dut.r_cnt", 4, cone_js, st);
    assert st = 0 report "cone dump failed" severity failure;

    fault_rc := tbf_fault_load("{{""kind"":""sa1"",""signal"":""u_dut.r_cnt"",""bit"":7}}");
    assert fault_rc = 0 report "fault load failed" severity failure;
    wait for 1 ns;
    assert cnt(7) = '1' report "fault sa1 bit 7 did not stick" severity failure;

    tbf_net_write_frame("ETH_FRAME_BYTES");
    tbf_net_flush_pcap("{pcap_str}", st);
    assert st = 0 report "pcap flush failed" severity failure;

    -- Arm X-guard and inject 'X' on `en` to prove TBF_CAP_XGUARD catches it
    rc := tbf_xguard_set(1, "*en*");
    en <= 'X';
    wait for 1 ns;

    w1 := tbf_abi_wall_ns;
    assert w1 >= w0 report "wall clock must be monotonic" severity failure;

    report "PASS: tb_tbf_abi" severity note;
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#
        );
        let design = elab_src(&src, "tb_tbf_abi");
        let mut sim = Simulator::new(&design);
        sim.enable_coverage(None);
        sim.run_until(100_000_000);

        let pcap_bytes = std::fs::read(&pcap_path).expect("pcapng file written");
        let _ = std::fs::remove_file(&pcap_path);
        assert!(pcap_bytes.len() >= 48 && pcap_bytes[0..4] == 0x0A0D_0D0Au32.to_le_bytes());

        assert!(
            sim.state.output_lines.iter().any(|l| l.contains("PASS: tb_tbf_abi")),
            "logs: {:?}",
            sim.state.output_lines
        );
        assert_eq!(
            sim.state.tbf.ckpt_tags.len(),
            1,
            "checkpoint tag not recorded"
        );
        assert_eq!(sim.state.tbf.ckpt_tags[0].0, "post_reset");
        assert!(
            !sim.state.tbf.xguard_violations.is_empty(),
            "expected X-guard violation on en='X', logs: {:?}",
            sim.state.output_lines
        );
        // Only error should be the intentional X-guard violation
        assert_eq!(sim.state.errors, sim.state.tbf.xguard_violations.len());
    }

    #[test]
    fn evaluates_native_concurrent_psl_always_next_never_and_cover() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.env.all;

entity dut_psl is
  port (
    i_clk  : in  std_logic;
    i_req  : in  std_logic;
    i_bad  : in  std_logic;
    o_ack  : out std_logic
  );
end entity dut_psl;

architecture rtl of dut_psl is
  signal r_ack : std_logic := '0';
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_ack <= i_req;
    end if;
  end process;
  o_ack <= r_ack;

  -- psl default clock is rising_edge(i_clk);
  -- psl a_req_ack : assert always (i_req = '1') -> next (r_ack = '1');
  -- psl a_no_bad  : assert never (i_bad = '1');
  -- psl c_ack_hit : cover { r_ack = '1' };
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use std.env.all;

entity tb_psl is
end entity tb_psl;

architecture sim of tb_psl is
  signal clk  : std_logic := '0';
  signal req  : std_logic := '0';
  signal bad  : std_logic := '0';
  signal ack  : std_logic;
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut_psl port map (i_clk => clk, i_req => req, i_bad => bad, o_ack => ack);

  process
  begin
    wait until rising_edge(clk);
    req <= '1';
    wait until rising_edge(clk);
    req <= '0';
    wait until rising_edge(clk);
    -- Now inject a deliberate PSL `assert never` violation on `bad`
    bad <= '1';
    wait until rising_edge(clk);
    bad <= '0';
    wait until rising_edge(clk);
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_psl");
        assert_eq!(design.psl_asserts.len(), 3, "expected 3 elaborated PSL directives");

        let mut sim = Simulator::new(&design);
        sim.run_until(200_000_000);
        // `a_req_ack` must pass cleanly; `a_no_bad` must fire exactly once; `c_ack_hit` must hit >= 1!
        assert_eq!(sim.state.errors, 1, "logs: {:?}", sim.state.output_lines);
        assert!(
            sim.state
                .output_lines
                .iter()
                .any(|l| l.contains("PSL assert never") && l.contains("a_no_bad")),
            "expected a_no_bad failure in {:?}",
            sim.state.output_lines
        );
        assert!(
            sim.state.psl_cover_hits[2] >= 1,
            "expected c_ack_hit cover >= 1, got {:?}",
            sim.state.psl_cover_hits
        );
    }

    #[test]
    fn resolves_multi_driver_ieee1164_tristate_and_i2c_bus() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_res is
end entity tb_res;

architecture sim of tb_res is
  signal sda   : std_logic := 'Z';
  signal bus8  : std_logic_vector(7 downto 0) := (others => 'Z');
  signal reg8  : std_logic_vector(7 downto 0) := (others => '0');
  signal drv_a : std_logic := 'Z';
  signal drv_b : std_logic := 'H';
  signal b_a   : std_logic_vector(7 downto 0) := (others => 'Z');
  signal b_b   : std_logic_vector(7 downto 0) := (others => 'Z');
begin
  -- Two concurrent drivers on scalar `sda` and vector `bus8`
  sda  <= drv_a;
  sda  <= drv_b;
  bus8 <= b_a;
  bus8 <= b_b;

  process
  begin
    wait for 1 ns;
    assert sda = 'H' report "Z+H should resolve to H" severity error;

    drv_a <= '0';
    wait for 1 ns;
    assert sda = '0' report "0+H should resolve to 0" severity error;

    drv_a <= '1';
    drv_b <= '0';
    wait for 1 ns;
    assert sda = 'X' report "1+0 contention should resolve to X" severity error;

    drv_a <= 'L';
    drv_b <= 'H';
    wait for 1 ns;
    assert sda = 'W' report "L+H should resolve to W" severity error;

    drv_a <= 'U';
    drv_b <= '1';
    wait for 1 ns;
    assert sda = 'U' report "U+1 should resolve to U" severity error;

    -- Vector tri-state bus: Z+A5 -> A5, split nibbles -> 11110000, contention -> XXXXXXXX
    b_a <= x"A5";
    b_b <= (others => 'Z');
    wait for 1 ns;
    assert bus8 = x"A5" report "A5+ZZZZZZZZ should be A5" severity error;

    b_a <= "ZZZZ0000";
    b_b <= "1111ZZZZ";
    wait for 1 ns;
    assert bus8 = "11110000" report "split nibble tri-state should merge" severity error;

    b_a <= x"0F";
    b_b <= x"F0";
    wait for 1 ns;
    assert bus8 = "XXXXXXXX" report "0F+F0 contention should be XXXXXXXX" severity error;

    -- Sub-element signal slice assignment
    reg8(7 downto 4) <= "1010";
    reg8(3 downto 0) <= "0101";
    wait for 1 ns;
    assert reg8 = "10100101" report "sub-element slice assign failed" severity error;
    report "M61_DONE";
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_res");
        let mut sim = Simulator::new(&design);
        sim.run_until(50_000_000);
        assert_eq!(sim.state.errors, 0, "logs: {:?}", sim.state.output_lines);
        assert!(
            sim.state.output_lines.iter().any(|l| l.contains("M61_DONE")),
            "testbench did not finish: {:?}",
            sim.state.output_lines
        );
    }

    #[test]
    fn enforces_ieee1076_inertial_reject_transport_and_multi_element_waveforms() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_delay is
end entity tb_delay;

architecture sim of tb_delay is
  signal x       : std_logic := '0';
  signal y_inert : std_logic := '0';
  signal y_trans : std_logic := '0';
  signal y_rej3  : std_logic := '0';
  signal w       : std_logic := '0';
  signal c       : std_logic := '0';
begin
  y_inert <= x after 10 ns;
  y_trans <= transport x after 10 ns;
  y_rej3  <= reject 3 ns inertial x after 10 ns;

  process
  begin
    -- Multi-element waveform + zero-delay cancellation
    w <= '1', '0' after 5 ns, 'Z' after 12 ns;
    c <= '1' after 20 ns;
    wait for 2 ns;
    assert w = '1' report "w at 2 ns should be 1" severity error;
    wait for 3 ns; -- t = 5 ns
    c <= '0';      -- cancels pending '1' at 20 ns!
    wait for 1 ns; -- t = 6 ns
    assert w = '0' report "w at 6 ns should be 0" severity error;
    wait for 7 ns; -- t = 13 ns
    assert w = 'Z' report "w at 13 ns should be Z" severity error;

    -- Drive a 5 ns pulse on x: 20 ns .. 25 ns
    wait for 7 ns; -- t = 20 ns
    x <= '1';
    wait for 5 ns; -- t = 25 ns
    x <= '0';
    assert c = '0' report "c pending 20 ns tx should have been cancelled" severity error;

    -- Sample at 32 ns (inside 30..35 ns window)
    wait for 7 ns; -- t = 32 ns
    assert y_inert = '0' report "inertial 10 ns must reject 5 ns pulse" severity error;
    assert y_trans = '1' report "transport 10 ns must pass 5 ns pulse" severity error;
    assert y_rej3  = '1' report "reject 3 ns inertial 10 ns must pass 5 ns pulse" severity error;

    wait for 5 ns; -- t = 37 ns (after 35 ns)
    assert y_trans = '0' report "transport 5 ns pulse should have ended" severity error;
    assert y_rej3  = '0' report "rej3 5 ns pulse should have ended" severity error;

    -- Drive a 2 ns pulse on x: 50 ns .. 52 ns
    wait for 13 ns; -- t = 50 ns
    x <= '1';
    wait for 2 ns;  -- t = 52 ns
    x <= '0';

    -- Sample at 61 ns (inside 60..62 ns window)
    wait for 9 ns;  -- t = 61 ns
    assert y_inert = '0' report "inertial 10 ns must reject 2 ns pulse" severity error;
    assert y_trans = '1' report "transport 10 ns must pass 2 ns pulse" severity error;
    assert y_rej3  = '0' report "reject 3 ns inertial 10 ns must reject 2 ns pulse" severity error;

    wait for 3 ns; -- t = 64 ns
    assert y_trans = '0' report "transport 2 ns pulse should have ended" severity error;
    report "M62_DONE";
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_delay");
        let mut sim = Simulator::new(&design);
        sim.run_until(100_000_000);
        assert_eq!(sim.state.errors, 0, "logs: {:?}", sim.state.output_lines);
        assert!(
            sim.state.output_lines.iter().any(|l| l.contains("M62_DONE")),
            "testbench did not finish: {:?}",
            sim.state.output_lines
        );
    }

    #[test]
    fn executes_math_real_fixed_pkg_and_float_pkg() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.math_real.all;
use ieee.fixed_pkg.all;
use ieee.float_pkg.all;

entity tb_m64_math is
end entity tb_m64_math;

architecture sim of tb_m64_math is
  signal r_sf : sfixed(7 downto -8) := to_sfixed(-3.25, 7, -8);
  signal r_uf : ufixed(3 downto -4) := to_ufixed(2.5, 3, -4);
  signal r_f32 : float32 := to_float(2.5);
begin
  process
    variable s1, s2 : positive := 1;
    variable u_r    : real := 0.0;
    variable a, b   : sfixed(7 downto -8);
    variable sum_fx : sfixed(7 downto -8);
    variable prd_fx : sfixed(7 downto -8);
    variable fa, fb, fc : float32;
    variable slv32  : std_logic_vector(31 downto 0);
  begin
    -- ieee.math_real + uniform PRNG
    assert abs(sin(math_pi / 2.0) - 1.0) < 1.0e-6 report "sin(pi/2) failed" severity error;
    assert abs(sqrt(9.0) - 3.0) < 1.0e-6 report "sqrt(9) failed" severity error;
    assert abs(log2(16.0) - 4.0) < 1.0e-6 report "log2(16) failed" severity error;
    uniform(s1, s2, u_r);
    assert u_r > 0.0 and u_r < 1.0 report "uniform out of (0,1)" severity error;
    assert s1 /= 1 or s2 /= 1 report "uniform seeds did not advance" severity error;

    -- ieee.fixed_pkg: sfixed & ufixed arithmetic, resize, to_real, to_integer, comparisons
    wait for 1 ns;
    assert abs(to_real(r_sf) - (-3.25)) < 1.0e-3 report "signal sfixed init failed" severity error;
    assert abs(to_real(r_uf) - 2.5) < 1.0e-3 report "signal ufixed init failed" severity error;
    a := to_sfixed(-3.25, 7, -8);
    b := to_sfixed(1.5, 7, -8);
    assert a < b report "sfixed comparison failed" severity error;
    sum_fx := resize(a + b, 7, -8);
    assert abs(to_real(sum_fx) - (-1.75)) < 1.0e-3 report "sfixed add failed" severity error;
    prd_fx := resize(a * b, 7, -8);
    assert abs(to_real(prd_fx) - (-4.875)) < 1.0e-3 report "sfixed mul failed" severity error;
    assert to_integer(to_ufixed(5.0, 3, -4)) = 5 report "ufixed to_integer failed" severity error;

    -- ieee.float_pkg: float32 IEEE-754 arithmetic + bit-exact to_slv
    assert abs(to_real(r_f32) - 2.5) < 1.0e-5 report "signal float32 init failed" severity error;
    fa := to_float(2.5);
    fb := to_float(4.0);
    fc := fa * fb + fa;
    assert abs(to_real(fc) - 12.5) < 1.0e-5 report "float32 mul+add failed" severity error;
    slv32 := to_slv(fa);
    assert slv32 = x"40200000" report "float32 IEEE-754 bits mismatch" severity error;
    report "M64_MATH_DONE";
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_m64_math");
        let mut sim = Simulator::new(&design);
        sim.run_until(50_000_000);
        assert_eq!(sim.state.errors, 0, "logs: {:?}", sim.state.output_lines);
        assert!(
            sim.state
                .output_lines
                .iter()
                .any(|l| l.contains("M64_MATH_DONE")),
            "testbench did not finish: {:?}",
            sim.state.output_lines
        );
    }

    #[test]
    fn executes_generic_package_instantiation_and_vhdl_configuration() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package gen_math is
  generic (
    G_SCALE : integer := 1;
    G_BIAS  : integer := 0
  );
  constant C_OFFSET : integer := G_SCALE * 10 + G_BIAS;
  function f_apply(x : integer) return integer;
end package gen_math;

package body gen_math is
  function f_apply(x : integer) return integer is
  begin
    return x * G_SCALE + G_BIAS;
  end function f_apply;
end package body gen_math;

package pkg_a is new work.gen_math generic map (G_SCALE => 2, G_BIAS => 5);
package pkg_b is new work.gen_math generic map (G_SCALE => 10, G_BIAS => 1);

library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (o_val : out std_logic_vector(7 downto 0));
end entity dut;

architecture rtl of dut is
begin
  o_val <= x"11";
end architecture rtl;

architecture alt of dut is
begin
  o_val <= x"22";
end architecture alt;

library ieee;
use ieee.std_logic_1164.all;

entity tb_cfg is
end entity tb_cfg;

architecture sim of tb_cfg is
  component dut is
    port (o_val : out std_logic_vector(7 downto 0));
  end component dut;
  signal w_val : std_logic_vector(7 downto 0);
begin
  u_dut : dut port map (o_val => w_val);
  process
  begin
    wait for 1 ns;
    assert work.pkg_a.C_OFFSET = 25 report "pkg_a C_OFFSET wrong" severity error;
    assert work.pkg_b.C_OFFSET = 101 report "pkg_b C_OFFSET wrong" severity error;
    assert work.pkg_a.f_apply(3) = 11 report "pkg_a f_apply wrong" severity error;
    assert work.pkg_b.f_apply(3) = 31 report "pkg_b f_apply wrong" severity error;
    report "CFG_VAL=" & to_hstring(w_val);
    wait;
  end process;
end architecture sim;

configuration cfg_alt of tb_cfg is
  for sim
    for u_dut : dut
      use entity work.dut(alt);
    end for;
  end for;
end configuration cfg_alt;
"#;
        // Default entity elaboration uses `dut(rtl)` -> 0x11 (or last arch; wait: let's check both!)
        let d_cfg = elab_src(src, "cfg_alt");
        let mut sim_cfg = Simulator::new(&d_cfg);
        sim_cfg.run_until(10_000_000);
        assert_eq!(sim_cfg.state.errors, 0, "logs: {:?}", sim_cfg.state.output_lines);
        assert!(
            sim_cfg
                .state
                .output_lines
                .iter()
                .any(|l| l.contains("CFG_VAL=22")),
            "expected configuration cfg_alt to bind dut(alt) => 22, got {:?}",
            sim_cfg.state.output_lines
        );

        // Also test explicit `cfg_rtl` configuration binding `dut(rtl)` => 11
        let src2 = format!(
            "{src}\nconfiguration cfg_rtl of tb_cfg is\n  for sim\n    for u_dut : dut\n      use entity work.dut(rtl);\n    end for;\n  end for;\nend configuration cfg_rtl;\n"
        );
        let d_rtl = elab_src(&src2, "cfg_rtl");
        let mut sim_rtl = Simulator::new(&d_rtl);
        sim_rtl.run_until(10_000_000);
        assert_eq!(sim_rtl.state.errors, 0, "logs: {:?}", sim_rtl.state.output_lines);
        assert!(
            sim_rtl
                .state
                .output_lines
                .iter()
                .any(|l| l.contains("CFG_VAL=11")),
            "expected configuration cfg_rtl to bind dut(rtl) => 11, got {:?}",
            sim_rtl.state.output_lines
        );

        // Verify `--strict-entities` errors on missing child entity while default emits a warning
        let missing_src = r#"
entity tb_miss is end entity;
architecture sim of tb_miss is
begin
  u_missing : entity work.does_not_exist;
end architecture;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("miss.vhd", missing_src.to_owned());
        let parsed = forkline_syntax::parse(fid, missing_src);
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, missing_src);
        ws.analyze_all();
        let ok_warn = elaborate(&mut ws, &db, "tb_miss", &ElabOptions::new()).expect("default blackbox");
        assert!(
            ok_warn.warnings.iter().any(|w| w.contains("does_not_exist")),
            "expected blackbox warning, got {:?}",
            ok_warn.warnings
        );
        let mut strict_opts = ElabOptions::new();
        strict_opts.strict_entities = true;
        let err_strict = elaborate(&mut ws, &db, "tb_miss", &strict_opts);
        assert!(err_strict.is_err(), "expected --strict-entities to error on missing entity");
    }

    #[test]
    fn compiles_wait_driven_tb_jump_tables_and_edge_filtered_fanout() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.stop;

entity tb_m7_vm is
end entity tb_m7_vm;

architecture sim of tb_m7_vm is
  type t_fsm is (S0, S1, S2, S3, S4, S5);
  signal clk   : std_logic := '0';
  signal st    : t_fsm := S0;
  signal acc   : unsigned(15 downto 0) := (others => '0');
  signal done  : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  -- Pure rising-edge synchronous FSM with 6-arm dense case (compiles to JumpTable + rising_fanout!)
  p_dut : process(clk)
  begin
    if rising_edge(clk) then
      case st is
        when S0 => st <= S1; acc <= acc + 1;
        when S1 => st <= S2; acc <= acc + 2;
        when S2 => st <= S3; acc <= acc + 3;
        when S3 => st <= S4; acc <= acc + 4;
        when S4 => st <= S5; acc <= acc + 5;
        when S5 => st <= S0; acc <= acc + 6;
      end case;
    end if;
  end process;

  -- Wait-driven testbench process with local variables, for-loop, wait until rising_edge, assert & stop!
  p_tb : process
    variable cyc : integer := 0;
  begin
    for i in 1 to 600 loop
      wait until rising_edge(clk);
      cyc := cyc + 1;
    end loop;
    wait for 1 ns;
    -- 100 full 6-state cycles: 100 * (1+2+3+4+5+6) = 2100
    assert to_integer(acc) = 2100 report "acc mismatch" severity error;
    assert cyc = 600 report "cyc mismatch" severity error;
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_m7_vm");
        let sim_plan = SimPlan::build(&design);
        // Every single process (clk gen + FSM + wait-driven TB!) must compile to bytecode!
        assert_eq!(
            sim_plan.bytecode.compiled_count,
            design.processes.len(),
            "expected 100% bytecode compilation ({}/{})",
            sim_plan.bytecode.compiled_count,
            design.processes.len()
        );
        assert!(
            !sim_plan.bytecode.jump_tables.is_empty(),
            "expected O(1) JumpTable for 6-state FSM"
        );
        let clk_sid = *design.path_to_sig.get(".tb_m7_vm.clk").unwrap();
        assert!(
            !sim_plan.rising_fanout[clk_sid.0 as usize].is_empty(),
            "expected pure rising_edge(clk) process in rising_fanout"
        );

        let mut sim = Simulator::with_plan(&design, sim_plan.clone());
        // Mid-run CoW snapshot & fork test on compiled wait-driven TB!
        sim.run_until(3_000_000_000); // 300 cycles (3000 ns)
        let snap = sim.snapshot();
        sim.run_until(10_000_000_000);
        assert_eq!(sim.state.errors, 0, "logs: {:?}", sim.state.output_lines);
        assert!(sim.state.stopped, "expected stop(0) in compiled wait-driven TB");

        let mut forked = Simulator::from_snapshot_with_plan(&design, sim_plan, snap);
        forked.run_until(10_000_000_000);
        assert_eq!(forked.state.errors, 0, "forked logs: {:?}", forked.state.output_lines);
        assert!(forked.state.stopped, "expected forked wait-driven TB to finish cleanly");
    }

    #[test]
    fn writes_compressed_fst_and_flushes_wave_on_error_only_on_failure() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_fst is
  generic (G_FAIL : boolean := false);
end entity tb_fst;

architecture sim of tb_fst is
  signal clk : std_logic := '0';
  signal cnt : unsigned(7 downto 0) := (others => '0');
begin
  clk <= not clk after 5 ns;
  process(clk)
  begin
    if rising_edge(clk) then
      cnt <= cnt + 1;
    end if;
  end process;
  process
  begin
    for i in 1 to 20 loop
      wait until rising_edge(clk);
    end loop;
    if G_FAIL then
      assert false report "deliberate failure for wave-on-error" severity error;
    end if;
    wait;
  end process;
end architecture sim;
"#;
        let tmp = std::env::temp_dir();
        let fst_path = tmp.join("forkline_test_m81.fst");
        let ring_pass = tmp.join("forkline_test_m81_pass.fst");
        let ring_fail = tmp.join("forkline_test_m81_fail.fst");
        let _ = std::fs::remove_file(&fst_path);
        let _ = std::fs::remove_file(&ring_pass);
        let _ = std::fs::remove_file(&ring_fail);

        // 1. Direct compressed FST writer (header + VCDATA_DYN_ALIAS2 + GEOM + HIER)
        let design = elab_src(src, "tb_fst");
        let mut sim = Simulator::new(&design);
        sim.attach_fst(FstWriter::create(&fst_path, &design, 0).expect("create fst"));
        sim.run_until(250_000_000);
        assert!(sim.finish_wave());
        let bytes = std::fs::read(&fst_path).expect("read fst");
        assert!(bytes.len() > 350, "FST too small: {}", bytes.len());
        // Verify exact FST block sequence: Header (0, len=329), VCData (8), Geom (3), Hier (4)
        assert_eq!(bytes[0], 0);
        let hdr_len = u64::from_be_bytes(bytes[1..9].try_into().unwrap());
        assert_eq!(hdr_len, 329);
        let mut off = 1 + hdr_len as usize;
        assert_eq!(bytes[off], 8); // FST_BL_VCDATA_DYN_ALIAS2
        let vc_len = u64::from_be_bytes(bytes[off + 1..off + 9].try_into().unwrap());
        off += 1 + vc_len as usize;
        assert_eq!(bytes[off], 3); // FST_BL_GEOM
        let geom_len = u64::from_be_bytes(bytes[off + 1..off + 9].try_into().unwrap());
        off += 1 + geom_len as usize;
        assert_eq!(bytes[off], 4); // FST_BL_HIER
        let hier_len = u64::from_be_bytes(bytes[off + 1..off + 9].try_into().unwrap());
        off += 1 + hier_len as usize;
        assert_eq!(off, bytes.len(), "FST section lengths must match file size exactly");

        // 2. WaveRingBuffer on PASS: must NOT write any file to disk!
        let mut sim_pass = Simulator::new(&design);
        sim_pass.attach_wave_on_error(WaveRingBuffer::new(&ring_pass, &design, 16));
        sim_pass.run_until(250_000_000);
        assert!(!sim_pass.finish_wave());
        assert!(!ring_pass.exists(), "wave-on-error must not write file on PASS");

        // 3. WaveRingBuffer on FAIL: MUST flush last 16 timestamps to FST!
        let mut db = SourceDb::new();
        let fid = db.add_file("tb_fst.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let mut opts = ElabOptions::new();
        opts.top_generics
            .insert("g_fail".to_owned(), forkline_sema::ConstVal::Bool(true));
        let fail_design = elaborate(&mut ws, &db, "tb_fst", &opts).expect("elab fail");
        let mut sim_fail = Simulator::new(&fail_design);
        sim_fail.attach_wave_on_error(WaveRingBuffer::new(&ring_fail, &fail_design, 16));
        sim_fail.run_until(250_000_000);
        assert!(sim_fail.state.errors > 0);
        assert!(sim_fail.finish_wave());
        assert!(ring_fail.exists(), "wave-on-error must write FST on FAIL");
        let rbytes = std::fs::read(&ring_fail).unwrap();
        assert_eq!(rbytes[0], 0);

        let _ = std::fs::remove_file(&fst_path);
        let _ = std::fs::remove_file(&ring_pass);
        let _ = std::fs::remove_file(&ring_fail);
    }

    #[test]
    fn preserves_9state_vectors_across_bytecode_vm_and_flips_enum_fsm() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_vm9 is
end entity tb_vm9;

architecture sim of tb_vm9 is
  type t_fsm is (ST_IDLE, ST_ACTIVE, ST_DONE);
  signal clk     : std_logic := '0';
  signal bus_in  : std_logic_vector(3 downto 0) := "UUUU";
  signal bus_out : std_logic_vector(3 downto 0) := "UUUU";
  signal r_fsm   : t_fsm := ST_IDLE;
begin
  -- Simple forwarding process that compiles to bytecode VM for 0/1 fast path,
  -- yet must preserve exact 9-state values ('U','Z','H','L','W','-') via fallback!
  process(clk)
  begin
    if rising_edge(clk) then
      bus_out <= bus_in;
    end if;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_vm9");
        let mut sim = Simulator::new(&design);
        sim.enable_provenance();
        let clk = design.path_to_sig[".tb_vm9.clk"];
        let bus_in = design.path_to_sig[".tb_vm9.bus_in"];
        let bus_out = design.path_to_sig[".tb_vm9.bus_out"];
        let r_fsm = design.path_to_sig[".tb_vm9.r_fsm"];

        let clock_pulse = |s: &mut Simulator<'_>, t_ns: u64| {
            s.deposit_signal(clk, SmallBytes::from_slice(&[Logic9::Zero as u8]));
            s.run_until(t_ns * 1_000_000);
            s.deposit_signal(clk, SmallBytes::from_slice(&[Logic9::One as u8]));
            s.run_until((t_ns + 5) * 1_000_000);
        };

        // Check every non-0/1 IEEE 1164 state survives untouched across the compiled clocked proc
        let mut t = 10u64;
        for pattern in ["ZZZZ", "UUUU", "HL01", "W-ZX", "1010"] {
            let bytes: Vec<u8> = pattern
                .chars()
                .map(|c| Logic9::from_char(c).unwrap() as u8)
                .collect();
            sim.deposit_signal(bus_in, SmallBytes::from_slice(&bytes));
            clock_pulse(&mut sim, t);
            t += 10;
            assert_eq!(
                sim.read_signal_str(bus_out),
                pattern,
                "9-state vector {pattern} must round-trip losslessly"
            );
        }

        // Check enum FSM inject_bit_flip + WriteKind::Deposit provenance
        let flip = sim.inject_bit_flip(r_fsm, 0, false);
        assert_eq!(flip, Some(('0', '1')), "enum FSM register must be flippable");
        sim.run_until((t + 5) * 1_000_000);
        let st_bytes = sim.state.sig_bytes(&design, r_fsm);
        assert_eq!(st_bytes[0], 1, "ST_IDLE (0) bit-0 flip should reach ST_ACTIVE (1)");
        let chain = backward_slice(&design, None, &sim, r_fsm, None, 4).unwrap();
        assert_eq!(
            chain[0].kind,
            WriteKind::Deposit,
            "deposit inject must record WriteKind::Deposit"
        );
    }

    #[test]
    fn isolates_colliding_package_constants_and_enums_across_files() {
        let pkg_a = r#"
package pkg_a is
  constant C_TAG : integer := 11;
  type t_mode is (M_IDLE, M_BUSY);
end package pkg_a;
"#;
        let pkg_b = r#"
package pkg_b is
  constant C_TAG : integer := 22;
  type t_mode is (M_BUSY, M_IDLE);
end package pkg_b;
"#;
        let tb = r#"
library ieee;
use ieee.std_logic_1164.all;
use work.pkg_a.all;

entity tb_scope is
end entity tb_scope;

architecture sim of tb_scope is
  signal s_a : integer := 0;
  signal s_b : integer := 0;
  signal s_m : t_mode := M_IDLE;
begin
  process
  begin
    s_a <= C_TAG;
    s_b <= work.pkg_b.C_TAG;
    wait for 5 ns;
    assert s_a = 11 report "expected pkg_a.C_TAG = 11" severity error;
    assert s_b = 22 report "expected pkg_b.C_TAG = 22" severity error;
    assert s_m = M_IDLE report "expected pkg_a M_IDLE" severity error;
    wait;
  end process;
end architecture sim;
"#;
        let mut db = SourceDb::new();
        let mut ws = SemaWorkspace::new();
        for (name, src) in [("pkg_a.vhd", pkg_a), ("pkg_b.vhd", pkg_b), ("tb_scope.vhd", tb)] {
            let fid = db.add_file(name, src.to_owned());
            let parsed = forkline_syntax::parse(fid, src);
            assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
            ws.add_parsed_file("work", &parsed.tree, src);
        }
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_scope", &ElabOptions::new()).expect("elab");
        let mut sim = Simulator::new(&design);
        sim.run_until(20_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
        let sa = design.path_to_sig[".tb_scope.s_a"];
        let sb = design.path_to_sig[".tb_scope.s_b"];
        assert_eq!(sim.read_signal_str(sa), "11");
        assert_eq!(sim.read_signal_str(sb), "22");
    }

    #[test]
    fn drives_record_field_ports_and_procedure_signal_record_params() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package bus_rec_p is
  type t_m2s is record
    cyc   : std_logic;
    wdata : std_logic_vector(7 downto 0);
  end record;
  type t_s2m is record
    ack   : std_logic;
    rdata : std_logic_vector(7 downto 0);
  end record;
  procedure do_xfer(
    signal clk : in  std_logic;
    signal m2s : out t_m2s;
    signal s2m : in  t_s2m;
    constant v : in  std_logic_vector(7 downto 0);
    variable o : out std_logic_vector(7 downto 0)
  );
end package bus_rec_p;

package body bus_rec_p is
  procedure do_xfer(
    signal clk : in  std_logic;
    signal m2s : out t_m2s;
    signal s2m : in  t_s2m;
    constant v : in  std_logic_vector(7 downto 0);
    variable o : out std_logic_vector(7 downto 0)
  ) is
  begin
    m2s.cyc   <= '1';
    m2s.wdata <= v;
    wait until rising_edge(clk);
    wait until rising_edge(clk);
    assert s2m.ack = '1' report "expected ack='1'" severity error;
    o := s2m.rdata;
    m2s.cyc <= '0';
  end procedure;
end package body bus_rec_p;

library ieee;
use ieee.std_logic_1164.all;

entity rec_slave is
  port (
    i_clk   : in  std_logic;
    i_cyc   : in  std_logic;
    i_wdata : in  std_logic_vector(7 downto 0);
    o_ack   : out std_logic;
    o_rdata : out std_logic_vector(7 downto 0)
  );
end entity rec_slave;

architecture rtl of rec_slave is
  signal r_ack  : std_logic := '0';
  signal r_data : std_logic_vector(7 downto 0) := (others => '0');
begin
  o_ack   <= r_ack;
  o_rdata <= r_data;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_ack <= i_cyc;
      if i_cyc = '1' then
        r_data <= not i_wdata;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use work.bus_rec_p.all;

entity tb_rec_bus is
end entity tb_rec_bus;

architecture sim of tb_rec_bus is
  signal clk  : std_logic := '0';
  signal m2s  : t_m2s := (cyc => '0', wdata => x"00");
  signal s2m  : t_s2m := (ack => '0', rdata => x"00");
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  u_slv : entity work.rec_slave
    port map (
      i_clk   => clk,
      i_cyc   => m2s.cyc,
      i_wdata => m2s.wdata,
      o_ack   => s2m.ack,
      o_rdata => s2m.rdata
    );

  process
    variable got : std_logic_vector(7 downto 0) := x"00";
  begin
    wait until rising_edge(clk);
    do_xfer(clk, m2s, s2m, x"5A", got);
    assert got = x"A5" report "expected inverted data 0xA5" severity error;
    done <= true;
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_rec_bus");
        let mut sim = Simulator::new(&design);
        sim.run_until(100_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    }

    #[test]
    fn statement_level_psl_ieee1164_to_x01_and_nested_bitstring_default_wait() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package nested_p is
  procedure inner_wait (
    signal clk : in std_logic;
    sel        : std_logic_vector(3 downto 0);
    variable ok : out boolean
  );
  procedure outer_call (
    signal clk  : in std_logic;
    variable ok : out boolean;
    sel         : std_logic_vector(3 downto 0) := "1111"
  );
end package nested_p;

package body nested_p is
  procedure inner_wait (
    signal clk : in std_logic;
    sel        : std_logic_vector(3 downto 0);
    variable ok : out boolean
  ) is
  begin
    wait until rising_edge(clk);
    ok := (sel = "1111");
  end procedure inner_wait;

  procedure outer_call (
    signal clk  : in std_logic;
    variable ok : out boolean;
    sel         : std_logic_vector(3 downto 0) := "1111"
  ) is
  begin
    inner_wait(clk, sel, ok);
  end procedure outer_call;
end package body nested_p;

library ieee;
use ieee.std_logic_1164.all;
use work.nested_p.all;

entity tb_m11_compat is
end entity tb_m11_compat;

architecture sim of tb_m11_compat is
  signal clk  : std_logic := '0';
  signal r_q  : std_logic := '0';
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  default clock is rising_edge(clk);
  c_rq_hi : cover {r_q = '1'};
  p_valid : assert always (r_q = '0' or r_q = '1');

  process
    variable v_ok : boolean := false;
  begin
    assert to_x01('0') = '0' and to_x01('L') = '0' report "to_x01 0/L" severity error;
    assert to_x01('1') = '1' and to_x01('H') = '1' report "to_x01 1/H" severity error;
    assert to_x01('Z') = 'X' and to_x01z('Z') = 'Z' report "to_x01/to_x01z Z" severity error;
    assert to_ux01('U') = 'U' and to_ux01('H') = '1' report "to_ux01 U/H" severity error;
    outer_call(clk, v_ok);
    assert v_ok report "nested bitstring default param failed" severity error;
    r_q <= '1';
    wait until rising_edge(clk);
    wait until rising_edge(clk);
    done <= true;
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_m11_compat");
        assert!(
            design.psl_asserts.len() >= 2,
            "expected statement-level PSL cover + assert monitors, got {}",
            design.psl_asserts.len()
        );
        let mut sim = Simulator::new(&design);
        sim.run_until(100_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
        assert!(
            sim.state.psl_cover_hits.iter().any(|&h| h > 0),
            "expected statement-level PSL cover hit, got {:?}",
            sim.state.psl_cover_hits
        );
    }

    #[test]
    fn m15_protected_single_eval_nested_subprogs_overload_and_sig_elem_ref() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package m15_pkg is
  type t_counter is protected
    impure function next_val return integer;
    impure function calls return integer;
  end protected t_counter;

  type t_sink is protected
    procedure push (v : integer);
    impure function total return integer;
  end protected t_sink;

  -- Overloaded procedure: std_logic_vector vs integer_vector
  procedure drive_bus (signal s : out std_logic_vector(7 downto 0); data : std_logic_vector(7 downto 0));
  procedure drive_bus (signal s : out std_logic_vector(7 downto 0); data : integer_vector);

  -- Wait-driven procedure with lexically nested helpers capturing enclosing params/vars
  procedure nested_driver (
    signal clk : in  std_logic;
    signal dst : out std_logic_vector(7 downto 0);
    count      : natural
  );

  -- Function with a lexically nested impure helper accessing an enclosing variable
  impure function fmt_sum (a, b : integer) return integer;

  -- Procedure taking an indexed bit of a vector signal (`cs_vec(0)`) as a live signal formal
  procedure await_bit_low (
    signal clk  : in  std_logic;
    signal pin  : in  std_logic;
    signal ack  : out std_logic;
    variable ok : out boolean
  );
end package m15_pkg;

package body m15_pkg is
  type t_counter is protected body
    variable n : integer := 0;
    impure function next_val return integer is
    begin
      n := n + 1;
      return n;
    end function;
    impure function calls return integer is
    begin
      return n;
    end function;
  end protected body t_counter;

  type t_sink is protected body
    variable acc : integer := 0;
    procedure push (v : integer) is
    begin
      acc := acc + v;
    end procedure;
    impure function total return integer is
    begin
      return acc;
    end function;
  end protected body t_sink;

  procedure drive_bus (signal s : out std_logic_vector(7 downto 0); data : std_logic_vector(7 downto 0)) is
  begin
    s <= data;
  end procedure;

  procedure drive_bus (signal s : out std_logic_vector(7 downto 0); data : integer_vector) is
    variable acc : integer := 0;
  begin
    for i in data'range loop
      acc := acc + data(i);
    end loop;
    s <= std_logic_vector(to_unsigned(acc, 8));
  end procedure;

  procedure nested_driver (
    signal clk : in  std_logic;
    signal dst : out std_logic_vector(7 downto 0);
    count      : natural
  ) is
    variable acc : natural := 0;

    procedure step_once (inc : natural) is
    begin
      wait until rising_edge(clk);
      acc := acc + inc;
      dst <= std_logic_vector(to_unsigned(acc, 8));
    end procedure;

    procedure run_all is
    begin
      for i in 1 to count loop
        step_once(3);
      end loop;
    end procedure;
  begin
    run_all;
  end procedure;

  impure function fmt_sum (a, b : integer) return integer is
    variable s : integer := a + b;
    impure function take_double return integer is
    begin
      return s * 2;
    end function;
  begin
    return take_double;
  end function;

  procedure await_bit_low (
    signal clk  : in  std_logic;
    signal pin  : in  std_logic;
    signal ack  : out std_logic;
    variable ok : out boolean
  ) is
    variable guard : natural := 0;
  begin
    ok := false;
    while pin /= '0' and guard < 20 loop
      wait on clk, pin;
      if rising_edge(clk) then
        guard := guard + 1;
      end if;
    end loop;
    if pin = '0' then
      ok := true;
      ack <= '1';
    end if;
  end procedure;
end package body m15_pkg;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.m15_pkg.all;

entity tb_m15_reg is
end entity tb_m15_reg;

architecture sim of tb_m15_reg is
  signal clk     : std_logic := '0';
  signal bus_a   : std_logic_vector(7 downto 0) := (others => '0');
  signal bus_b   : std_logic_vector(7 downto 0) := (others => '0');
  signal cs_vec  : std_logic_vector(3 downto 0) := "1111";
  signal ack_vec : std_logic_vector(3 downto 0) := "0000";
  signal r_sel   : unsigned(1 downto 0) := "10";
  signal r_busy  : std_logic := '1';
  signal cs_comb : std_logic_vector(3 downto 0) := "1111";
  signal done    : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  -- Bytecode-compiled combinational proc: `(others => '1')` followed by indexed bit clear
  process(r_sel, r_busy)
    variable v_cs : std_logic_vector(3 downto 0);
  begin
    v_cs := (others => '1');
    if r_busy = '1' then
      v_cs(to_integer(r_sel)) := '0';
    end if;
    cs_comb <= v_cs;
  end process;

  -- Stimulate cs_vec(0) low after 3 rising edges
  process
  begin
    for i in 1 to 3 loop
      wait until rising_edge(clk);
    end loop;
    cs_vec(0) <= '0';
    wait;
  end process;

  process
    variable c   : t_counter;
    variable snk : t_sink;
    constant iv  : integer_vector := (10, 20, 12);
    variable ok  : boolean := false;
  begin
    -- 1. Nested local protected method arg must evaluate exactly ONCE!
    for i in 1 to 5 loop
      snk.push(c.next_val);
    end loop;
    assert c.calls = 5 report "protected arg evaluated wrong number of times" severity error;
    assert snk.total = 15 report "protected sink total mismatch" severity error;

    -- 2. Nested impure function accessing enclosing variable
    assert fmt_sum(4, 7) = 22 report "nested function fmt_sum failed" severity error;

    -- 3. Overload resolution: integer_vector vs std_logic_vector
    drive_bus(bus_a, iv);
    wait for 1 ns;
    assert bus_a = std_logic_vector(to_unsigned(42, 8)) report "integer_vector overload failed" severity error;

    -- 4. Wait-driven procedure with nested procedures mutating enclosing vars
    nested_driver(clk, bus_b, 4);
    wait for 1 ns;
    assert bus_b = std_logic_vector(to_unsigned(12, 8)) report "nested_driver failed" severity error;

    -- 5. Indexed signal bit `cs_vec(0)` & `ack_vec(1)` passed as live `signal` params
    await_bit_low(clk, cs_vec(0), ack_vec(1), ok);
    wait for 1 ns;
    assert ok report "await_bit_low timed out on cs_vec(0)" severity error;
    assert ack_vec = "0010" report "ack_vec(1) signal element out-param write failed" severity error;

    -- 6. Bytecode VM `StoreLocal` preserving Vec64 shape across `(others => '1')` + `v_cs(idx) := '0'`
    assert cs_comb = "1011" report "StoreLocal OthersLogic + StoreLocalIdx failed" severity error;

    done <= true;
    wait;
  end process;
end architecture sim;
"#;
        let design = elab_src(src, "tb_m15_reg");
        let mut sim = Simulator::new(&design);
        sim.run_until(500_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    }

    #[test]
    fn fail_loud_delta_cycle_oscillation_stops_with_error() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
entity tb_osc is end entity;
architecture sim of tb_osc is
  signal a : std_logic := '0';
begin
  a <= not a;
end architecture;
"#;
        let design = elab_src(src, "tb_osc");
        let mut sim = Simulator::new(&design);
        sim.run_until(100_000_000);
        assert!(sim.state.stopped, "oscillation should halt simulation");
        assert_eq!(sim.state.exit_code, 1);
        assert!(sim.state.errors > 0, "oscillation must record runtime error");
        assert!(
            sim.state
                .output_lines
                .iter()
                .any(|l| l.contains("delta-cycle limit") && l.contains("a")),
            "expected diagnostic naming oscillating signal `a`, got: {:?}",
            sim.state.output_lines
        );
    }

    #[test]
    fn fail_loud_div_by_zero_unresolved_proc_and_oob_ram() {
        // 1. Division by zero in interpreter process
        let div_src = r#"
entity tb_div0 is end entity;
architecture sim of tb_div0 is
begin
  process
    variable x : integer := 10;
    variable y : integer := 0;
    variable z : integer := 0;
  begin
    z := x / y;
    wait;
  end process;
end architecture;
"#;
        let d1 = elab_src(div_src, "tb_div0");
        let mut s1 = Simulator::new(&d1);
        s1.run_until(10_000_000);
        assert!(s1.state.errors > 0, "div-by-zero must fail loudly in strict mode");
        assert!(
            s1.state.output_lines.iter().any(|l| l.contains("by zero")),
            "got: {:?}",
            s1.state.output_lines
        );

        // 2. Unresolved procedure call: fails in strict mode, tolerated in permissive mode
        let proc_src = r#"
entity tb_unres is end entity;
architecture sim of tb_unres is
begin
  process
  begin
    nonexistent_helper(1, 2);
    wait;
  end process;
end architecture;
"#;
        let d2 = elab_src(proc_src, "tb_unres");
        let mut s2_strict = Simulator::new(&d2);
        s2_strict.run_until(10_000_000);
        assert!(s2_strict.state.errors > 0, "unresolved proc must fail in strict mode");
        assert!(
            s2_strict
                .state
                .output_lines
                .iter()
                .any(|l| l.contains("unresolved procedure call")),
            "got: {:?}",
            s2_strict.state.output_lines
        );
        let mut s2_perm = Simulator::new_with_strict(&d2, false);
        s2_perm.run_until(10_000_000);
        assert_eq!(s2_perm.state.errors, 0, "permissive mode should allow unresolved proc");

        // 3. Out-of-bounds RAM read & write in bytecode-compiled clocked process
        let ram_src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity tb_oob_ram is end entity;
architecture sim of tb_oob_ram is
  type t_ram is array (0 to 3) of std_logic_vector(7 downto 0);
  signal clk  : std_logic := '0';
  signal ram  : t_ram := (others => (others => '0'));
  signal addr : integer := 5;
  signal dout : std_logic_vector(7 downto 0) := (others => '0');
begin
  process(clk)
  begin
    if rising_edge(clk) then
      ram(addr) <= x"AA";
      dout <= ram(addr);
    end if;
  end process;
  process
  begin
    wait for 5 ns;
    clk <= '1';
    wait for 5 ns;
    wait;
  end process;
end architecture;
"#;
        let d3 = elab_src(ram_src, "tb_oob_ram");
        let mut s3 = Simulator::new(&d3);
        s3.run_until(50_000_000);
        assert!(s3.state.errors > 0, "OOB RAM access must fail loudly");
        assert!(
            s3.state
                .output_lines
                .iter()
                .any(|l| l.contains("outside of")),
            "got: {:?}",
            s3.state.output_lines
        );
    }

    #[test]
    fn bit_for_bit_output_determinism_across_repeated_runs() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity det_dut is
  port (
    i_clk_a : in  std_logic;
    i_clk_b : in  std_logic;
    i_en    : in  std_logic;
    o_cnt   : out unsigned(3 downto 0)
  );
end entity;

architecture rtl of det_dut is
  type t_fsm is (ST_IDLE, ST_RUN, ST_DONE);
  signal r_state : t_fsm := ST_IDLE;
  signal r_cnt   : unsigned(3 downto 0) := (others => '0');
  signal r_cross : std_logic := '0';
begin
  o_cnt <= r_cnt;
  process(i_clk_a)
  begin
    if rising_edge(i_clk_a) then
      case r_state is
        when ST_IDLE =>
          if i_en = '1' then
            r_state <= ST_RUN;
          end if;
        when ST_RUN =>
          if r_cnt = x"2" then
            r_state <= ST_DONE;
          else
            r_cnt <= r_cnt + 1;
          end if;
        when ST_DONE =>
          r_state <= ST_IDLE;
      end case;
    end if;
  end process;

  process(i_clk_b)
  begin
    if rising_edge(i_clk_b) then
      r_cross <= r_cnt(0);
    end if;
  end process;
end architecture;
"#;
        let d1 = elab_src(src, "det_dut");
        let d2 = elab_src(src, "det_dut");

        // 1. Static model JSON
        let sm1 = forkline_elab::to_static_model_json(&d1).to_string_compact();
        let sm2 = forkline_elab::to_static_model_json(&d2).to_string_compact();
        assert_eq!(sm1, sm2, "static_model JSON must be bit-for-bit deterministic");

        // 2. CDC report JSON
        let cdc1 = forkline_elab::analyze_cdc(&d1, &forkline_elab::CdcConfig::default())
            .to_json()
            .to_string_compact();
        let cdc2 = forkline_elab::analyze_cdc(&d2, &forkline_elab::CdcConfig::default())
            .to_json()
            .to_string_compact();
        assert_eq!(cdc1, cdc2, "CDC JSON must be bit-for-bit deterministic");

        // 3. Coverage JSON + LCOV + Cobertura
        let run_cov = |d: &forkline_elab::ElaboratedDesign| {
            let mut sim = Simulator::new(d);
            let plan = sim.enable_coverage(None);
            sim.run_until(50_000_000);
            let j = crate::coverage::coverage_to_json(
                d,
                None,
                &plan,
                sim.state.coverage.as_ref().unwrap(),
            );
            let lcov = crate::coverage::coverage_to_lcov(&j);
            let xml = crate::coverage::coverage_to_cobertura_xml(&j);
            (j.to_string_compact(), lcov, xml)
        };
        assert_eq!(run_cov(&d1), run_cov(&d2), "coverage outputs must be deterministic");

        // 4. Tier-2 AOT C99 source
        let p1 = crate::kernel::SimPlan::build(&d1);
        let p2 = crate::kernel::SimPlan::build(&d2);
        let aot1 = crate::aot::emit_aot_c99(&d1, &p1).c_source;
        let aot2 = crate::aot::emit_aot_c99(&d2, &p2).c_source;
        assert_eq!(aot1, aot2, "AOT C99 emission must be bit-for-bit deterministic");
    }

    #[test]
    fn m16_vhdl2008_edge_case_regressions() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package m16_reg_pkg is
  type t_word_arr is array (natural range <>) of std_logic_vector(31 downto 0);

  type t_rec is record
    vals : integer_vector(0 to 3);
    n    : natural;
  end record;

  type t_box is protected
    procedure set_entry(idx : natural; v : integer);
    impure function get_entry(idx : natural) return integer;
    impure function fmt_wrapped(s : string) return string;
  end protected;

  procedure copy_pin_init(signal pins : inout std_logic_vector);
  procedure clear_str(variable s : out string);
  procedure over_bus(data : t_word_arr; variable out_sum : out integer);
  procedure over_bus(data : integer_vector; variable out_sum : out integer);
  procedure record_time(variable ts_out : out time);
end package;

package body m16_reg_pkg is
  type t_box is protected body
    variable v_rec : t_rec := (vals => (others => 0), n => 0);

    procedure set_entry(idx : natural; v : integer) is
    begin
      v_rec.vals(idx) := v;
      v_rec.n := v_rec.n + 1;
    end procedure;

    impure function get_entry(idx : natural) return integer is
    begin
      return v_rec.vals(idx);
    end function;

    impure function fmt_wrapped(s : string) return string is
      variable buf : string(1 to 8) := (others => ' ');
      variable pos : natural := 1;
      -- Nested procedure inside a protected method!
      procedure p_emit(ch : character) is
      begin
        buf(pos) := ch;
        pos := pos + 1;
      end procedure;
    begin
      p_emit('[');
      for i in s'range loop
        p_emit(s(i));
      end loop;
      p_emit(']');
      return buf(1 to pos - 1);
    end function;
  end protected body;

  procedure copy_pin_init(signal pins : inout std_logic_vector) is
    variable hold : std_logic_vector(pins'range) := (others => '0');
  begin
    for i in pins'range loop
      if pins(i) = '1' or pins(i) = 'H' then
        hold(i) := '1';
      end if;
    end loop;
    pins <= hold;
  end procedure;

  procedure clear_str(variable s : out string) is
  begin
    s := (s'range => ' ');
    s(s'left to s'left + 1) := "OK";
  end procedure;

  procedure over_bus(data : t_word_arr; variable out_sum : out integer) is
    variable acc : integer := 0;
  begin
    for i in data'range loop
      acc := acc + to_integer(unsigned(data(i)));
    end loop;
    out_sum := acc;
  end procedure;

  procedure over_bus(data : integer_vector; variable out_sum : out integer) is
    variable tmp : t_word_arr(0 to data'length - 1);
  begin
    for i in 0 to data'length - 1 loop
      tmp(i) := std_logic_vector(to_unsigned(data(data'left + i), 32));
    end loop;
    over_bus(tmp, out_sum);
  end procedure;

  procedure record_time(variable ts_out : out time) is
    type t_ts is array (0 to 3) of time;
    variable ts : t_ts;
  begin
    ts(0) := now;
    ts_out := ts(0);
  end procedure;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.m16_reg_pkg.all;

entity tb_m16_reg is end entity;

architecture sim of tb_m16_reg is
  -- Exactly 9 enum variants (same count as std_ulogic): must remain Enum, NOT Logic9!
  type t_sm9 is (s0, s1, s2, s3, s4, s5, s6, s7, s8);
  signal clk       : std_logic := '0';
  signal sm        : t_sm9 := s0;
  signal reached   : boolean := false;
  -- Intentionally named `pins` to test formal parameter shadowing in `copy_pin_init(idle_pins)`!
  signal pins      : std_logic_vector(7 downto 0) := (others => '0');
  signal idle_pins : std_logic_vector(1 downto 0) := "10";
begin
  clk <= not clk after 5 ns;

  process(clk)
  begin
    if rising_edge(clk) then
      case sm is
        when s0 => sm <= s1;
        when s1 => sm <= s8;
        when s8 => reached <= true;
        when others => null;
      end case;
    end if;
  end process;

  process
    variable b      : t_box;
    variable buf    : string(1 to 6) := "xxxxxx";
    variable iv     : integer_vector(0 to 1) := (10, 32);
    variable sum_v  : integer := 0;
    variable t_snap : time := 0 ns;
    variable img1   : string(1 to 3);
  begin
    -- 1. IEEE 1076 std_logic'image includes single quotes
    img1 := std_logic'image('1');
    assert img1 = "'1'" and img1(2) = '1' report "std_logic'image mismatch" severity error;

    -- 2. Formal signal param `pins` must NOT be shadowed by architecture signal `pins`
    copy_pin_init(idle_pins);
    wait for 1 ns;
    assert idle_pins = "10" report "formal signal param shadowed by arch signal" severity error;

    -- 3. Range-choice aggregate `(s'range => ' ')`
    clear_str(buf);
    assert buf = "OK    " report "range-choice string aggregate failed" severity error;

    -- 4. Protected method nested procedure + `(others => 0)` array field mutation
    b.set_entry(0, 77);
    assert b.get_entry(0) = 77 report "record array field write on OthersLogic failed" severity error;
    assert b.fmt_wrapped("hi") = "[hi]" report "protected method nested proc failed" severity error;

    -- 5. Overload resolution: `integer_vector` vs `t_word_arr` (must not self-recurse!)
    over_bus(iv, sum_v);
    assert sum_v = 42 report "over_bus integer_vector -> t_word_arr failed" severity error;

    -- 6. Procedure-local array type of `time`
    wait for 25 ns;
    record_time(t_snap);
    assert t_snap = 26 ns report "local array of time returned wrong value" severity error;

    -- 7. 9-variant user enum FSM transitions cleanly
    wait for 30 ns;
    assert reached report "9-variant enum FSM misclassified as Logic9" severity error;
    wait;
  end process;
end architecture;
"#;
        let design = elab_src(src, "tb_m16_reg");
        let mut sim = Simulator::new(&design);
        sim.run_until(200_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    }

    #[test]
    fn verify_vm_cross_checks_alu_fsm_ram_without_divergence() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_verify_vm is end entity;

architecture sim of tb_verify_vm is
  type t_fsm is (S0, S1, S2, S3);
  type t_mem is array (0 to 15) of std_logic_vector(15 downto 0);
  signal clk   : std_logic := '0';
  signal st    : t_fsm := S0;
  signal acc   : unsigned(15 downto 0) := x"0001";
  signal s_acc : signed(15 downto 0) := to_signed(-3, 16);
  signal mem   : t_mem := (others => (others => '0'));
  signal rdata : std_logic_vector(15 downto 0) := (others => '0');
  signal comb  : std_logic_vector(15 downto 0) := (others => '0');
begin
  clk <= not clk after 5 ns;
  comb <= std_logic_vector(acc xor unsigned(s_acc));

  process(clk)
    variable idx : integer;
  begin
    if rising_edge(clk) then
      idx := to_integer(acc(3 downto 0));
      mem(idx) <= std_logic_vector(acc + 7);
      rdata <= mem((idx + 15) mod 16);
      case st is
        when S0 =>
          acc <= (acc sll 1) + 3;
          s_acc <= s_acc - 5;
          st <= S1;
        when S1 =>
          acc <= (acc srl 1) + unsigned(rdata);
          s_acc <= s_acc + 9;
          st <= S2;
        when S2 =>
          acc <= resize(acc(7 downto 0) * to_unsigned(5, 8), 16);
          st <= S3;
        when S3 =>
          acc <= acc xor x"A55A";
          st <= S0;
      end case;
    end if;
  end process;
end architecture;
"#;
        let design = elab_src(src, "tb_verify_vm");
        let mut sim = Simulator::new(&design);
        sim.set_verify_vm(true);
        sim.run_until(400_000_000);
        assert_eq!(sim.state.errors, 0, "VERIFY_VM errors: {:?}", sim.state.output_lines);
        assert!(
            sim.verify_vm_checks >= 50,
            "expected >=50 dual-verified VM executions, got {}",
            sim.verify_vm_checks
        );
    }

    /// Clean-room M17 regression test covering every semantic bug caught by
    /// `FORKLINE_VERIFY_VM=1` + `VHDLSmith` vs NVC/GHDL:
    /// 1. VM local vector variable initialized with `(others => '0')`
    /// 2. `UnaryOp::Minus` and `UnaryOp::Abs` on `signed` vectors
    /// 3. IEEE 1076 `numeric_std` multiply width (`a'length + b'length`)
    /// 4. Sign-preserving shrinking `resize(signed, smaller)`
    /// 5. All 6 VHDL-2008 unary reduction operators (`and/nand/or/nor/xor/xnor`)
    /// 6. `rotate_left` and `rotate_right` on `unsigned` & `signed`
    #[test]
    fn m17_numeric_std_signed_neg_abs_resize_mul_reductions_and_others_var_init() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_m17_reg is end entity;

architecture sim of tb_m17_reg is
  signal clk  : std_logic := '0';
  signal done : boolean := false;
  signal r_u  : unsigned(7 downto 0) := x"A5";
  signal r_s  : signed(7 downto 0) := to_signed(-41, 8);
  signal r_o1 : signed(7 downto 0) := (others => '0');
  signal r_o2 : signed(7 downto 0) := (others => '0');
  signal r_o3 : signed(5 downto 0) := (others => '0');
  signal r_o4 : unsigned(11 downto 0) := (others => '0');
  signal r_o5 : unsigned(7 downto 0) := (others => '0');
  signal r_rd : std_logic_vector(5 downto 0) := (others => '0');
begin
  clk <= not clk after 5 ns when not done else '0';

  process(clk)
    variable v_acc : unsigned(7 downto 0) := (others => '0');
  begin
    if rising_edge(clk) then
      -- 1. `(others => '0')` local vector var + xor/add inside loop
      v_acc := (others => '0');
      for k in 0 to 3 loop
        if r_u(k) = '1' then
          v_acc := v_acc + to_unsigned(k * 3 + 1, 8);
        else
          v_acc := v_acc xor shift_left(r_u, k);
        end if;
      end loop;
      r_o5 <= rotate_left(v_acc, 3) xor rotate_right(r_u, 2);

      -- 2. Unary `-` and `abs` on signed vector
      r_o1 <= -r_s;
      r_o2 <= abs r_s;

      -- 3. Sign-preserving shrinking resize on positive value with bit 5 = '1' (+40 = 0b0010_1000)
      --    IEEE 1076 numeric_std: resize(to_signed(40, 8), 6) = "001000" (+8), NOT "101000" (-24)!
      r_o3 <= resize(to_signed(40, 8), 6);

      -- 4. IEEE 1076 multiply result width = 6 + 6 = 12 bits (40 * 30 = 1200)
      r_o4 <= to_unsigned(40, 6) * to_unsigned(30, 6);

      -- 5. All 6 unary reduction operators on r_u = x"A5" = "10100101" (4 ones -> even parity)
      r_rd(0) <= xor std_logic_vector(r_u);
      r_rd(1) <= xnor std_logic_vector(r_u);
      r_rd(2) <= or std_logic_vector(r_u);
      r_rd(3) <= nor std_logic_vector(r_u);
      r_rd(4) <= and std_logic_vector(r_u);
      r_rd(5) <= nand std_logic_vector(r_u);
    end if;
  end process;

  process
  begin
    wait until rising_edge(clk);
    wait for 1 ns;
    assert r_o1 = to_signed(41, 8) report "unary minus on signed failed" severity error;
    assert r_o2 = to_signed(41, 8) report "unary abs on signed failed" severity error;
    assert r_o3 = to_signed(8, 6) report "shrinking signed resize failed to preserve sign bit" severity error;
    assert r_o4 = to_unsigned(1200, 12) report "6x6 multiply truncated below 12 bits" severity error;
    assert r_rd = "100110" report "unary reduction ops mismatch: " & to_string(r_rd) severity error;
    -- Manual check for r_o5:
    -- r_u = 0xA5 (bits 0=1,1=0,2=1,3=0):
    -- k=0 (1): v_acc = 0 + 1 = 0x01
    -- k=1 (0): v_acc = 0x01 xor (0xA5 << 1 = 0x4A) = 0x4B
    -- k=2 (1): v_acc = 0x4B + 7 = 0x52
    -- k=3 (0): v_acc = 0x52 xor (0xA5 << 3 = 0x28) = 0x7A
    -- rotl(0x7A, 3) = 0xD3; rotr(0xA5, 2) = 0x69; 0xD3 xor 0x69 = 0xBA
    assert r_o5 = x"BA" report "others var init / rotate mismatch" severity error;
    done <= true;
    wait;
  end process;
end architecture;
"#;
        let design = elab_src(src, "tb_m17_reg");
        let mut sim = Simulator::new(&design);
        sim.set_verify_vm(true);
        sim.run_until(100_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
        assert!(sim.verify_vm_checks >= 1);
    }

    #[test]
    fn oss_gauntlet_vhdl_idioms_end_to_end() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package gauntlet_pkg is
  type vec_neg_t is array (integer range <>) of std_ulogic;
  type rng_rec_t is record
    hi : integer;
    lo : integer;
  end record;
  function log2ceil(n : natural) return natural;
  function log2ceil(r : real) return natural;
  function neg_bounds(w : positive) return rng_rec_t;
  function norm_slice(v : vec_neg_t) return std_ulogic_vector;
end package;

package body gauntlet_pkg is
  function log2ceil(n : natural) return natural is
    variable v : natural := n * 2 - 1;
    variable c : natural := 0;
  begin
    while v > 1 loop
      v := v / 2;
      c := c + 1;
    end loop;
    return c;
  end function;

  function log2ceil(r : real) return natural is
    variable v : real := r;
    variable c : natural := 0;
  begin
    while v > 1.0 loop
      v := v / 2.0;
      c := c + 1;
    end loop;
    return c;
  end function;

  function neg_bounds(w : positive) return rng_rec_t is
    variable res : rng_rec_t;
  begin
    res.hi := w - 1;
    res.lo := -2;
    return res;
  end function;

  function norm_slice(v : vec_neg_t) return std_ulogic_vector is
    subtype norm_t is std_ulogic_vector(v'length - 1 downto 0);
    alias v_norm : std_ulogic_vector(v'length - 1 downto 0) is v;
    variable full : std_ulogic_vector(v'length downto 0) := (others => '0');
    variable sub  : std_ulogic_vector(v'length - 1 downto 0) := norm_t(v_norm);
  begin
    full(v'length - 1 downto 0) := sub;
    return full(sub'range);
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.gauntlet_pkg.all;

entity gauntlet_sub is
  generic (
    G_DEPTH : positive := 16;
    G_BASE  : std_ulogic_vector(31 downto 0) := x"80000000"
  );
  port (
    clk_i   : in  std_logic;
    we_i    : in  std_logic;
    addr_i  : in  std_logic_vector(log2ceil(G_DEPTH) - 1 downto 0);
    wdata_i : in  std_logic_vector(7 downto 0);
    bus_o   : out std_logic_vector(8 downto 0);
    neg_o   : out vec_neg_t(3 downto neg_bounds(4).lo)
  );
end entity;

architecture rtl of gauntlet_sub is
  type mem_t is array (0 to G_DEPTH - 1) of std_logic_vector(7 downto 0);
  shared variable mem_v : mem_t := (others => (others => '0'));
  signal wr_gate : std_logic;
  signal rd_q    : std_logic_vector(7 downto 0) := (others => '0');
  constant C_TOP_NIB : std_ulogic_vector(3 downto 0) := G_BASE(31 downto 28);
begin
  -- process(all) with default-then-override (same-delta last-write-wins coalescing)
  p_comb : process(all)
  begin
    wr_gate <= '0';
    if we_i = '1' then
      wr_gate <= '1';
    end if;
  end process;

  p_ram : process(clk_i)
  begin
    if rising_edge(clk_i) then
      if wr_gate = '1' then
        mem_v(to_integer(unsigned(addr_i))) := wdata_i;
      end if;
      rd_q <= mem_v(to_integer(unsigned(addr_i)));
    end if;
  end process;

  bus_o <= wr_gate & rd_q;
  neg_o <= vec_neg_t(C_TOP_NIB & "10");
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use work.gauntlet_pkg.all;

entity tb_oss_gauntlet is
end entity;

architecture sim of tb_oss_gauntlet is
  signal clk    : std_logic := '0';
  signal we     : std_logic := '0';
  signal addr   : std_logic_vector(3 downto 0) := (others => '0');
  signal wdata  : std_logic_vector(7 downto 0) := (others => '0');
  signal rdata  : std_logic_vector(7 downto 0);
  signal rflag  : std_logic;
  signal neg_s  : vec_neg_t(3 downto -2);
  signal done   : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  dut : entity work.gauntlet_sub
    port map (
      clk_i             => clk,
      we_i              => we,
      addr_i            => addr,
      wdata_i           => wdata,
      bus_o(7 downto 0) => rdata,
      bus_o(8)          => rflag,
      neg_o             => neg_s
    );

  process
    variable n : std_ulogic_vector(5 downto 0);
  begin
    -- Write 0xA1 to addr 3, 0xB2 to addr 7
    addr <= x"3"; wdata <= x"A1"; we <= '1';
    wait until rising_edge(clk);
    addr <= x"7"; wdata <= x"B2"; we <= '1';
    wait until rising_edge(clk);
    we <= '0';

    -- Read back addr 3 then addr 7
    addr <= x"3";
    wait until rising_edge(clk);
    wait for 1 ns;
    assert rdata = x"A1" and rflag = '0' report "BRAM addr 3 mismatch" severity error;

    addr <= x"7";
    wait until rising_edge(clk);
    wait for 1 ns;
    assert rdata = x"B2" report "BRAM addr 7 mismatch" severity error;

    -- Verify negative-bound custom vector + alias/subtype/range normalization + hex generic
    n := norm_slice(neg_s);
    assert n = "100010" report "neg_s norm_slice mismatch: " & to_string(n) severity error;

    done <= true;
    wait;
  end process;
end architecture;
"#;
        let design = elab_src(src, "tb_oss_gauntlet");
        let mut sim = Simulator::new(&design);
        sim.run_until(200_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    }

    #[test]
    fn others_zero_integer_array_signal_and_var() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_int_arr_others is end entity;

architecture sim of tb_int_arr_others is
  type t_cnt_arr is array (0 to 3) of natural range 0 to 8;
  signal r_cnt : t_cnt_arr := (others => 0);
  signal r_one : t_cnt_arr := (others => 1);
begin
  process
    variable v_arr : t_cnt_arr := (others => 0);
  begin
    wait for 1 ns;
    assert r_cnt(0) = 0 and r_cnt(3) = 0
      report "r_cnt init failed" severity error;
    assert r_one(0) = 1 and r_one(3) = 1
      report "r_one init failed" severity error;
    assert v_arr(0) = 0 and v_arr(3) = 0
      report "v_arr init failed" severity error;
    r_cnt <= (others => 1);
    wait for 1 ns;
    assert r_cnt(2) = 1 report "r_cnt assign (others => 1) failed" severity error;
    r_cnt <= (others => 0);
    wait for 1 ns;
    assert r_cnt(2) = 0 report "r_cnt assign (others => 0) failed" severity error;
    wait;
  end process;
end architecture;
"#;
        let design = elab_src(src, "tb_int_arr_others");
        let mut sim = Simulator::new(&design);
        sim.run_until(20_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    }

    #[test]
    fn subprog_local_array_of_slv_others_and_vm_concat_u() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_f02_f03 is end entity;

architecture sim of tb_f02_f03 is
  signal a : std_logic;
  signal b : std_logic;
  signal c : std_logic_vector(1 downto 0);

  procedure p_fill(signal out_v : out std_logic_vector(7 downto 0)) is
    type t_lbytes is array (0 to 3) of std_logic_vector(7 downto 0);
    variable v_lb : t_lbytes;
  begin
    v_lb := (others => (others => '0'));
    v_lb(2) := x"A5";
    out_v <= v_lb(2);
  end procedure;
  signal res : std_logic_vector(7 downto 0) := (others => '0');
begin
  c <= a & b;

  process
  begin
    wait for 1 ns;
    assert c = "UU" report "concat of U signals diverged" severity error;
    p_fill(res);
    wait for 1 ns;
    assert res = x"A5" report "local array of slv write failed" severity error;
    a <= '1';
    b <= '0';
    wait for 1 ns;
    assert c = "10" report "concat post-10 failed" severity error;
    wait;
  end process;
end architecture;
"#;
        let design = elab_src(src, "tb_f02_f03");
        let mut sim = Simulator::new(&design);
        sim.verify_vm = true;
        sim.run_until(20_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    }

    #[test]
    fn subprog_default_others_logic_param() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_f04 is end entity;

architecture sim of tb_f04 is
  function f_xor_mask(
    v    : std_logic_vector(31 downto 0);
    mask : std_logic_vector(31 downto 0) := (others => '0')
  ) return std_logic_vector is
  begin
    return v xor mask;
  end function;
begin
  process
    variable v1 : std_logic_vector(31 downto 0);
    variable v2 : std_logic_vector(31 downto 0);
  begin
    v1 := f_xor_mask(x"12345678");
    assert v1 = x"12345678" report "default (others => '0') param failed: " & to_string(v1) severity error;
    v2 := f_xor_mask(x"12345678", (others => '1'));
    assert v2 = x"EDCBA987" report "explicit (others => '1') param failed: " & to_string(v2) severity error;
    wait;
  end process;
end architecture;
"#;
        let design = elab_src(src, "tb_f04");
        let mut sim = Simulator::new(&design);
        sim.verify_vm = true;
        sim.run_until(10_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    }

    #[test]
    fn array_of_vec_aggregate_and_process_local_subprog_scope() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_f05_f06 is end entity;

architecture sim of tb_f05_f06 is
  type t_bytes is array (natural range <>) of std_logic_vector(7 downto 0);
  type t_ram is array (0 to 3) of std_logic_vector(7 downto 0);
  signal r_ram : t_ram := (0 => x"AA", others => x"00");
  signal out_b0 : std_logic_vector(7 downto 0) := (others => '0');
  signal out_b3 : std_logic_vector(7 downto 0) := (others => '0');
  signal out_sum : integer := 0;
begin
  process
    constant c_BYTES : t_bytes(0 to 3) := (x"10", x"21", x"32", x"43");
    variable v_acc   : integer := 0;

    procedure p_bump(constant k : in integer) is
    begin
      wait for 1 ns;
      v_acc := v_acc + k;
    end procedure;
  begin
    assert r_ram(0) = x"AA" and r_ram(3) = x"00"
      report "r_ram indexed+others initializer mismatch" severity error;
    out_b0 <= c_BYTES(0);
    out_b3 <= c_BYTES(3);
    p_bump(5);
    p_bump(7);
    out_sum <= v_acc;
    wait for 1 ns;
    assert out_b0 = x"10" and out_b3 = x"43"
      report "c_BYTES aggregate mismatch" severity error;
    assert out_sum = 12
      report "process-local procedure failed to mutate process variable" severity error;
    wait;
  end process;
end architecture;
"#;
        let design = elab_src(src, "tb_f05_f06");
        let mut sim = Simulator::new(&design);
        sim.run_until(20_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    }

    #[test]
    fn const_port_to_indexed_grandchild_and_vm_persistent_local_9state() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity gc_leaf is
  port (
    i_clk : in  std_logic;
    d0    : in  std_logic;
    d1    : in  std_logic;
    o_q   : out std_logic_vector(1 downto 0)
  );
end entity;

architecture rtl of gc_leaf is
  signal r_shift : std_logic_vector(3 downto 0); -- starts 'U'
  signal r_out   : std_logic := '0';
begin
  o_q <= d1 & d0;

  -- Persistent local var process reading 'U' vector must fall back cleanly to 9-state EvalCtx!
  process (i_clk)
    variable v_idx : natural range 0 to 1 := 0;
  begin
    if falling_edge(i_clk) then
      r_out <= r_shift(v_idx * 2 + 1);
      if v_idx = 0 then
        v_idx := 1;
      else
        v_idx := 0;
      end if;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity mid_wrap is
  generic (g_GEN : boolean := true);
  port (
    i_clk  : in  std_logic;
    i_word : in  std_logic_vector(1 downto 0);
    o_q    : out std_logic_vector(1 downto 0)
  );
end entity;

architecture rtl of mid_wrap is
begin
  gen_hw : if g_GEN generate
    u_leaf : entity work.gc_leaf
      port map (
        i_clk => i_clk,
        d0    => i_word(0),
        d1    => i_word(1),
        o_q   => o_q
      );
  end generate;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity tb_f09_f10 is end entity;

architecture sim of tb_f09_f10 is
  constant c_PAT : std_logic_vector(1 downto 0) := "10";
  signal clk   : std_logic := '0';
  signal q_out : std_logic_vector(1 downto 0);
begin
  clk <= not clk after 5 ns;
  u_mid : entity work.mid_wrap
    port map (
      i_clk  => clk,
      i_word => c_PAT,
      o_q    => q_out
    );

  process
  begin
    wait for 12 ns;
    assert q_out = "10"
      report "constant->indexed grandchild port propagation failed"
      severity error;
    wait;
  end process;
end architecture;
"#;
        let design = elab_src(src, "tb_f09_f10");
        let mut sim = Simulator::new(&design);
        sim.verify_vm = true;
        sim.run_until(20_000_000);
        assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    }
}
