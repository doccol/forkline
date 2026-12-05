use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::{
    FuzzConfig, FuzzFindingKind, Simulator, emit_fuzz_repro_vhdl, replay_finding_to_wave,
    run_cow_fuzz_campaign,
};

fn elab_src(src: &str, top: &str) -> (SourceDb, forkline_elab::ElaboratedDesign) {
    let mut db = SourceDb::new();
    let fid = db.add_file("fuzz_dut.vhd", src.to_string());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "sema errors: {:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elaborate");
    (db, design)
}

#[test]
fn cow_fuzzer_cracks_multi_stage_fsm_magic_opcode_shrinks_and_reproduces_in_vhdl() {
    // 4-stage lock FSM gated by 8-bit + 16-bit magic constants (`x"A5"`, `x"5A"`, `x"CAFE"`).
    // Random brute force without CoW state snapshotting + HIR constant dictionary would take
    // millions of cycles; `forkline fuzz` cracks it in milliseconds and shrinks it to <= 4 cycles!
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity lock_fsm_dut is
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_en    : in  std_logic;
    i_op    : in  std_logic_vector(7 downto 0);
    i_magic : in  std_logic_vector(15 downto 0);
    o_alarm : out std_logic
  );
end entity lock_fsm_dut;

architecture rtl of lock_fsm_dut is
  type t_state is (S_IDLE, S_ARMED, S_AUTH, S_BOOM);
  signal r_state : t_state := S_IDLE;
begin
  o_alarm <= '1' when r_state = S_BOOM else '0';

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_state <= S_IDLE;
      elsif i_en = '1' then
        case r_state is
          when S_IDLE =>
            if i_op = x"A5" then
              r_state <= S_ARMED;
            end if;
          when S_ARMED =>
            if i_op = x"5A" then
              r_state <= S_AUTH;
            end if;
          when S_AUTH =>
            if i_magic = x"CAFE" then
              r_state <= S_BOOM;
              assert false report "LOCK_FSM_BUG_TRIGGERED" severity failure;
            end if;
          when S_BOOM =>
            r_state <= S_BOOM;
        end case;
      end if;
    end if;
  end process;
end architecture rtl;
"#;

    let (db, design) = elab_src(src, "lock_fsm_dut");
    let cfg = FuzzConfig {
        budget_ms: 4_000,
        max_iters: 4_000,
        jobs: 2,
        seed: 0x1234_5678_9ABC_DEF0,
        ..FuzzConfig::default()
    };
    let report = run_cow_fuzz_campaign(&design, Some(&db), &cfg).expect("fuzz campaign");
    assert!(
        !report.findings.is_empty(),
        "expected fuzzer to crack 4-stage magic FSM! iters={}, corpus={}, final_cov={:?}",
        report.iterations,
        report.corpus_size,
        report.final_coverage
    );
    let f = &report.findings[0];
    match &f.kind {
        FuzzFindingKind::AssertionFailure { message } => {
            assert!(
                message.contains("LOCK_FSM_BUG_TRIGGERED"),
                "unexpected failure message: {message}"
            );
        }
        other => panic!("expected AssertionFailure, got {other:?}"),
    }
    assert!(
        f.shrunk_cycles <= 4 && f.shrunk_cycles >= 3,
        "expected shrunk trace of 3..=4 cycles (orig {}), got {}",
        f.original_cycles,
        f.shrunk_cycles
    );
    assert!(
        report.final_coverage.fsm_hit >= 3,
        "expected FSM states/edges explored: {:?}",
        report.final_coverage
    );

    // Emit standalone VHDL-2008 reproducer TB and prove it compiles & hits the exact bug!
    let tb_vhdl = emit_fuzz_repro_vhdl(&design, &report, f, "tb_fuzz_repro");
    let combined = format!("{src}\n{tb_vhdl}");
    let (_, repro_design) = elab_src(&combined, "tb_fuzz_repro");
    let mut repro_sim = Simulator::new(&repro_design);
    repro_sim.set_quiet(true);
    repro_sim.run_until(500_000_000);
    assert!(
        repro_sim.state.errors > 0,
        "emitted VHDL reproducer TB did not trigger the bug! output={:?}",
        repro_sim.state.output_lines
    );
    assert!(
        repro_sim
            .state
            .output_lines
            .iter()
            .any(|l| l.contains("LOCK_FSM_BUG_TRIGGERED")),
        "emitted TB missing expected assertion message: {:?}",
        repro_sim.state.output_lines
    );

    // Also verify FST waveform replay succeeds cleanly
    let tmp_fst = std::env::temp_dir().join(format!(
        "forkline_fuzz_repro_{}.fst",
        std::process::id()
    ));
    replay_finding_to_wave(&design, &cfg, f, &tmp_fst).expect("replay to fst");
    assert!(
        std::fs::metadata(&tmp_fst).map(|m| m.len()).unwrap_or(0) > 64,
        "emitted FST wave was empty"
    );
    let _ = std::fs::remove_file(&tmp_fst);
}

#[test]
fn cow_fuzzer_catches_xguard_output_bug_and_target_reachability() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity xprop_and_target_dut is
  port (
    i_clk   : in  std_logic;
    i_rst_n : in  std_logic;
    i_sel   : in  std_logic_vector(3 downto 0);
    o_data  : out std_logic_vector(7 downto 0)
  );
end entity xprop_and_target_dut;

architecture rtl of xprop_and_target_dut is
  signal r_secret : std_logic_vector(7 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst_n = '0' then
        o_data   <= x"00";
        r_secret <= x"00";
      else
        if i_sel = x"B" then
          o_data <= (others => 'X');
        elsif i_sel = x"D" then
          r_secret <= x"42";
          o_data   <= x"42";
        else
          o_data <= x"11";
        end if;
      end if;
    end if;
  end process;
end architecture rtl;
"#;

    let (db, design) = elab_src(src, "xprop_and_target_dut");

    // 1. `--xguard` catches 'X' propagation on o_data and shrinks to 1 cycle!
    let xcfg = FuzzConfig {
        budget_ms: 2_000,
        max_iters: 500,
        jobs: 2,
        xguard: true,
        seed: 42,
        ..FuzzConfig::default()
    };
    let xrep = run_cow_fuzz_campaign(&design, Some(&db), &xcfg).expect("xguard fuzz");
    assert!(!xrep.findings.is_empty(), "expected xguard to find X on o_data");
    assert!(
        matches!(
            &xrep.findings[0].kind,
            FuzzFindingKind::XPropagation { port, .. } if port == "o_data"
        ),
        "unexpected finding: {:?}",
        xrep.findings[0].kind
    );
    assert_eq!(
        xrep.findings[0].shrunk_cycles, 1,
        "xguard bug should shrink to 1 cycle"
    );

    // 2. `--target` synthesizes a trace reaching internal signal `r_secret = 0x42`
    let tcfg = FuzzConfig {
        budget_ms: 2_000,
        max_iters: 500,
        jobs: 2,
        target: Some(("r_secret".to_owned(), "0x42".to_owned())),
        seed: 7,
        ..FuzzConfig::default()
    };
    let trep = run_cow_fuzz_campaign(&design, Some(&db), &tcfg).expect("target fuzz");
    assert!(
        !trep.findings.is_empty(),
        "expected fuzzer to reach target r_secret=0x42"
    );
    assert!(matches!(
        &trep.findings[0].kind,
        FuzzFindingKind::TargetReached { .. }
    ));
    assert_eq!(
        trep.findings[0].shrunk_cycles, 1,
        "target reachability should shrink to 1 cycle"
    );
}
