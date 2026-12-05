use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, ElaboratedDesign, elaborate};
use forkline_formal::{
    AtpgConfig, AtpgOutcome, FormalFaultKind, emit_atpg_vhdl_testbench, resolve_solver_bin,
    run_atpg_campaign,
};
use forkline_sema::SemaWorkspace;

fn elab(src: &str, top: &str) -> ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file("atpg_test.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "sema: {:?}", ws.diags.items());
    elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elaboration failed")
}

#[test]
fn tmr_voter_proves_all_single_channel_faults_safe_and_catches_broken_voter() {
    if resolve_solver_bin("z3").is_none() {
        return;
    }
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tmr_ok is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_val : out unsigned(3 downto 0)
  );
end entity tmr_ok;

architecture rtl of tmr_ok is
  signal r_a   : unsigned(3 downto 0) := (others => '0');
  signal r_b   : unsigned(3 downto 0) := (others => '0');
  signal r_c   : unsigned(3 downto 0) := (others => '0');
  signal w_maj : unsigned(3 downto 0);
begin
  w_maj <= (r_a and r_b) or (r_b and r_c) or (r_a and r_c);
  o_val <= w_maj;

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_a <= (others => '0');
        r_b <= (others => '0');
        r_c <= (others => '0');
      elsif i_en = '1' then
        r_a <= w_maj + 1;
        r_b <= w_maj + 1;
        r_c <= w_maj + 1;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tmr_buggy is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_val : out unsigned(3 downto 0)
  );
end entity tmr_buggy;

architecture rtl of tmr_buggy is
  signal r_a   : unsigned(3 downto 0) := (others => '0');
  signal r_b   : unsigned(3 downto 0) := (others => '0');
  signal r_c   : unsigned(3 downto 0) := (others => '0');
  signal w_maj : unsigned(3 downto 0);
begin
  -- Bug: voter omits r_c, so a single-channel fault in r_a escapes to o_val!
  w_maj <= r_a and r_b;
  o_val <= w_maj;

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_a <= (others => '0');
        r_b <= (others => '0');
        r_c <= (others => '0');
      elsif i_en = '1' then
        r_a <= w_maj + 1;
        r_b <= w_maj + 1;
        r_c <= w_maj + 1;
      end if;
    end if;
  end process;
end architecture rtl;
"#;

    // 1. Clean TMR: EVERY bit of r_a under SA0, SA1, and symbolic SeuAnyCycle must be PROVED SAFE for all time!
    let d_ok = elab(src, "tmr_ok");
    let cfg = AtpgConfig {
        cycles: 4,
        prove: true,
        models: vec![
            FormalFaultKind::StuckAt0,
            FormalFaultKind::StuckAt1,
            FormalFaultKind::SeuAnyCycle,
        ],
        target_signals: vec!["r_a".to_owned()],
        strict: true,
        ..AtpgConfig::default()
    };
    let rep_ok = run_atpg_campaign(&d_ok, &cfg, "z3").expect("atpg tmr_ok");
    assert_eq!(rep_ok.total_faults, 12, "4 bits x 3 models = 12 faults");
    assert_eq!(
        rep_ok.proved_safe, 12,
        "all 12 single-channel TMR faults must be PROVED SAFE for all time: {:?}",
        rep_ok.results
    );
    assert_eq!(rep_ok.detectable, 0);

    // 2. Buggy voter: single-channel fault on r_a[0] is DETECTABLE with a synthesized ATPG witness!
    let d_bug = elab(src, "tmr_buggy");
    let cfg_bug = AtpgConfig {
        cycles: 4,
        prove: true,
        models: vec![FormalFaultKind::StuckAt0, FormalFaultKind::SeuAnyCycle],
        target_signals: vec!["r_a".to_owned()],
        max_faults: 2,
        strict: true,
        ..AtpgConfig::default()
    };
    let rep_bug = run_atpg_campaign(&d_bug, &cfg_bug, "z3").expect("atpg tmr_buggy");
    assert_eq!(rep_bug.detectable, 2, "broken voter must expose r_a[0] faults");
    assert!(
        rep_bug.results.iter().all(|r| r.witness.is_some()),
        "each detectable fault must include a concrete ATPG witness"
    );
}

#[test]
fn masked_msb_proved_safe_while_active_bits_yield_atpg_vectors() {
    if resolve_solver_bin("z3").is_none() {
        return;
    }
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity masked_cnt is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_low : out unsigned(3 downto 0)
  );
end entity masked_cnt;

architecture rtl of masked_cnt is
  signal r_cnt : unsigned(3 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_cnt <= (others => '0');
      elsif i_en = '1' then
        r_cnt <= r_cnt + 1;
      end if;
    end if;
  end process;
  -- Bit 3 is permanently masked out and never feeds back into lower bits!
  o_low <= r_cnt and "0111";
end architecture rtl;
"#;

    let d = elab(src, "masked_cnt");
    let cfg = AtpgConfig {
        cycles: 6,
        prove: true,
        models: vec![FormalFaultKind::StuckAt0, FormalFaultKind::StuckAt1],
        strict: true,
        ..AtpgConfig::default()
    };
    let rep = run_atpg_campaign(&d, &cfg, "z3").expect("atpg masked_cnt");
    assert_eq!(rep.total_faults, 8, "4 bits x 2 models = 8 faults");
    assert_eq!(rep.proved_safe, 2, "bit 3 SA0 & SA1 must be proved safe");
    assert_eq!(rep.detectable, 6, "bits 0..2 SA0 & SA1 must be detectable");

    for r in &rep.results {
        if r.bit == 3 {
            assert!(
                matches!(r.outcome, AtpgOutcome::ProvedSafe { .. }),
                "expected bit 3 ({}) ProvedSafe, got {:?}",
                r.model.as_str(),
                r.outcome
            );
        } else {
            assert!(
                matches!(r.outcome, AtpgOutcome::Detectable { .. }),
                "expected bit {} ({}) Detectable, got {:?}",
                r.bit,
                r.model.as_str(),
                r.outcome
            );
            assert!(r.witness.is_some());
        }
    }

    let tb = emit_atpg_vhdl_testbench(&d, &rep, "i_clk");
    assert!(tb.contains("entity tb_masked_cnt_atpg is"));
    assert!(tb.contains("ATPG_SUITE_DONE patterns=6"));
}
