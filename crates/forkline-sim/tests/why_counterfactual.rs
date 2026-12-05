use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, ElaboratedDesign, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::{WhatIfIntervention, WhyConfig, run_whatif, run_why_root_cause};

fn elab(src: &str, top: &str) -> (SourceDb, ElaboratedDesign) {
    let mut db = SourceDb::new();
    let fid = db.add_file("why_test.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "sema: {:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elaborate");
    (db, design)
}

#[test]
fn auto_root_cause_pinpoints_earliest_pipeline_stage_and_cures_testbench() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity pipe3_bug is
  port (
    i_clk     : in  std_logic;
    i_glitch  : in  std_logic;
    i_data    : in  unsigned(7 downto 0);
    o_data    : out unsigned(7 downto 0)
  );
end entity pipe3_bug;

architecture rtl of pipe3_bug is
  signal r_s1 : unsigned(7 downto 0) := (others => '0');
  signal r_s2 : unsigned(7 downto 0) := (others => '0');
  signal r_s3 : unsigned(7 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_glitch = '1' then
        r_s1 <= x"00"; -- BUG: accidental zeroing corrupts stage 1!
      else
        r_s1 <= i_data;
      end if;
      r_s2 <= r_s1;
      r_s3 <= r_s2;
    end if;
  end process;
  o_data <= r_s3;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_pipe3 is
end entity tb_pipe3;

architecture sim of tb_pipe3 is
  signal s_clk    : std_logic := '0';
  signal s_glitch : std_logic := '0';
  signal s_in     : unsigned(7 downto 0) := x"5A";
  signal s_out    : unsigned(7 downto 0);
begin
  u_dut : entity work.pipe3_bug
    port map (i_clk => s_clk, i_glitch => s_glitch, i_data => s_in, o_data => s_out);

  p_tb : process
  begin
    -- Cycle 1..2: fill pipeline with 0x5A
    for k in 1 to 5 loop
      if k = 3 then
        s_glitch <= '1';
      else
        s_glitch <= '0';
      end if;
      s_clk <= '0'; wait for 5 ns;
      s_clk <= '1'; wait for 5 ns;
      if k = 5 then
        assert s_out = x"5A" report "PIPE_MISMATCH" severity error;
      end if;
    end loop;
    wait;
  end process;
end architecture sim;
"#;

    let (db, design) = elab(src, "tb_pipe3");
    let cfg = WhyConfig {
        stop_fs: 200_000_000, // 200 ns
        scope: Some(".tb_pipe3.u_dut".to_owned()),
        ..WhyConfig::default()
    };
    let rep = run_why_root_cause(&design, Some(&db), &cfg).expect("why root cause");
    assert!(rep.failed, "expected tb_pipe3 to fail");
    assert!(!rep.causes.is_empty(), "expected at least one curing cause");
    // Top-ranked cause must be upstream (r_s1 or i_glitch at cycle 3), NOT just the final o_data!
    let top = &rep.causes[0];
    assert!(top.cured_to_stop, "expected top cause to cure full run");
    assert!(
        top.signal_path.contains("r_s1") || top.signal_path.contains("i_glitch"),
        "expected earliest upstream root cause on r_s1 or i_glitch, got: {:?}",
        rep.causes
    );
}

#[test]
fn auto_root_cause_catches_off_by_one_counter_and_whatif_emits_dual_vcd() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_off_by_one is
end entity tb_off_by_one;

architecture sim of tb_off_by_one is
  signal s_clk : std_logic := '0';
  signal r_cnt : unsigned(7 downto 0) := (others => '0');
begin
  process(s_clk)
  begin
    if rising_edge(s_clk) then
      if r_cnt = to_unsigned(2, 8) then
        r_cnt <= r_cnt + 2; -- BUG: skips 3 and jumps to 4!
      else
        r_cnt <= r_cnt + 1;
      end if;
    end if;
  end process;

  p_tb : process
  begin
    for k in 1 to 4 loop
      s_clk <= '0'; wait for 5 ns;
      s_clk <= '1'; wait for 5 ns;
    end loop;
    assert r_cnt = to_unsigned(4, 8) report "COUNT_OFF_BY_ONE" severity error;
    wait;
  end process;
end architecture sim;
"#;

    let (db, design) = elab(src, "tb_off_by_one");
    let cfg = WhyConfig {
        stop_fs: 100_000_000,
        ..WhyConfig::default()
    };
    let rep = run_why_root_cause(&design, Some(&db), &cfg).expect("why off_by_one");
    assert!(rep.failed);
    assert!(
        rep.causes.iter().any(|c| c.signal_path.ends_with(".r_cnt") && c.cured_to_stop),
        "expected curing dec_1 intervention on r_cnt, got: {:?}",
        rep.causes
    );

    // Explicit What-If: deposit r_cnt := 3 at 25 ns (right after buggy jump to 4) and emit Dual-Universe VCD!
    let wrep = run_whatif(
        &design,
        &[WhatIfIntervention {
            signal_path: "r_cnt".to_owned(),
            value_str: "3".to_owned(),
            at_fs: 25_000_000,
            release_fs: None,
            is_deposit: true,
        }],
        100_000_000,
        true,
    )
    .expect("run_whatif");
    assert_eq!(wrep.orig_errors, 1);
    assert_eq!(wrep.whatif_errors, 0);
    assert!(wrep.cured, "expected explicit what-if deposit to cure failure");
    assert!(!wrep.diffs_at_stop.is_empty());
    let vcd = wrep.dual_vcd.as_deref().expect("dual vcd");
    assert!(vcd.contains("$scope module orig $end"));
    assert!(vcd.contains("$scope module whatif $end"));
}
