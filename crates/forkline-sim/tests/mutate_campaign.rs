use std::path::PathBuf;

use forkline_elab::ElaboratedDesign;
use forkline_sim::{MutantEquivVerdict, MutateConfig, run_mutation_campaign};

#[test]
fn mutation_campaign_distinguishes_strong_vs_weak_tb_and_is_deterministic_parallel() {
    let dut_src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity mini_alu is
  port (
    i_op : in  std_logic;
    i_a  : in  unsigned(7 downto 0);
    i_b  : in  unsigned(7 downto 0);
    o_y  : out unsigned(7 downto 0)
  );
end entity mini_alu;

architecture rtl of mini_alu is
begin
  process(all)
  begin
    if i_op = '0' then
      o_y <= i_a + i_b;
    else
      o_y <= i_a - i_b;
    end if;
  end process;
end architecture rtl;
"#;

    let weak_tb = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_weak is end entity;
architecture sim of tb_weak is
  signal s_op : std_logic := '0';
  signal s_a  : unsigned(7 downto 0) := to_unsigned(5, 8);
  signal s_b  : unsigned(7 downto 0) := to_unsigned(0, 8);
  signal s_y  : unsigned(7 downto 0);
begin
  u_dut : entity work.mini_alu port map (i_op => s_op, i_a => s_a, i_b => s_b, o_y => s_y);
  process
  begin
    -- Weak test: 5 + 0 = 5 and 5 - 0 = 5, so `+` <-> `-` and `i_op` polarity survive!
    wait for 10 ns;
    assert s_y = to_unsigned(5, 8) severity error;
    wait;
  end process;
end architecture;
"#;

    let strong_tb = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_strong is end entity;
architecture sim of tb_strong is
  signal s_op : std_logic := '0';
  signal s_a  : unsigned(7 downto 0) := to_unsigned(10, 8);
  signal s_b  : unsigned(7 downto 0) := to_unsigned(3, 8);
  signal s_y  : unsigned(7 downto 0);
begin
  u_dut : entity work.mini_alu port map (i_op => s_op, i_a => s_a, i_b => s_b, o_y => s_y);
  process
  begin
    s_op <= '0'; s_a <= to_unsigned(10, 8); s_b <= to_unsigned(3, 8);
    wait for 10 ns;
    assert s_y = to_unsigned(13, 8) severity error;
    s_op <= '1'; s_a <= to_unsigned(10, 8); s_b <= to_unsigned(3, 8);
    wait for 10 ns;
    assert s_y = to_unsigned(7, 8) severity error;
    wait;
  end process;
end architecture;
"#;

    let sources = vec![
        (PathBuf::from("mini_alu.vhd"), "work".to_owned(), dut_src.to_owned()),
        (PathBuf::from("tb_weak.vhd"), "work".to_owned(), weak_tb.to_owned()),
        (PathBuf::from("tb_strong.vhd"), "work".to_owned(), strong_tb.to_owned()),
    ];

    type NoEquiv = fn(&ElaboratedDesign, &ElaboratedDesign) -> MutantEquivVerdict;

    let cfg_weak = MutateConfig {
        top: "tb_weak".to_owned(),
        dut: Some("mini_alu".to_owned()),
        jobs: 1,
        ..MutateConfig::default()
    };
    let rep_weak = run_mutation_campaign::<NoEquiv>(&sources, &cfg_weak, None).expect("weak mutate");
    assert!(rep_weak.total_mutants >= 4);
    assert!(
        rep_weak.survived >= 2,
        "weak TB must leave surviving mutants: {:?}",
        rep_weak.results
    );

    let cfg_strong_1 = MutateConfig {
        top: "tb_strong".to_owned(),
        dut: Some("mini_alu".to_owned()),
        jobs: 1,
        ..MutateConfig::default()
    };
    let cfg_strong_4 = MutateConfig {
        jobs: 4,
        ..cfg_strong_1.clone()
    };
    let rep_s1 = run_mutation_campaign::<NoEquiv>(&sources, &cfg_strong_1, None).expect("s1");
    let rep_s4 = run_mutation_campaign::<NoEquiv>(&sources, &cfg_strong_4, None).expect("s4");

    assert_eq!(rep_s1.killed, rep_s4.killed, "-j 1 must match -j 4 deterministically");
    assert_eq!(rep_s1.survived, rep_s4.survived);
    assert!(
        rep_s1.mutation_score_pct > rep_weak.mutation_score_pct,
        "strong TB ({:.1}%) must outscore weak TB ({:.1}%)",
        rep_s1.mutation_score_pct,
        rep_weak.mutation_score_pct
    );
    assert_eq!(rep_s1.survived, 0, "strong TB should kill all mini_alu mutants");
}
