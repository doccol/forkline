use std::path::PathBuf;

use forkline_elab::ElaboratedDesign;
use forkline_sim::{FixConfig, FormalPatchVerdict, run_cegar_fix};

#[test]
fn cegar_fixes_off_by_one_counter_inverted_reset_and_accidental_overwrite() {
    // 1. Off-by-one increment (`r_cnt + 2` -> `r_cnt + 1`)
    let src_cnt = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_cnt_bug is
end entity tb_cnt_bug;

architecture sim of tb_cnt_bug is
  signal s_clk : std_logic := '0';
  signal r_cnt : unsigned(7 downto 0) := (others => '0');
begin
  process(s_clk)
  begin
    if rising_edge(s_clk) then
      if r_cnt = to_unsigned(2, 8) then
        r_cnt <= r_cnt + 2;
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
    assert r_cnt = to_unsigned(4, 8) report "OFF_BY_ONE" severity error;
    wait;
  end process;
end architecture sim;
"#;
    let sources = vec![(PathBuf::from("cnt_bug.vhd"), "work".to_owned(), src_cnt.to_owned())];
    let cfg = FixConfig {
        top: "tb_cnt_bug".to_owned(),
        stop_fs: 100_000_000,
        ..FixConfig::default()
    };
    let rep = run_cegar_fix::<fn(&ElaboratedDesign) -> FormalPatchVerdict>(&sources, &cfg, None)
        .expect("fix cnt_bug");
    assert!(!rep.already_passing);
    assert!(!rep.patches.is_empty(), "expected verified patch for off-by-one bug");
    assert!(
        rep.patches[0].patched_line.contains("r_cnt + 1"),
        "expected `+ 2` -> `+ 1` repair, got: {}",
        rep.patches[0].unified_diff
    );

    // 2. Inverted active-low reset polarity (`if i_rst_n = '1'` -> `if i_rst_n = '0'`)
    let src_rst = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity dut_rst_bug is
  port (
    i_clk   : in  std_logic;
    i_rst_n : in  std_logic;
    o_cnt   : out unsigned(3 downto 0)
  );
end entity dut_rst_bug;

architecture rtl of dut_rst_bug is
  signal r_c : unsigned(3 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst_n = '1' then
        r_c <= (others => '0');
      else
        r_c <= r_c + 1;
      end if;
    end if;
  end process;
  o_cnt <= r_c;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_rst_bug is
end entity tb_rst_bug;

architecture sim of tb_rst_bug is
  signal s_clk   : std_logic := '0';
  signal s_rst_n : std_logic := '0';
  signal s_cnt   : unsigned(3 downto 0);
begin
  u_dut : entity work.dut_rst_bug
    port map (i_clk => s_clk, i_rst_n => s_rst_n, o_cnt => s_cnt);

  p_tb : process
  begin
    s_rst_n <= '0';
    s_clk <= '0'; wait for 5 ns; s_clk <= '1'; wait for 5 ns;
    s_rst_n <= '1';
    for k in 1 to 3 loop
      s_clk <= '0'; wait for 5 ns; s_clk <= '1'; wait for 5 ns;
    end loop;
    assert s_cnt = to_unsigned(3, 4) report "RST_POLARITY_FAIL" severity error;
    wait;
  end process;
end architecture sim;
"#;
    let sources_rst = vec![(PathBuf::from("rst_bug.vhd"), "work".to_owned(), src_rst.to_owned())];
    let cfg_rst = FixConfig {
        top: "tb_rst_bug".to_owned(),
        scope: Some(".tb_rst_bug.u_dut".to_owned()),
        stop_fs: 100_000_000,
        ..FixConfig::default()
    };
    let rep_rst =
        run_cegar_fix::<fn(&ElaboratedDesign) -> FormalPatchVerdict>(&sources_rst, &cfg_rst, None)
            .expect("fix rst_bug");
    assert!(
        !rep_rst.patches.is_empty(),
        "expected verified patch for inverted reset polarity"
    );
    assert!(
        rep_rst.patches[0].patched_line.contains("i_rst_n = '0'"),
        "expected polarity flip to `'0'`, got:\n{}",
        rep_rst.patches[0].unified_diff
    );

    // 3. Accidental pipeline glitch overwrite (`r_s1 <= x"00";` -> `null;`)
    let src_pipe = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity dut_pipe_bug is
  port (
    i_clk    : in  std_logic;
    i_glitch : in  std_logic;
    i_d      : in  unsigned(7 downto 0);
    o_q      : out unsigned(7 downto 0)
  );
end entity dut_pipe_bug;

architecture rtl of dut_pipe_bug is
  signal r_s1 : unsigned(7 downto 0) := (others => '0');
  signal r_s2 : unsigned(7 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_glitch = '1' then
        r_s1 <= x"00";
      else
        r_s1 <= i_d;
      end if;
      r_s2 <= r_s1;
    end if;
  end process;
  o_q <= r_s2;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_pipe_fix is
end entity tb_pipe_fix;

architecture sim of tb_pipe_fix is
  signal s_clk    : std_logic := '0';
  signal s_glitch : std_logic := '0';
  signal s_d      : unsigned(7 downto 0) := x"5A";
  signal s_q      : unsigned(7 downto 0);
begin
  u_dut : entity work.dut_pipe_bug
    port map (i_clk => s_clk, i_glitch => s_glitch, i_d => s_d, o_q => s_q);

  p_tb : process
  begin
    for k in 1 to 4 loop
      if k = 3 then s_glitch <= '1'; else s_glitch <= '0'; end if;
      s_clk <= '0'; wait for 5 ns; s_clk <= '1'; wait for 5 ns;
      if k = 4 then
        assert s_q = x"5A" report "PIPE_GLITCH_FAIL" severity error;
      end if;
    end loop;
    wait;
  end process;
end architecture sim;
"#;
    let sources_pipe = vec![(PathBuf::from("pipe_bug.vhd"), "work".to_owned(), src_pipe.to_owned())];
    let cfg_pipe = FixConfig {
        top: "tb_pipe_fix".to_owned(),
        scope: Some(".tb_pipe_fix.u_dut".to_owned()),
        stop_fs: 100_000_000,
        ..FixConfig::default()
    };
    let rep_pipe = run_cegar_fix::<fn(&ElaboratedDesign) -> FormalPatchVerdict>(
        &sources_pipe,
        &cfg_pipe,
        None,
    )
    .expect("fix pipe_bug");
    assert!(
        !rep_pipe.patches.is_empty(),
        "expected verified patch for accidental pipeline overwrite"
    );
}
