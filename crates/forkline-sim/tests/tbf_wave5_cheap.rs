//! Wave 5: cheap fallbacks: slice targets on process vector locals and `to_x01`
//! in compiled package functions; output must match eval-only.
use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, eval_only: bool) -> (usize, Vec<String>, String) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_cheap.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, "tb_w5_ch", &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = if eval_only {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
    sim.set_quiet(true);
    sim.run_until(10_000_000_000);
    let st = sim.plan.vm_stats();
    let stats = format!("vm={} fallback={} {:?}", st.compiled_vm, st.fallback_eval, st.fallback_reasons);
    (sim.state.errors, sim.state.output_lines.clone(), stats)
}

const SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package w5_ch_pkg is
  function to_01_bit (s : std_logic) return std_logic;
end package;
package body w5_ch_pkg is
  function to_01_bit (s : std_logic) return std_logic is
    variable x : std_logic;
  begin
    x := to_x01(s);
    if x = '0' then
      return '0';
    else
      return '1';
    end if;
  end function;
end package body;
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.w5_ch_pkg.all;
entity tb_w5_ch is
end entity;
architecture sim of tb_w5_ch is
  type t_lv is array (0 to 8) of std_logic;
  constant c_lv : t_lv := ('U', 'X', '0', '1', 'Z', 'W', 'L', 'H', '-');
  signal clk : std_logic := '0';
  signal din : std_logic := 'U';
  signal div : unsigned(15 downto 0) := to_unsigned(4, 16);
  signal sync, rd_bit : std_logic := '0';
  signal rd : std_logic_vector(31 downto 0) := (others => '0');
  signal n : integer := 0;
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done;
  p_reg : process (clk)
    variable v_Rd : std_logic_vector(31 downto 0);
  begin
    if rising_edge(clk) then
      sync <= to_01_bit(din);
      v_Rd := (others => '0');
      if n mod 2 = 0 then
        v_Rd(15 downto 0) := std_logic_vector(div);
      else
        v_Rd(31 downto 16) := std_logic_vector(div + 3);
      end if;
      v_Rd(0) := to_01_bit(din);
      rd <= v_Rd;
      rd_bit <= v_Rd(16);
      n <= n + 1;
    end if;
  end process;
  p_stim : process
  begin
    for i in 0 to 26 loop
      din <= c_lv(i mod 9);
      div <= div + 7;
      wait until rising_edge(clk);
      wait for 1 ns;
      report "i=" & integer'image(i) & " din=" & std_logic'image(din) & " sync=" & std_logic'image(sync)
        & " rd=" & to_hstring(rd) & " b=" & std_logic'image(rd_bit);
    end loop;
    done <= true;
    wait;
  end process;
end architecture;
"#;

#[test]
fn slice_target_and_to_x01_stay_compiled_and_match_eval() {
    let (ev, eo, _) = run(SRC, true);
    let (vv, vo, stats) = run(SRC, false);
    assert_eq!(ev, vv);
    assert_eq!(eo, vo, "VM vs eval-only output differs");
    assert!(eo.len() >= 27, "{eo:?}");
    eprintln!("stats: {stats}");
    // p_reg and the clock compile; only the reporting stimulus process may fall back.
    let fb: usize = stats.split("fallback=").nth(1).unwrap().split(' ').next().unwrap().parse().unwrap();
    assert!(fb <= 1, "{stats}");
}

const SRC_ARM: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
entity tb_w5_ch is
  generic (g_ARM : boolean := true);
end entity;
architecture sim of tb_w5_ch is
  function arm_bit return std_logic is
  begin
    if g_ARM then
      return '1';
    else
      return '0';
    end if;
  end function arm_bit;
  signal clk : std_logic := '0';
  signal r_arm : std_logic := 'U';
  signal n : integer := 0;
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done;
  p_bus : process (clk)
  begin
    if rising_edge(clk) then
      if n mod 3 = 0 then
        r_arm <= arm_bit;
      else
        r_arm <= not arm_bit;
      end if;
      n <= n + 1;
    end if;
  end process;
  p_end : process
  begin
    for i in 1 to 9 loop
      wait for 10 ns;
      report "i=" & integer'image(i) & " arm=" & std_logic'image(r_arm);
    end loop;
    done <= true;
    wait;
  end process;
end architecture;
"#;

#[test]
fn parameterless_arch_function_name_stays_compiled() {
    let (ev, eo, _) = run(SRC_ARM, true);
    let (vv, vo, stats) = run(SRC_ARM, false);
    assert_eq!(ev, vv);
    assert_eq!(eo, vo, "VM vs eval-only output differs");
    assert!(eo.iter().any(|l| l.contains("arm='1'")), "{eo:?}");
    let fb: usize = stats.split("fallback=").nth(1).unwrap().split(' ').next().unwrap().parse().unwrap();
    assert!(fb <= 1, "{stats}");
}
