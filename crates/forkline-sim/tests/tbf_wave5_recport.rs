//! Wave 5 step 4 (b1): native integer arrays in compiled subprograms (in formals,
//! dynamic-bound locals, 'range loops, positional aggregate and process-local actuals).

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, eval_only: bool) -> (usize, Vec<String>, usize) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_recp.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, "tb_w5_recp", &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = if eval_only {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
    sim.set_quiet(true);
    sim.run_until(1_000_000_000);
    (
        sim.state.errors,
        sim.state.output_lines.clone(),
        sim.plan.vm_stats().fallback_eval,
    )
}

const SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package w5_rp_pkg is
  type t_m2s is record
    cyc  : std_logic;
    we   : boolean;
    addr : std_logic_vector(15 downto 0);
    n    : integer;
  end record;
end package w5_rp_pkg;
library ieee;
use ieee.std_logic_1164.all;
entity w5_rp_dut is
  port (i_cyc : in std_logic; i_we : in boolean; i_addr : in std_logic_vector(7 downto 0);
        i_n : in integer; o_sum : out integer);
end entity;
architecture rtl of w5_rp_dut is
begin
  process (i_cyc, i_we, i_addr, i_n)
    variable s : integer;
  begin
    s := i_n;
    if i_cyc = '1' then s := s + 1000; end if;
    if i_we then s := s + 100000; end if;
    if i_addr(0) = '1' then s := s + 7; end if;
    if i_addr(7) = 'Z' then s := s - 3; end if;
    o_sum <= s;
  end process;
end architecture;
library ieee;
use ieee.std_logic_1164.all;
use work.w5_rp_pkg.all;
entity tb_w5_recp is
end entity;
architecture sim of tb_w5_recp is
  signal m : t_m2s := (cyc => '0', we => false, addr => (others => '0'), n => 0);
  signal sum : integer;
begin
  u : entity work.w5_rp_dut port map (
    i_cyc => m.cyc, i_we => m.we, i_addr => m.addr(7 downto 0), i_n => m.n, o_sum => sum);
  p : process
  begin
    for i in 0 to 9 loop
      m.cyc <= '1' when i mod 2 = 0 else '0';
      m.we <= i mod 3 = 0;
      m.n <= i * 11;
      m.addr <= (others => '0');
      m.addr(0) <= '1' when i mod 4 = 1 else '0';
      m.addr(7) <= 'Z' when i = 5 else '0';
      wait for 10 ns;
      report "sum=" & integer'image(sum);
    end loop;
    wait;
  end process;
end architecture;
"#;

#[test]
fn record_field_port_actuals_match_eval() {
    let (e_vm, l_vm, fb) = run(SRC, false);
    let (e_ev, l_ev, _) = run(SRC, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert_eq!(l_vm.len(), 10, "{l_vm:?}");
    eprintln!("fallback={fb}");
}
