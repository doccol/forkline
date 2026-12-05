//! Wave 5: wait-driven processes that call suspending procedures stay compiled
//! (`InterpCallWait`); output must match eval-only.
use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, eval_only: bool) -> (usize, Vec<String>, String) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_waitcall.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, "tb_w5_wc", &ElabOptions::new())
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
package w5_wc_pkg is
  procedure tick (signal clk : in std_logic; n : natural);
  procedure grab (signal clk : in std_logic; signal d : in integer; v : out integer);
end package w5_wc_pkg;
package body w5_wc_pkg is
  procedure tick (signal clk : in std_logic; n : natural) is
  begin
    for i in 1 to n loop
      wait until rising_edge(clk);
    end loop;
  end procedure;
  procedure grab (signal clk : in std_logic; signal d : in integer; v : out integer) is
  begin
    wait until rising_edge(clk);
    v := d;
    wait for 1 ns;
  end procedure;
end package body w5_wc_pkg;
library ieee;
use ieee.std_logic_1164.all;
use work.w5_wc_pkg.all;
entity tb_w5_wc is
end entity tb_w5_wc;
architecture sim of tb_w5_wc is
  signal clk : std_logic := '0';
  signal cnt : integer := 0;
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done;
  p_cnt : process (clk)
  begin
    if rising_edge(clk) then
      cnt <= cnt + 1;
    end if;
  end process;
  p_main : process
    variable acc, v : integer := 0;
  begin
    for k in 1 to 20 loop
      tick(clk, k mod 3 + 1);
      grab(clk, cnt, v);
      acc := acc + v * k;
    end loop;
    report "acc=" & integer'image(acc) & " t=" & time'image(now);
    done <= true;
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn waiting_procedure_calls_match_eval() {
    let (e_vm, l_vm, st) = run(SRC, false);
    let (e_ev, l_ev, _) = run(SRC, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("acc=")), "{l_vm:?}");
    eprintln!("stats {st}");
}
