//! Wave 5: wait-driven `time` locals held natively (`WaitForDyn`); output must
//! match eval-only.
use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, eval_only: bool) -> (usize, Vec<String>, String) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_time.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, "tb_w5_tm", &ElabOptions::new())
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
entity tb_w5_tm is
end entity tb_w5_tm;
architecture sim of tb_w5_tm is
  signal pw, tick : std_logic := '0';
  signal n_pw : integer := 0;
  signal done : boolean := false;
begin
  p_pw : process
    variable w, w2 : time;
  begin
    for i in 1 to 40 loop
      wait for 90 ns;
      pw <= '1';
      w := 20 ns;
      if i mod 7 = 3 then
        w := 5 ns;
      elsif i mod 5 = 1 then
        w := 0 ns;
      end if;
      w2 := w;
      wait for w2;
      pw <= '0';
    end loop;
    done <= true;
    wait;
  end process;
  p_tick : process
    variable p : time;
  begin
    for i in 1 to 30 loop
      p := 80 ns;
      wait for p;
      tick <= '1';
      report "tick " & integer'image(i) & " " & time'image(p);
      wait for 20 ns;
      tick <= '0';
    end loop;
    wait;
  end process;
  p_mon : process (pw)
  begin
    if pw'event then
      n_pw <= n_pw + 1;
      report "pw=" & std_logic'image(pw) & " at " & time'image(now);
    end if;
  end process;
  p_end : process
  begin
    wait until done;
    report "n_pw=" & integer'image(n_pw) & " end=" & time'image(now);
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn time_locals_wait_stay_compiled_and_match_eval() {
    let (ev, eo, _) = run(SRC, true);
    let (vv, vo, stats) = run(SRC, false);
    assert_eq!(ev, vv);
    assert_eq!(eo, vo, "VM vs eval-only output differs");
    assert!(eo.iter().any(|l| l.contains("n_pw=")), "{eo:?}");
    // p_pw compiles (time locals, no report); p_tick reports, so its time local
    // must keep the interpreter path.
    assert!(stats.contains("fallback=") , "{stats}");
    let fb: usize = stats.split("fallback=").nth(1).unwrap().split(' ').next().unwrap().parse().unwrap();
    eprintln!("stats: {stats}");
    assert!(fb == 2 && stats.starts_with("vm=2 "), "{stats}");
}
