//! Wave 5 step 4 (b1): native integer arrays in compiled subprograms (in formals,
//! dynamic-bound locals, 'range loops, positional aggregate and process-local actuals).

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, eval_only: bool) -> (usize, Vec<String>, usize) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_arrp.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, "tb_w5_real", &ElabOptions::new())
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
        sim.state.vm_bridge_calls as usize,
    )
}

const SRC: &str = r#"
library ieee;
use ieee.math_real.all;
package w5_real_pkg is
  type t_r is protected
    impure function next31 return natural;
    impure function normal (mean, sigma : real) return real;
    impure function exponential (mean : real) return real;
    impure function pick (lo, hi : integer) return integer;
  end protected t_r;
  function scale (x : real; k : integer) return real;
  function rnd_int (x : real) return integer;
end package w5_real_pkg;
package body w5_real_pkg is
  type t_r is protected body
    variable s1 : integer := 12345;
    variable s2 : integer := 67890;
    impure function next31 return natural is
      variable k, z : integer;
    begin
      k := s1 / 53668;
      s1 := 40014 * (s1 - k * 53668) - k * 12211;
      if s1 < 0 then s1 := s1 + 2147483563; end if;
      k := s2 / 52774;
      s2 := 40692 * (s2 - k * 52774) - k * 3791;
      if s2 < 0 then s2 := s2 + 2147483399; end if;
      z := s1 - s2;
      if z < 1 then z := z + 2147483562; end if;
      return z - 1;
    end function next31;
    impure function normal (mean, sigma : real) return real is
      variable u1, u2 : real;
    begin
      u1 := (real(next31) + 1.0) / 2147483563.0;
      u2 := real(next31) / 2147483562.0;
      return mean + sigma * sqrt(-2.0 * log(u1)) * cos(2.0 * math_pi * u2);
    end function normal;
    impure function exponential (mean : real) return real is
    begin
      return -mean * log((real(next31) + 1.0) / 2147483563.0);
    end function exponential;
    impure function pick (lo, hi : integer) return integer is
    begin
      return lo + next31 mod (hi - lo + 1);
    end function pick;
  end protected body t_r;
  function scale (x : real; k : integer) return real is
    variable acc : real;
  begin
    acc := abs(x) * real(k);
    if acc > 100.0 then
      acc := acc / 2.0;
    end if;
    return acc;
  end function scale;
  function rnd_int (x : real) return integer is
  begin
    return integer(x * 10.0);
  end function rnd_int;
end package body w5_real_pkg;
library ieee;
use ieee.math_real.all;
use work.w5_real_pkg.all;
entity tb_w5_real is
end entity tb_w5_real;
architecture sim of tb_w5_real is
  shared variable r : t_r;
begin
  p_main : process
    variable sum, e : real := 0.0;
    variable n : integer := 0;
  begin
    for i in 1 to 2000 loop
      sum := sum + r.normal(10.0, 2.0);
      e := e + r.exponential(4.0);
      n := n + r.pick(1, 6);
    end loop;
    report "sum=" & real'image(sum);
    report "e=" & real'image(e);
    report "n=" & integer'image(n);
    report "scale=" & real'image(scale(-30.5, 7));
    report "rnd=" & integer'image(rnd_int(-1.26));
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn real_methods_and_functions_match_eval() {
    let (e_vm, l_vm, nb) = run(SRC, false);
    let (e_ev, l_ev, _) = run(SRC, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("rnd=-13")), "{l_vm:?}");
    // normal + exponential go through the interpreter-to-VM method bridge (2000 each);
    // `r.pick` is called directly from the compiled process (shared-variable target).
    assert!(nb >= 4000, "bridge calls {nb}");
}

const SRC_FC: &str = r#"
package w5_fc_pkg is
  type t_c is protected
    procedure bump (d : integer);
    impure function get return integer;
    procedure note (tag : string);
  end protected t_c;
end package w5_fc_pkg;
package body w5_fc_pkg is
  type t_c is protected body
    variable cnt : integer := 0;
    variable tags : natural := 0;
    procedure bump (d : integer) is
    begin
      cnt := cnt + d;
    end procedure bump;
    impure function get return integer is
    begin
      return cnt;
    end function get;
    procedure note (tag : string) is
    begin
      tags := tags + tag'length;
      cnt := cnt * 2;
      report tag & " cnt=" & integer'image(cnt) & " tags=" & integer'image(tags);
    end procedure note;
  end protected body t_c;
end package body w5_fc_pkg;
use work.w5_fc_pkg.all;
entity tb_w5_real is
end entity tb_w5_real;
architecture sim of tb_w5_real is
  shared variable c : t_c;
begin
  p_main : process
    variable s : integer := 0;
  begin
    for i in 1 to 50 loop
      c.bump(i);
      if i mod 7 = 0 then
        c.note("x" & integer'image(i));
      end if;
      s := s + c.get;
    end loop;
    report "s=" & integer'image(s) & " get=" & integer'image(c.get);
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn protected_field_cache_interleaves_with_interpreter() {
    let (e_vm, l_vm, _) = run(SRC_FC, false);
    let (e_ev, l_ev, _) = run(SRC_FC, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("s=")), "{l_vm:?}");
}
