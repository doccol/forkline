//! Wave 5 step 4 (b1): native integer arrays in compiled subprograms (in formals,
//! dynamic-bound locals, 'range loops, positional aggregate and process-local actuals).

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, eval_only: bool) -> (usize, Vec<String>, usize) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_chk.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, "tb_w5_chk", &ElabOptions::new())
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
package w5_ctrl_pkg is
  type t_ctrl is protected
    procedure add_check;
    procedure add_fail (what : string; expv : string; got : string; t : time);
    impure function checks return natural;
    impure function fails return natural;
  end protected t_ctrl;
  shared variable ctrl : t_ctrl;
  procedure after_fail;
  procedure check_in_range (actual : integer; lo : integer; hi : integer; what : string := "");
  procedure check_true (c : boolean; what : string := "");
end package w5_ctrl_pkg;
package body w5_ctrl_pkg is
  type t_ctrl is protected body
    variable n_chk : natural := 0;
    variable n_fail : natural := 0;
    procedure add_check is
    begin
      n_chk := n_chk + 1;
    end procedure;
    procedure add_fail (what : string; expv : string; got : string; t : time) is
    begin
      n_fail := n_fail + 1;
      report "FAIL " & what & " exp " & expv & " got " & got & " @" & time'image(t);
    end procedure;
    impure function checks return natural is
    begin
      return n_chk;
    end function;
    impure function fails return natural is
    begin
      return n_fail;
    end function;
  end protected body t_ctrl;
  procedure after_fail is
  begin
    report "after_fail";
  end procedure;
  procedure check_in_range (actual : integer; lo : integer; hi : integer; what : string := "") is
  begin
    ctrl.add_check;
    if actual < lo or actual > hi then
      ctrl.add_fail(what, integer'image(lo) & " .. " & integer'image(hi), integer'image(actual), now);
      after_fail;
    end if;
  end procedure;
  procedure check_true (c : boolean; what : string := "") is
  begin
    ctrl.add_check;
    if not c then
      ctrl.add_fail(what, "true", "false", now);
    end if;
  end procedure;
end package body w5_ctrl_pkg;
use work.w5_ctrl_pkg.all;
entity tb_w5_chk is
end entity tb_w5_chk;
architecture sim of tb_w5_chk is
begin
  p_main : process
    variable s : string(1 to 3) := "abc";
  begin
    for i in 1 to 500 loop
      check_in_range(i mod 17, 0, 15, "rng" & integer'image(i));
      check_true(i mod 100 /= 0, s);
    end loop;
    check_in_range(3, 0, 9);
    wait for 5 ns;
    check_in_range(30, 0, 9);
    report "checks=" & integer'image(ctrl.checks) & " fails=" & integer'image(ctrl.fails);
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn check_procedures_with_cold_failure_path_match_eval() {
    let (e_vm, l_vm, nb) = run(SRC, false);
    let (e_ev, l_ev, _) = run(SRC, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("checks=1002 fails=35")), "{l_vm:?}");
    assert!(nb >= 1000, "bridge calls {nb}");
}

const SRC_COLD_REAL: &str = r#"
package w5_cr_pkg is
  type t_pow is array (0 to 3) of real;
  function f_init return t_pow;
  constant c_p : t_pow := f_init;
  function scale (x : real; e : integer) return real;
end package w5_cr_pkg;
package body w5_cr_pkg is
  function f_init return t_pow is
    variable r : t_pow;
  begin
    r(0) := 2.0; r(1) := 4.0; r(2) := 16.0; r(3) := 256.0;
    return r;
  end function;
  procedure p_scale (r : inout real; e : inout integer) is
  begin
    if e >= 8 then
      r := r * c_p(3); e := e - 8;
    end if;
    if e >= 4 then
      r := r * c_p(2); e := e - 4;
    end if;
    if e >= 2 then
      r := r * c_p(1); e := e - 2;
    end if;
    if e >= 1 then
      r := r * c_p(0); e := e - 1;
    end if;
  end procedure;
  function scale (x : real; e : integer) return real is
    variable r : real := x;
    variable k : integer := e;
  begin
    p_scale(r, k);
    return r;
  end function;
end package body w5_cr_pkg;
use work.w5_cr_pkg.all;
entity tb_w5_chk is
end entity tb_w5_chk;
architecture sim of tb_w5_chk is
begin
  p : process
    variable acc : real := 0.0;
  begin
    for i in 0 to 15 loop
      acc := acc + scale(1.5, i);
    end loop;
    report "acc=" & real'image(acc);
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn cold_statement_writes_back_real_locals() {
    let (e_vm, l_vm, _) = run(SRC_COLD_REAL, false);
    let (e_ev, l_ev, _) = run(SRC_COLD_REAL, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
}
