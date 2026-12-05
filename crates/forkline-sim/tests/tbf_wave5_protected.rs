//! Wave 5: protected-type methods run on the bytecode VM.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::{ProcCompileOutcome, Simulator};

fn run_vhdl(
    src: &str,
    top: &str,
    max_time_fs: u64,
) -> (usize, Vec<String>, Vec<(String, ProcCompileOutcome)>, usize) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_prot.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = Simulator::new(&design);
    sim.set_quiet(true);
    let methods = sim.plan.bytecode.method_calls.len();
    let rows: Vec<(String, ProcCompileOutcome)> = design
        .processes
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.clone(), sim.plan.bytecode.outcomes[i]))
        .collect();
    sim.run_until(max_time_fs);
    (sim.state.errors, sim.state.output_lines.clone(), rows, methods)
}

fn run_vhdl_eval_only(src: &str, top: &str, max_time_fs: u64) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_prot.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = Simulator::new_eval_only(&design);
    sim.set_quiet(true);
    sim.run_until(max_time_fs);
    (sim.state.errors, sim.state.output_lines.clone())
}

#[allow(dead_code)]
fn outcome_named(rows: &[(String, ProcCompileOutcome)], needle: &str) -> ProcCompileOutcome {
    rows.iter()
        .find(|(n, _)| n.contains(needle))
        .map(|(_, o)| *o)
        .unwrap_or_else(|| panic!("no process matching {needle} in {rows:?}"))
}

fn assert_vm_matches_eval(src: &str, top: &str) -> (usize, Vec<String>, usize) {
    let (errors, outputs, _rows, methods) = run_vhdl(src, top, 1_000_000_000);
    let (e_err, e_out) = run_vhdl_eval_only(src, top, 1_000_000_000);
    assert_eq!(
        (errors, &outputs),
        (e_err, &e_out),
        "VM vs eval-only mismatch"
    );
    (errors, outputs, methods)
}

fn rng_pkg() -> &'static str {
    r#"
package rng_pkg is
  type t_rng is protected
    procedure seed(s : integer);
    impure function next31 return natural;
    impure function uniform(lo, hi : integer) return integer;
  end protected;
end package rng_pkg;

package body rng_pkg is
  type t_rng is protected body
    variable s1 : integer := 12345;
    variable s2 : integer := 67890;
    variable v_n : natural := 0;

    impure function next31 return natural is
      variable k, z : integer;
    begin
      k := s1 / 53668;
      s1 := 40014 * (s1 - k * 53668) - k * 12211;
      if s1 < 0 then
        s1 := s1 + 2147483563;
      end if;
      k := s2 / 52774;
      s2 := 40692 * (s2 - k * 52774) - k * 3791;
      if s2 < 0 then
        s2 := s2 + 2147483399;
      end if;
      z := s1 - s2;
      if z < 1 then
        z := z + 2147483562;
      end if;
      v_n := v_n + 1;
      return z - 1;
    end function next31;

    procedure seed(s : integer) is
      variable k : integer;
    begin
      s1 := (abs(s mod 2147483562)) + 1;
      s2 := (abs((s mod 1000003) * 7919 + 13) mod 2147483398) + 1;
      for i in 1 to 8 loop
        k := next31;
      end loop;
      v_n := 0;
    end procedure seed;

    impure function uniform(lo, hi : integer) return integer is
      variable span, limit, r : natural;
    begin
      assert hi >= lo report "hi<lo" severity failure;
      if hi = lo then
        return lo;
      end if;
      span := hi - lo + 1;
      limit := (2147483562 / span) * span;
      loop
        r := next31;
        exit when r < limit;
      end loop;
      return lo + (r mod span);
    end function uniform;
  end protected body;
end package body rng_pkg;
"#
}

#[test]
fn protected_lehmer_matches_eval() {
    let src = format!(
        r#"
{}
use work.rng_pkg.all;

entity tb_tbf_rand is
end entity tb_tbf_rand;

architecture sim of tb_tbf_rand is
begin
  p_rng : process
    variable r : t_rng;
    variable cnt : integer_vector(0 to 9) := (others => 0);
    variable v, acc : integer := 0;
  begin
    r.seed(1);
    report "a=" & integer'image(r.next31);
    for i in 1 to 2000 loop
      v := r.uniform(0, 9);
      cnt(v) := cnt(v) + 1;
      acc := acc + v;
    end loop;
    report "acc=" & integer'image(acc) & " c3=" & integer'image(cnt(3));
    wait;
  end process;
end architecture sim;
"#,
        rng_pkg()
    );
    let (errors, outputs, methods) = assert_vm_matches_eval(&src, "tb_tbf_rand");
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("a=1024317005")),
        "outputs={outputs:?}"
    );
    assert!(methods >= 1, "method_calls={methods}");
}

#[test]
fn protected_method_count_is_compiled() {
    let src = format!(
        r#"
{}
use work.rng_pkg.all;

entity tb_tbf_rand is
end entity tb_tbf_rand;

architecture sim of tb_tbf_rand is
begin
  p_rng : process
    variable r : t_rng;
    variable v : integer := 0;
  begin
    r.seed(1);
    v := r.next31;
    report "a=" & integer'image(v);
    wait;
  end process;
end architecture sim;
"#,
        rng_pkg()
    );
    let (errors, outputs, _rows, methods) = run_vhdl(&src, "tb_tbf_rand", 1_000_000_000);
    assert!(methods >= 1, "method_calls={methods} outputs={outputs:?}");
    assert_eq!(errors, 0, "outputs={outputs:?}");
}

#[test]
fn protected_opaque_field_method_falls_back_correctly() {
    let src = r#"
package op_pkg is
  type t_op is protected
    impure function first return integer;
  end protected;
end package op_pkg;

package body op_pkg is
  type t_op is protected body
    variable a : integer_vector(0 to 1) := (others => 7);
    impure function first return integer is
    begin
      return a(0);
    end function first;
  end protected body;
end package body op_pkg;

use work.op_pkg.all;

entity tb_op is
end entity tb_op;

architecture sim of tb_op is
begin
  p_op : process
    variable o : t_op;
    variable n : integer := 0;
  begin
    n := o.first;
    report "n=" & integer'image(n);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, _) = assert_vm_matches_eval(src, "tb_op");
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("n=7")),
        "outputs={outputs:?}"
    );
}

#[test]
fn two_objects_independent_state() {
    let src = format!(
        r#"
{}
use work.rng_pkg.all;

entity tb_two is
end entity tb_two;

architecture sim of tb_two is
begin
  p_two : process
    variable r1, r2 : t_rng;
    variable a, b, c : integer := 0;
  begin
    r1.seed(1);
    r2.seed(2);
    a := r1.next31;
    b := r2.next31;
    c := r1.next31;
    report "a=" & integer'image(a) & " b=" & integer'image(b) & " c=" & integer'image(c);
    wait;
  end process;
end architecture sim;
"#,
        rng_pkg()
    );
    let (errors, outputs, _) = assert_vm_matches_eval(&src, "tb_two");
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("a=") && l.contains("b=")),
        "outputs={outputs:?}"
    );
}
