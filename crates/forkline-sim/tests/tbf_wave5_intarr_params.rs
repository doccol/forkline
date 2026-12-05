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
    let design = elaborate(&mut ws, &db, "tb_w5_arrp", &ElabOptions::new())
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
        sim.plan.bytecode.compiled_subprograms,
    )
}

const PKG: &str = r#"
package w5_arrp_pkg is
  type t_vec is array (natural range <>) of integer;
  type t_r is protected
    impure function next31 return natural;
    impure function uniform (lo, hi : integer) return integer;
    impure function weighted (w : t_vec) return natural;
    impure function uniform_excl (lo, hi : integer; excl : t_vec) return integer;
  end protected t_r;
  function sum_all (v : t_vec) return integer;
  function uninit_first (n : natural) return integer;
end package w5_arrp_pkg;

package body w5_arrp_pkg is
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
    impure function uniform (lo, hi : integer) return integer is
      variable span, limit, r : natural;
    begin
      if hi = lo then return lo; end if;
      span := hi - lo + 1;
      limit := (2147483562 / span) * span;
      loop
        r := next31;
        exit when r < limit;
      end loop;
      return lo + (r mod span);
    end function uniform;
    impure function weighted (w : t_vec) return natural is
      variable total, pick, acc : integer := 0;
    begin
      for i in w'range loop total := total + w(i); end loop;
      assert total > 0 report "weights sum to zero" severity failure;
      pick := uniform(0, total - 1);
      for i in w'range loop
        acc := acc + w(i);
        if pick < acc then return i - w'left; end if;
      end loop;
      return w'length - 1;
    end function weighted;
    impure function uniform_excl (lo, hi : integer; excl : t_vec) return integer is
      variable e : t_vec(0 to excl'length - 1);
      variable cnt : natural := 0;
      variable t, val : integer;
      variable k : integer;
    begin
      for i in excl'range loop
        if excl(i) >= lo and excl(i) <= hi then
          t := 0;
          for j in 0 to cnt - 1 loop if e(j) = excl(i) then t := 1; end if; end loop;
          if t = 0 then e(cnt) := excl(i); cnt := cnt + 1; end if;
        end if;
      end loop;
      for i in 1 to cnt - 1 loop
        t := e(i); k := i - 1;
        while k >= 0 and e(k) > t loop e(k + 1) := e(k); k := k - 1; end loop;
        e(k + 1) := t;
      end loop;
      assert hi - lo + 1 > cnt report "nothing left" severity failure;
      val := uniform(lo, hi - cnt);
      for i in 0 to cnt - 1 loop
        if e(i) <= val then val := val + 1; end if;
      end loop;
      return val;
    end function uniform_excl;
  end protected body t_r;

  function sum_all (v : t_vec) return integer is
    variable acc : integer := 0;
  begin
    for i in v'reverse_range loop acc := acc * 3 + v(i); end loop;
    return acc + v'low * 1000 + v'high * 100 + v'right;
  end function;

  function uninit_first (n : natural) return integer is
    variable e : t_vec(1 to n);
    variable f : t_vec(0 to n) := (others => 7);
  begin
    return e(1) / 2 + f(n);
  end function;
end package body w5_arrp_pkg;

use work.w5_arrp_pkg.all;
entity tb_w5_arrp is
end entity tb_w5_arrp;

architecture sim of tb_w5_arrp is
begin
  p_main : process
    variable r : t_r;
    variable ex : t_vec(0 to 3) := (3, 5, 7, 20);
    variable ex2 : t_vec(2 to 6) := (9, 1, 4, 1, 15);
    variable wc : t_vec(0 to 2) := (others => 0);
    variable seen : t_vec(0 to 15) := (others => 0);
    variable k, v, acc : integer := 0;
  begin
    for i in 1 to 3000 loop
      k := r.weighted((70, 20, 10));
      wc(k) := wc(k) + 1;
    end loop;
    report "wc=" & integer'image(wc(0)) & "," & integer'image(wc(1)) & "," & integer'image(wc(2));
    for i in 1 to 3000 loop
      v := r.uniform_excl(0, 15, ex);
      seen(v) := seen(v) + 1;
      acc := (acc * 7 + v) mod 1000003;
    end loop;
    report "acc=" & integer'image(acc) & " s3=" & integer'image(seen(3)) & " s4=" & integer'image(seen(4));
    for i in 1 to 500 loop
      acc := (acc + r.uniform_excl(0, 15, ex2)) mod 1000003;
    end loop;
    report "acc2=" & integer'image(acc);
    report "sum=" & integer'image(sum_all(ex2)) & " agg=" & integer'image(sum_all((4, 5, 6)));
    report "uninit=" & integer'image(uninit_first(3));
    report "w=" & integer'image(r.weighted((0, 0, 5)));
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn int_array_formals_and_locals_match_eval() {
    let (e_vm, l_vm, nsub) = run(PKG, false);
    let (e_ev, l_ev, _) = run(PKG, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("wc=")), "{l_vm:?}");
    assert!(l_vm.iter().any(|l| l.contains("s3=0")), "{l_vm:?}");
    // next31, uniform, weighted, uniform_excl, sum_all, uninit_first
    assert!(nsub >= 6, "compiled subprograms {nsub}");
}

#[test]
fn int_array_index_error_matches_eval() {
    let src = PKG.replace(
        "    report \"w=\" & integer'image(r.weighted((0, 0, 5)));",
        "    report \"bad=\" & integer'image(sum_all((1 => 4)));\n    report \"w=\" & integer'image(r.weighted((0, 0, 5)));",
    );
    let src = src.replace(
        "    return acc + v'low * 1000 + v'high * 100 + v'right;",
        "    return acc + v(v'high + 1);",
    );
    let (e_vm, l_vm, _) = run(&src, false);
    let (e_ev, l_ev, _) = run(&src, true);
    assert_eq!(e_vm > 0, e_ev > 0, "error presence differs: vm {l_vm:?} eval {l_ev:?}");
}

#[test]
fn report_of_subprogram_local_matches_eval() {
    let src = r#"
package w5_rep_pkg is
  procedure show (x : integer);
end package w5_rep_pkg;
package body w5_rep_pkg is
  procedure show (x : integer) is
    variable y : integer;
  begin
    y := x * 2;
    report "fixed";
    report "y=" & integer'image(y);
  end procedure;
end package body w5_rep_pkg;
use work.w5_rep_pkg.all;
entity tb_w5_arrp is
end entity tb_w5_arrp;
architecture sim of tb_w5_arrp is
begin
  p_main : process
  begin
    show(21);
    wait;
  end process;
end architecture sim;
"#;
    let (e_vm, l_vm, _) = run(src, false);
    let (e_ev, l_ev, _) = run(src, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("y=42")), "{l_vm:?}");
}
