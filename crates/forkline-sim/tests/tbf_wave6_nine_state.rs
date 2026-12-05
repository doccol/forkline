//! Wave 6 (W6-2): exact 9-state vectors in the bytecode VM.
//!
//! A sensitivity-list DUT made only of 9-state-exact instructions keeps running in the
//! VM while its inputs hold U/X/0/1/Z/W/L/H/-. Every 9x9 value pair goes through the
//! logic operators, `=`/`/=`, concatenation, variable copies (handle aliasing) and
//! signal stores, and the output must match `FORKLINE_EVAL_ONLY=1` exactly. The dual
//! execution check (`verify_vm`) also diffs every DUT activation against the interpreter.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

const SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_w6 is
end entity tb_w6;

architecture sim of tb_w6 is
  signal a, b : std_logic_vector(8 downto 0) := (others => '0');
  signal y_and, y_or, y_xor, y_nand, y_nor, y_xnor, y_not, y_cp, y_old, y_var, y_fill
    : std_logic_vector(8 downto 0);
  signal y_cat : std_logic_vector(17 downto 0);
  signal y_eq, y_ne : std_logic;

  function img(v : std_logic_vector) return string is
    variable s : string(1 to v'length);
    variable k : integer := 1;
  begin
    for i in v'range loop
      case v(i) is
        when 'U' => s(k) := 'U';
        when 'X' => s(k) := 'X';
        when '0' => s(k) := '0';
        when '1' => s(k) := '1';
        when 'Z' => s(k) := 'Z';
        when 'W' => s(k) := 'W';
        when 'L' => s(k) := 'L';
        when 'H' => s(k) := 'H';
        when others => s(k) := '-';
      end case;
      k := k + 1;
    end loop;
    return s;
  end function;
begin
  p_dut : process (a, b)
    variable v, w : std_logic_vector(8 downto 0);
  begin
    y_and  <= a and b;
    y_or   <= a or b;
    y_xor  <= a xor b;
    y_nand <= a nand b;
    y_nor  <= a nor b;
    y_xnor <= a xnor b;
    y_not  <= not b;
    y_cp   <= a;
    y_cat  <= a & b;
    if a = b then
      y_eq <= '1';
    else
      y_eq <= '0';
    end if;
    if a /= b then
      y_ne <= '1';
    else
      y_ne <= '0';
    end if;
    v := a;
    w := v;
    v := v xor b;
    y_var <= v;
    y_old <= w;
    w := (others => 'Z');
    y_fill <= w;
  end process;

  p_tb : process
    constant vals : std_logic_vector(0 to 8) := "UX01ZWLH-";
  begin
    a <= "UX01ZWLH-";
    for i in vals'range loop
      b <= (others => vals(i));
      wait for 1 ns;
      report "b=" & img(b) & " and=" & img(y_and) & " or=" & img(y_or) & " xor=" & img(y_xor)
        & " nand=" & img(y_nand) & " nor=" & img(y_nor) & " xnor=" & img(y_xnor)
        & " not=" & img(y_not) & " cp=" & img(y_cp) & " cat=" & img(y_cat)
        & " eq=" & std_logic'image(y_eq) & " ne=" & std_logic'image(y_ne)
        & " var=" & img(y_var) & " old=" & img(y_old) & " fill=" & img(y_fill);
    end loop;
    b <= a;
    wait for 1 ns;
    report "same eq=" & std_logic'image(y_eq) & " ne=" & std_logic'image(y_ne);
    wait;
  end process;
end architecture sim;
"#;

const GC_SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_w6gc is
end entity tb_w6gc;

architecture sim of tb_w6gc is
  signal a, b, y : std_logic_vector(7 downto 0) := (others => '0');
begin
  p_gc : process (a, b)
    variable acc : std_logic_vector(7 downto 0);
  begin
    acc := a;
    for i in 0 to 99999 loop
      acc := acc and b;
      acc := acc or a;
    end loop;
    y <= acc;
  end process;

  p_tb : process
  begin
    a <= "ZWLH01UX";
    b <= "HLZW-10X";
    wait for 1 ns;
    report "y1=" & std_logic'image(y(7)) & std_logic'image(y(6)) & std_logic'image(y(5))
      & std_logic'image(y(4)) & std_logic'image(y(3)) & std_logic'image(y(2))
      & std_logic'image(y(1)) & std_logic'image(y(0));
    b <= "ZZZZHHHH";
    wait for 1 ns;
    report "y2=" & std_logic'image(y(7)) & std_logic'image(y(6)) & std_logic'image(y(5))
      & std_logic'image(y(4)) & std_logic'image(y(3)) & std_logic'image(y(2))
      & std_logic'image(y(1)) & std_logic'image(y(0));
    wait;
  end process;
end architecture sim;
"#;

const OPS_SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_w6ops is
end entity tb_w6ops;

architecture sim of tb_w6ops is
  signal a : std_logic_vector(8 downto 0) := (others => '0');
  signal k : integer := 0;
  signal y_sl, y_hi, y_lo : std_logic_vector(3 downto 0);
  signal y_srl, y_sll, y_rol, y_ror, y_sra, y_cast : std_logic_vector(8 downto 0);
  signal y_bit : std_logic;
  signal y_case : integer;

  function img(v : std_logic_vector) return string is
    variable s : string(1 to v'length);
    variable c : string(1 to 3);
    variable j : integer := 1;
  begin
    for i in v'range loop
      c := std_logic'image(v(i));
      s(j) := c(2);
      j := j + 1;
    end loop;
    return s;
  end function;
begin
  p_ops : process (a, k)
  begin
    y_sl   <= a(6 downto 3);
    y_hi   <= a(8 downto 5);
    y_lo   <= a(3 downto 0);
    y_bit  <= a(k);
    y_srl  <= std_logic_vector(shift_right(unsigned(a), 2));
    y_sll  <= std_logic_vector(shift_left(unsigned(a), 3));
    y_rol  <= std_logic_vector(rotate_left(unsigned(a), 4));
    y_ror  <= std_logic_vector(rotate_right(unsigned(a), 1));
    y_sra  <= std_logic_vector(shift_right(signed(a), 3));
    y_cast <= std_logic_vector(signed(a));
    case a(3 downto 0) is
      when "0000" => y_case <= 0;
      when "1111" => y_case <= 15;
      when "0101" => y_case <= 5;
      when others => y_case <= -1;
    end case;
  end process;

  p_tb : process
    type vec_arr is array (natural range <>) of std_logic_vector(8 downto 0);
    constant pats : vec_arr := ("UX01ZWLH-", "ZZZZZ0101", "H0000L111", "-1HLZWXU0", "000001111");
  begin
    for p in pats'range loop
      for i in 0 to 8 loop
        a <= pats(p);
        k <= i;
        wait for 1 ns;
        report "a=" & img(a) & " k=" & integer'image(k) & " sl=" & img(y_sl) & " hi=" & img(y_hi)
          & " lo=" & img(y_lo) & " bit=" & std_logic'image(y_bit) & " srl=" & img(y_srl)
          & " sll=" & img(y_sll) & " rol=" & img(y_rol) & " ror=" & img(y_ror)
          & " sra=" & img(y_sra) & " cast=" & img(y_cast) & " case=" & integer'image(y_case);
      end loop;
    end loop;
    wait;
  end process;
end architecture sim;
"#;

struct Run {
    errors: usize,
    out: Vec<String>,
    exact_procs: Vec<String>,
    /// Wait-driven compiled processes with a `JumpTable` (case) in VM code.
    lifted_wait_procs: Vec<String>,
    pool_len: usize,
}

fn run(src: &str, top: &str, eval_only: bool, verify: bool) -> Run {
    let mut db = SourceDb::new();
    let fid = db.add_file("w6.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = if eval_only {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
    sim.set_quiet(true);
    sim.verify_vm = verify;
    let exact_procs = design
        .processes
        .iter()
        .enumerate()
        .filter(|(i, _)| {
            sim.plan.bytecode.procs[*i]
                .as_ref()
                .is_some_and(|c| c.nine_state_exact)
        })
        .map(|(_, p)| p.name.clone())
        .collect();
    let lifted_wait_procs = design
        .processes
        .iter()
        .enumerate()
        .filter(|(i, _)| {
            sim.plan.bytecode.procs[*i].as_ref().is_some_and(|c| {
                c.is_wait_driven
                    && c.code.iter().any(|ins| format!("{ins:?}").starts_with("JumpTable"))
            })
        })
        .map(|(_, p)| p.name.clone())
        .collect();
    if std::env::var_os("W6_DUMP").is_some() {
        for (i, p) in design.processes.iter().enumerate() {
            if let Some(c) = sim.plan.bytecode.procs[i].as_ref() {
                eprintln!("{} wait={} code={:?}", p.name, c.is_wait_driven, c.code);
            } else {
                eprintln!("{} not compiled {:?}", p.name, sim.plan.bytecode.outcomes[i]);
            }
        }
    }
    sim.run_until(1_000_000_000);
    Run {
        errors: sim.state.errors,
        out: sim.state.output_lines.clone(),
        pool_len: sim.state.l9_pool.len(),
        exact_procs,
        lifted_wait_procs,
    }
}

#[test]
fn nine_by_nine_pairs_vm_matches_eval_only() {
    let ev = run(SRC, "tb_w6", true, false);
    let vm = run(SRC, "tb_w6", false, false);
    let vv = run(SRC, "tb_w6", false, true);
    assert_eq!(ev.errors, 0, "eval errors: {:?}", ev.out);
    assert_eq!(ev.out.len(), 10, "eval output: {:?}", ev.out);
    assert!(
        vm.exact_procs.iter().any(|n| n.contains("p_dut")),
        "p_dut must be 9-state exact: {:?}",
        vm.exact_procs
    );
    assert_eq!(vm.out, ev.out, "VM output differs from eval-only");
    assert_eq!(vm.errors, 0);
    assert_eq!(vv.out, ev.out, "verify_vm output differs");
    assert_eq!(vv.errors, 0, "verify_vm reported mismatches: {:?}", vv.out);
    // The pass-through lanes must survive exactly (no 'X' collapse).
    assert!(ev.out[0].contains("cp=UX01ZWLH-"), "{}", ev.out[0]);
    assert!(ev.out[0].contains("fill=ZZZZZZZZZ"), "{}", ev.out[0]);
    assert!(vm.pool_len > 1, "VM never produced a 9-state handle");
}

#[test]
fn gc_compacts_pool_in_long_loops() {
    let ev = run(GC_SRC, "tb_w6gc", true, false);
    let vm = run(GC_SRC, "tb_w6gc", false, false);
    assert_eq!(ev.errors, 0, "eval: {:?}", ev.out);
    assert_eq!(ev.out.len(), 2, "eval: {:?}", ev.out);
    assert!(
        vm.exact_procs.iter().any(|n| n.contains("p_gc")),
        "p_gc must be 9-state exact: {:?}",
        vm.exact_procs
    );
    assert_eq!(vm.errors, 0, "VM errors (pool exhausted?): {:?}", vm.out);
    assert_eq!(vm.out, ev.out);
    assert!(vm.pool_len <= forkline_sim_pool_cap(), "pool {}", vm.pool_len);
}

fn forkline_sim_pool_cap() -> usize {
    32768
}

#[test]
fn slices_index_shifts_case_vm_matches_eval_only() {
    let ev = run(OPS_SRC, "tb_w6ops", true, false);
    let vm = run(OPS_SRC, "tb_w6ops", false, false);
    let vv = run(OPS_SRC, "tb_w6ops", false, true);
    assert_eq!(ev.errors, 0, "eval: {:?}", ev.out);
    assert_eq!(ev.out.len(), 45, "eval: {:?}", ev.out);
    assert!(
        vm.exact_procs.iter().any(|n| n.contains("p_ops")),
        "p_ops must be 9-state exact: {:?}",
        vm.exact_procs
    );
    assert_eq!(vm.out, ev.out, "VM output differs from eval-only");
    assert_eq!(vv.out, ev.out);
    assert_eq!(vv.errors, 0, "verify_vm: {:?}", vv.out);
    assert!(ev.out[0].contains("sl=01ZW"), "{}", ev.out[0]);
}

const CASE_SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_w6case is
end entity tb_w6case;

architecture sim of tb_w6case is
  signal b : std_logic_vector(3 downto 0) := "0000";
  signal y_rtl : integer := -9;
begin
  -- RTL (sensitivity-list) process: runs in the VM while b holds L/H.
  p_rtl : process (b)
  begin
    case b is
      when "0101" => y_rtl <= 5;
      when "1111" => y_rtl <= 15;
      when "0000" => y_rtl <= 0;
      when others => y_rtl <= -1;
    end case;
  end process;

  -- Wait-driven process: its LoadSig is exact since W6-2, so the case must see L/H too.
  p_wait : process
    variable r : integer;
  begin
    wait on b;
    case b is
      when "0101" => r := 5;
      when "1111" => r := 15;
      when "0000" => r := 0;
      when others => r := -1;
    end case;
    report "wait case=" & integer'image(r) & " rtl=" & integer'image(y_rtl);
  end process;

  p_tb : process
  begin
    b <= "LHLH"; wait for 1 ns;
    b <= "HHHH"; wait for 1 ns;
    b <= "LLLL"; wait for 1 ns;
    b <= "0101"; wait for 1 ns;
    b <= "1111"; wait for 1 ns;
    b <= "ZZZZ"; wait for 1 ns;
    b <= "0000"; wait for 1 ns;
    report "final rtl=" & integer'image(y_rtl);
    wait;
  end process;
end architecture sim;
"#;

/// Regression: a `case` on a vector holding L/H must take `others`, not the 0/1 choice
/// its lossy projection (L -> 0, H -> 1) would match ("LHLH" is not "0101").
#[test]
fn case_on_l_h_vectors_takes_others() {
    let ev = run(CASE_SRC, "tb_w6case", true, false);
    let vm = run(CASE_SRC, "tb_w6case", false, false);
    let vv = run(CASE_SRC, "tb_w6case", false, true);
    assert_eq!(ev.errors, 0, "eval: {:?}", ev.out);
    assert!(ev.out[0].contains("wait case=-1"), "{:?}", ev.out);
    assert!(ev.out[1].contains("wait case=-1"), "{:?}", ev.out);
    assert_eq!(vm.out, ev.out, "VM output differs from eval-only");
    assert_eq!(vv.out, ev.out);
    assert_eq!(vv.errors, 0, "verify_vm: {:?}", vv.out);
}

const LIFT_SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.textio.all;

entity tb_w6lift is
end entity tb_w6lift;

architecture sim of tb_w6lift is
  signal bus_s : std_logic_vector(7 downto 0) := "ZZZZ0101";
  signal ack : std_logic := '0';

  function img(v : std_logic_vector) return string is
    variable s : string(1 to v'length);
    variable c : string(1 to 3);
    variable j : integer := 1;
  begin
    for i in v'range loop
      c := std_logic'image(v(i));
      s(j) := c(2);
      j := j + 1;
    end loop;
    return s;
  end function;
begin
  -- Wait-driven hybrid process (a line local forces the interpreter for some
  -- statements) with logic-vector locals: W6-4 keeps the vectors in VM slots.
  p_mon : process
    variable l : line;
    variable v, w, u : std_logic_vector(7 downto 0);
  begin
    report "u=" & img(u);
    for i in 0 to 3 loop
      wait for 1 ns;
      v := bus_s;
      w := v(3 downto 0) & v(7 downto 4);
      v := v xor w;
      write(l, string'("tick"));
      report "v=" & img(v) & " w=" & img(w) & " bus=" & img(bus_s);
    end loop;
    wait;
  end process;

  p_tb : process
  begin
    wait for 1500 ps;
    bus_s <= "HLHLZZ01";
    wait for 1 ns;
    bus_s <= "UUUU-WXX";
    wait;
  end process;
end architecture sim;
"#;

/// W6-4: a wait-driven hybrid process keeps its logic-vector locals in the VM and
/// stays exact for every 9-state value, including the default 'U'.
#[test]
fn lifted_wait_driven_vector_locals_match_eval_only() {
    let ev = run(LIFT_SRC, "tb_w6lift", true, false);
    let vm = run(LIFT_SRC, "tb_w6lift", false, false);
    assert_eq!(ev.errors, 0, "eval: {:?}", ev.out);
    assert!(ev.out[0].contains("u=UUUUUUUU"), "{:?}", ev.out);
    assert_eq!(vm.out, ev.out, "VM output differs from eval-only");
    assert_eq!(vm.errors, 0);
}

const WAIT_CASE_SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.textio.all;

entity tb_w6wcase is
end entity tb_w6wcase;

architecture sim of tb_w6wcase is
  signal b : std_logic_vector(3 downto 0) := "0000";
begin
  -- Wait-driven hybrid process (the `line` local forces interpreted statements) whose
  -- vector local is lifted into a VM slot by W6-4a: the `case` runs as a VM JumpTable.
  p_wcase : process
    variable l : line;
    variable v : std_logic_vector(3 downto 0);
    variable r : integer;
  begin
    for i in 0 to 6 loop
      wait for 1 ns;
      v := b;
      case v is
        when "0101" => r := 5;
        when "1111" => r := 15;
        when "0000" => r := 0;
        when others => r := -1;
      end case;
      write(l, string'("x"));
      report "case=" & integer'image(r);
    end loop;
    wait;
  end process;

  p_tb : process
  begin
    wait for 500 ps;
    b <= "LHLH"; wait for 1 ns;
    b <= "HHHH"; wait for 1 ns;
    b <= "LLLL"; wait for 1 ns;
    b <= "0101"; wait for 1 ns;
    b <= "1111"; wait for 1 ns;
    b <= "ZZZZ"; wait for 1 ns;
    b <= "0000";
    wait;
  end process;
end architecture sim;
"#;

/// Regression on the path where the case/L-H bug class lives: a wait-driven VM process
/// (lifted vector local) must take `others` for "LHLH"/"HHHH"/"LLLL", like eval.
#[test]
fn wait_driven_lifted_case_on_l_h_takes_others() {
    let ev = run(WAIT_CASE_SRC, "tb_w6wcase", true, false);
    let vm = run(WAIT_CASE_SRC, "tb_w6wcase", false, false);
    assert_eq!(ev.errors, 0, "eval: {:?}", ev.out);
    assert_eq!(ev.out.len(), 7, "eval: {:?}", ev.out);
    for i in 0..3 {
        assert!(ev.out[i].contains("case=-1"), "{:?}", ev.out);
    }
    assert!(vm.lifted_wait_procs.iter().any(|n| n.contains("p_wcase")), "p_wcase must be a lifted VM process: {:?}", vm.lifted_wait_procs);
    assert_eq!(vm.out, ev.out, "VM output differs from eval-only");
}
