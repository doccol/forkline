//! Regression tests for TBF Wave 1 co-optimization fixes:
//! - IEEE 1076 §9.2.2 short-circuiting for `BOOLEAN` and `BIT` (`and`/`or`/`nand`/`nor`)
//! - `new string(1 to n)` allocating `SimVal::Str` (not `SimVal::Array`)
//! - Nested `access array` read/write (`v_words(id)(i) := ...`)
//! - 2D arrays declared inside `protected body` (`t_cell`)
//! - Sub-element signal assignment superseded by whole-signal packed VM assignment (`uart_tx`)

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run_vhdl(src: &str, top: &str, max_time_fs: u64) -> (usize, i32, Vec<String>, usize) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave1_test.vhd", src.to_owned());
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
    let vm_procs = sim.plan.bytecode.compiled_count;
    sim.run_until(max_time_fs);
    (
        sim.state.errors,
        sim.state.exit_code,
        sim.state.output_lines.clone(),
        vm_procs,
    )
}

#[test]
fn lrm_9_2_2_short_circuit_boolean_and_bit_in_eval_and_vm() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_short_circuit is
end entity tb_short_circuit;

architecture sim of tb_short_circuit is
  signal s_clk : std_logic := '0';
  signal s_idx : integer := 0;
  signal s_ok  : std_logic := '0';
  type t_arr is array (0 to 3) of integer;
  constant c_arr : t_arr := (10, 20, 30, 40);
begin
  -- Compiles on VM: exercises bytecode `ShortCircuit` instruction.
  p_vm : process(s_clk)
  begin
    if rising_edge(s_clk) then
      if (s_idx = 0) or (c_arr(s_idx - 1) = 10) then
        if (s_idx > 0) and (c_arr(s_idx - 1) = 99) then
          s_ok <= '0';
        else
          s_ok <= '1';
        end if;
      end if;
    end if;
  end process;

  -- Exercises EvalCtx short-circuiting across `and`, `or`, `nand`, `nor` for boolean & bit.
  p_eval : process
    variable v_arr : t_arr := (1, 2, 3, 4);
    variable i : integer := 0;
    variable b0 : bit := '0';
    variable b1 : bit := '1';
    variable r  : boolean;
  begin
    r := (i > 0) and (v_arr(i - 1) = 1);
    assert not r report "and should short-circuit false" severity failure;

    r := (i = 0) or (v_arr(i - 1) = 1);
    assert r report "or should short-circuit true" severity failure;

    r := (i > 0) nand (v_arr(i - 1) = 1);
    assert r report "nand should short-circuit true on false LHS" severity failure;

    r := (i = 0) nor (v_arr(i - 1) = 1);
    assert not r report "nor should short-circuit false on true LHS" severity failure;

    assert (b0 and b1) = '0' report "bit and" severity failure;
    assert (b1 or b0) = '1' report "bit or" severity failure;
    assert (b0 nand b1) = '1' report "bit nand" severity failure;
    assert (b1 nor b0) = '0' report "bit nor" severity failure;

    s_clk <= '1';
    wait for 10 ns;
    assert s_ok = '1' report "VM short-circuit failed" severity failure;
    report "SHORT_CIRCUIT_OK";
    std.env.finish;
    wait;
  end process;
end architecture sim;
"#;
    let (errors, exit_code, outputs, _vm) = run_vhdl(src, "tb_short_circuit", 100_000_000);
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert_eq!(exit_code, 0);
    assert!(outputs.iter().any(|l| l.contains("SHORT_CIRCUIT_OK")));
}

#[test]
fn allocator_new_string_matches_inout_string_overload() {
    let src = r#"
entity tb_new_str is
end entity tb_new_str;

architecture sim of tb_new_str is
  type t_str_acc is access string;

  procedure p_put_str(dst : inout string; pos : inout natural; s : string) is
  begin
    for i in s'range loop
      dst(pos) := s(i);
      pos := pos + 1;
    end loop;
  end procedure p_put_str;
begin
  process
    variable buf : t_str_acc := null;
    variable pos : natural := 1;
  begin
    buf := new string(1 to 8);
    p_put_str(buf.all, pos, "hello");
    assert buf.all(1 to 5) = "hello"
      report "expected hello, got '" & buf.all(1 to 5) & "'"
      severity failure;
    assert pos = 6 report "expected pos=6" severity failure;
    deallocate(buf);
    report "NEW_STR_OK";
    std.env.finish;
    wait;
  end process;
end architecture sim;
"#;
    let (errors, exit_code, outputs, _) = run_vhdl(src, "tb_new_str", 10_000_000);
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert_eq!(exit_code, 0);
    assert!(outputs.iter().any(|l| l.contains("NEW_STR_OK")));
}

#[test]
fn nested_access_array_read_write_and_2d_protected_array() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package p_nested_acc is
  type t_words is array (natural range <>) of std_logic_vector(31 downto 0);
  type t_store is protected
    procedure put(id : natural; data : t_words);
    impure function get(id : natural; idx : natural) return std_logic_vector;
    procedure hit_cell(x : natural; c : natural);
    impure function cell_count(x : natural; c : natural) return natural;
  end protected t_store;
end package p_nested_acc;

package body p_nested_acc is
  type t_store is protected body
    type t_words_acc is access t_words;
    type t_words_arr is array (natural range <>) of t_words_acc;
    type t_words_aacc is access t_words_arr;
    type t_cell is array (0 to 3, 0 to 63) of natural;

    variable v_words : t_words_aacc := null;
    variable v_cell  : t_cell := (others => (others => 0));

    procedure put(id : natural; data : t_words) is
    begin
      if v_words = null then
        v_words := new t_words_arr(0 to 7);
      end if;
      v_words(id) := new t_words(0 to data'length - 1);
      for i in 0 to data'length - 1 loop
        v_words(id)(i) := data(data'left + i);
      end loop;
    end procedure put;

    impure function get(id : natural; idx : natural) return std_logic_vector is
    begin
      return v_words(id)(idx);
    end function get;

    procedure hit_cell(x : natural; c : natural) is
    begin
      v_cell(x, c) := v_cell(x, c) + 1;
    end procedure hit_cell;

    impure function cell_count(x : natural; c : natural) return natural is
    begin
      return v_cell(x, c);
    end function cell_count;
  end protected body t_store;
end package body p_nested_acc;

library ieee;
use ieee.std_logic_1164.all;
use work.p_nested_acc.all;

entity tb_nested_acc is
end entity tb_nested_acc;

architecture sim of tb_nested_acc is
  shared variable g_store : t_store;
begin
  process
    variable w : t_words(0 to 1);
    variable got0, got1 : std_logic_vector(31 downto 0);
  begin
    w(0) := x"00000011";
    w(1) := x"CAFEBABE";
    g_store.put(1, w);
    got0 := g_store.get(1, 0);
    got1 := g_store.get(1, 1);
    assert got0 = x"00000011" report "word 0 mismatch" severity failure;
    assert got1 = x"CAFEBABE" report "word 1 mismatch" severity failure;

    g_store.hit_cell(0, 11);
    g_store.hit_cell(0, 11);
    g_store.hit_cell(3, 63);
    assert g_store.cell_count(0, 11) = 2 report "cell (0,11) mismatch" severity failure;
    assert g_store.cell_count(3, 63) = 1 report "cell (3,63) mismatch" severity failure;
    assert g_store.cell_count(2, 42) = 0 report "unwritten cell should be 0" severity failure;

    report "NESTED_ACC_2D_OK";
    std.env.finish;
    wait;
  end process;
end architecture sim;
"#;
    let (errors, exit_code, outputs, _) = run_vhdl(src, "tb_nested_acc", 10_000_000);
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert_eq!(exit_code, 0);
    assert!(outputs.iter().any(|l| l.contains("NESTED_ACC_2D_OK")));
}

#[test]
fn subelement_assign_superseded_by_whole_signal_packed_assign_on_vm() {
    // Regression for `uart_tx.vhd`: `r_shift(0) <= '1';` followed in the same delta
    // by `r_shift <= '1' & i_byte & '0';` must yield bit 0 = '0' (not '1').
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_packed_vs_subelem is
end entity tb_packed_vs_subelem;

architecture sim of tb_packed_vs_subelem is
  signal i_clk   : std_logic := '0';
  signal i_dv    : std_logic := '0';
  signal i_byte  : std_logic_vector(7 downto 0) := x"55";
  signal r_shift : std_logic_vector(9 downto 0) := (others => '1');
begin
  p_dut : process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_shift(0) <= '1';
      if i_dv = '1' then
        r_shift <= '1' & i_byte & '0';
      end if;
    end if;
  end process p_dut;

  p_tb : process
  begin
    i_dv <= '1';
    i_byte <= x"55";
    wait for 5 ns;
    i_clk <= '1';
    wait for 5 ns;
    -- '1' & "01010101" & '0' = "1010101010" (start bit at LSB = '0', NOT '1'!)
    assert r_shift = "1010101010"
      report "expected 1010101010, got " & to_string(r_shift)
      severity failure;
    i_clk <= '0';
    i_dv <= '0';
    wait for 5 ns;
    i_clk <= '1';
    wait for 5 ns;
    assert r_shift = "1010101011"
      report "expected 1010101011 when i_dv='0', got " & to_string(r_shift)
      severity failure;
    report "PACKED_SUBELEM_OK";
    std.env.finish;
    wait;
  end process p_tb;
end architecture sim;
"#;
    let (errors, exit_code, outputs, vm_procs) =
        run_vhdl(src, "tb_packed_vs_subelem", 100_000_000);
    assert!(vm_procs >= 1, "expected p_dut to compile to bytecode VM");
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert_eq!(exit_code, 0);
    assert!(outputs.iter().any(|l| l.contains("PACKED_SUBELEM_OK")));
}

#[test]
fn access_string_dot_all_indexed_and_slice_write() {
    // Regression for `tbf_py_pkg.vhd`: `buf := new string(1 to n); buf.all(pos) := c;`
    // and slice writes `buf.all(a to b) := s;` / `buf(a to b) := s;`.
    let src = r#"
library std;
use std.textio.all;

entity tb_access_str_all is
end entity tb_access_str_all;

architecture sim of tb_access_str_all is
begin
  process
    variable buf : line;
    constant c_proto : string := "tbf_py/1";
  begin
    buf := new string(1 to c_proto'length);
    for i in c_proto'range loop
      buf.all(i) := c_proto(i);
    end loop;
    assert buf.all = "tbf_py/1"
      report "expected tbf_py/1, got '" & buf.all & "'"
      severity failure;

    buf.all(5 to 8) := "9999";
    assert buf.all = "tbf_9999"
      report "expected tbf_9999, got '" & buf.all & "'"
      severity failure;

    buf(1 to 3) := "ABC";
    assert buf.all = "ABC_9999"
      report "expected ABC_9999, got '" & buf.all & "'"
      severity failure;

    deallocate(buf);
    report "ACCESS_STR_ALL_OK";
    std.env.finish;
    wait;
  end process;
end architecture sim;
"#;
    let (errors, exit_code, outputs, _) = run_vhdl(src, "tb_access_str_all", 10_000_000);
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert_eq!(exit_code, 0);
    assert!(outputs.iter().any(|l| l.contains("ACCESS_STR_ALL_OK")));
}

#[test]
fn real_value_attr_and_function_array_generic_map() {
    // Regression for `tb_tbf_py_basic` (`real'value("0.0")` -> `check_near`)
    // and `tb_tbf_py_fir` (`TAPS => f_dut_taps` integer_vector generic map).
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity child_fir is
  generic (
    TAPS : integer_vector := (0 => 1)
  );
  port (
    o_sum : out integer
  );
end entity child_fir;

architecture rtl of child_fir is
  type t_sr is array (0 to TAPS'length - 1) of integer;
  signal r_sr : t_sr := (others => 0);
begin
  process
    variable acc : integer := 0;
  begin
    for k in 0 to TAPS'length - 1 loop
      acc := acc + TAPS(TAPS'low + k);
    end loop;
    o_sum <= acc + r_sr'length;
    wait;
  end process;
end architecture rtl;

entity tb_real_and_arr_gen is
  generic (
    g_BUMP : integer := 1
  );
end entity tb_real_and_arr_gen;

architecture sim of tb_real_and_arr_gen is
  constant c_Taps : integer_vector(0 to 4) := (8, 16, 24, 16, 8);
  function f_taps return integer_vector is
    variable t : integer_vector(0 to 4);
  begin
    t := c_Taps;
    if g_BUMP = 1 then
      t(0) := t(0) + 1;
    end if;
    return t;
  end function f_taps;
  signal s_sum : integer := 0;
begin
  u_dut : entity work.child_fir
    generic map (
      TAPS => f_taps
    )
    port map (
      o_sum => s_sum
    );

  process
    procedure check_r(a : real; b : real) is
    begin
      assert abs(a - b) < 1.0e-9
        report "real mismatch"
        severity failure;
    end procedure check_r;
    variable r0 : real;
    variable r1 : real;
  begin
    r0 := real'value("0.0");
    r1 := real'value("-12.5e-1");
    check_r(r0, 0.0);
    check_r(r1, -1.25);
    wait for 1 ns;
    -- sum(9,16,24,16,8) = 73, plus r_sr'length (5) = 78.
    assert s_sum = 78
      report "expected s_sum=78, got " & integer'image(s_sum)
      severity failure;
    report "REAL_AND_ARR_GEN_OK";
    std.env.finish;
    wait;
  end process;
end architecture sim;
"#;
    let (errors, exit_code, outputs, _) = run_vhdl(src, "tb_real_and_arr_gen", 10_000_000);
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert_eq!(exit_code, 0);
    assert!(outputs.iter().any(|l| l.contains("REAL_AND_ARR_GEN_OK")));
}
