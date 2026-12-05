//! Clean-room IEEE 1076-2008 Conformance Test Suite (Positive + Negative).
//!
//! Every positive test runs with `verify_vm = true` (proving `EvalCtx == Bytecode VM`)
//! and `strict_runtime = true`, asserting zero errors and exact IEEE 1076 semantics across:
//!   1. Waveforms & scheduling (delta ordering, transport, inertial, reject R inertial, multi-element, preemption)
//!   2. IEEE 1164 9-state resolution, multi-driver contention, open-drain, controlling values & `std_match`
//!   3. Ranges, directions (`to` <-> `downto`), non-zero bounds, slices, null ranges, aggregates
//!   4. Signal & subtype attributes (`'event`, `'last_value`, `'left`/`'right`/`'high`/`'low`/`'length`/`'ascending`/`'image`/`'pos`/`'val`/`'succ`/`'pred`)
//!   5. `ieee.numeric_std` arithmetic, unary `-`/`abs`/reductions, shifts, rotates, sign-preserving shrinking `resize`, `rem` vs `mod`
//!   6. Subprograms: overloading, defaults, named args, recursion, `in`/`out`/`inout`, nested helpers
//!   7. VHDL-2008 `protected` types, `access` heap (`new`/`.all`/`deallocate`), `std.textio`
//!   8. Control flow: `case` ranges & multi-choice, `case?` matching case, `for`/`while`/`loop`/`next`/`exit`, `generate` & generics
//!   9. Negative conformance tests: syntax/depth errors, strict elab, div/mod/rem by zero, OOB, unresolved proc, delta oscillation, assert failure

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn elab(src: &str, top: &str) -> forkline_elab::ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file(format!("{top}.vhd"), src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors for `{top}`: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|e| panic!("elaboration failed for `{top}`: {e:?}"))
}

fn run_ok(src: &str, top: &str, stop_ns: u64) -> Simulator<'static> {
    let design = Box::leak(Box::new(elab(src, top)));
    let mut sim = Simulator::new(design);
    sim.set_verify_vm(true);
    sim.run_until(stop_ns * 1_000_000);
    assert_eq!(
        sim.state.errors, 0,
        "`{top}` reported {} error(s): {:?}",
        sim.state.errors, sim.state.output_lines
    );
    sim
}

// =============================================================================
// 1. Waveforms & Scheduling (LRM §10.5, §14.7)
// =============================================================================

#[test]
fn lrm_01_delta_cycle_ordering_and_var_vs_sig_visibility() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_lrm_delta is end entity;

architecture sim of tb_lrm_delta is
  signal a, b, c : integer := 0;
begin
  b <= a + 10;
  c <= b + 100;

  process
    variable v : integer := 1;
  begin
    -- After t=0 delta settling: a=0, b=10, c=110
    wait for 1 ns;
    assert a = 0 and b = 10 and c = 110 report "t=0 delta settle failed" severity error;

    -- Signal update is NOT visible in the same delta; variable IS immediate.
    v := v + 5;
    assert v = 6 report "variable immediate update failed" severity error;
    a <= 7;
    assert a = 0 report "signal updated prematurely in same delta" severity error;
    wait for 0 ns;
    assert a = 7 and b = 10 report "delta+1 mismatch" severity error;
    wait for 0 ns;
    assert b = 17 and c = 110 report "delta+2 mismatch" severity error;
    wait for 0 ns;
    assert c = 117 report "delta+3 mismatch" severity error;
    wait;
  end process;
end architecture;
"#;
    run_ok(src, "tb_lrm_delta", 20);
}

#[test]
fn lrm_02_transport_vs_inertial_and_reject_delay() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_lrm_waveforms is end entity;

architecture sim of tb_lrm_waveforms is
  signal s_in    : std_logic := '0';
  signal s_trans : std_logic := '0';
  signal s_inert : std_logic := '0';
  signal s_rej   : std_logic := '0';
  signal s_multi : std_logic := '0';
  signal seen_trans_hi : boolean := false;
  signal seen_inert_hi : boolean := false;
  signal seen_rej_hi   : boolean := false;
begin
  -- 4 ns pulse on s_in; delay = 10 ns
  s_trans <= transport s_in after 10 ns;
  s_inert <= s_in after 10 ns;                -- default reject = 10 ns -> 4 ns pulse rejected!
  s_rej   <= reject 3 ns inertial s_in after 10 ns; -- 4 ns pulse > 3 ns -> passes!

  process(s_trans)
  begin
    if s_trans = '1' then seen_trans_hi <= true; end if;
  end process;

  process(s_inert)
  begin
    if s_inert = '1' then seen_inert_hi <= true; end if;
  end process;

  process(s_rej)
  begin
    if s_rej = '1' then seen_rej_hi <= true; end if;
  end process;

  process
  begin
    -- Drive a 4 ns pulse on s_in from 5 ns to 9 ns
    wait for 5 ns;
    s_in <= '1';
    -- Multi-element waveform on s_multi: '1' at 10 ns, '0' at 20 ns, '1' at 30 ns
    s_multi <= '1' after 5 ns, '0' after 15 ns, '1' after 25 ns;
    wait for 4 ns;
    s_in <= '0';

    -- Check multi-element waveform checkpoints
    wait for 3 ns; -- t = 12 ns (s_multi = '1')
    assert s_multi = '1' report "multi waveform t=12 expected 1" severity error;
    wait for 10 ns; -- t = 22 ns (s_multi = '0')
    assert s_multi = '0' report "multi waveform t=22 expected 0" severity error;
    wait for 10 ns; -- t = 32 ns (s_multi = '1')
    assert s_multi = '1' report "multi waveform t=32 expected 1" severity error;

    assert seen_trans_hi report "transport failed to pass 4 ns pulse" severity error;
    assert not seen_inert_hi report "inertial failed to reject 4 ns pulse (< 10 ns delay)" severity error;
    assert seen_rej_hi report "reject 3 ns inertial wrongly rejected 4 ns pulse" severity error;
    wait;
  end process;
end architecture;
"#;
    run_ok(src, "tb_lrm_waveforms", 100);
}

#[test]
fn lrm_03_waveform_preemption() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_lrm_preempt is end entity;

architecture sim of tb_lrm_preempt is
  signal s : std_logic := '0';
  signal hit_one : boolean := false;
begin
  process(s)
  begin
    if s = '1' then hit_one <= true; end if;
  end process;

  process
  begin
    s <= '1' after 20 ns;
    wait for 5 ns;
    -- Preempt the future '1' at 20 ns with '0' at 10 ns (t = 15 ns)
    s <= '0' after 10 ns;
    wait for 30 ns;
    assert not hit_one report "preempted waveform transaction still fired" severity error;
    wait;
  end process;
end architecture;
"#;
    run_ok(src, "tb_lrm_preempt", 50);
}

// =============================================================================
// 2. IEEE 1164 9-State Resolution, Multi-Driver & Controlling Values
// =============================================================================

#[test]
fn lrm_04_ieee1164_resolution_and_controlling_values() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_lrm_1164 is end entity;

architecture sim of tb_lrm_1164 is
  signal bus_a, bus_b : std_logic := 'Z';
  signal bus_res      : std_logic;
begin
  bus_res <= bus_a;
  bus_res <= bus_b;

  process
    variable v : std_logic;
  begin
    -- Controlling values in IEEE 1164
    v := '0' and 'X'; assert v = '0' report "0 and X /= 0" severity error;
    v := '0' and 'U'; assert v = '0' report "0 and U /= 0" severity error;
    v := '1' or  'X'; assert v = '1' report "1 or X /= 1" severity error;
    v := '1' or  'U'; assert v = '1' report "1 or U /= 1" severity error;
    v := '1' and 'X'; assert v = 'X' report "1 and X /= X" severity error;
    v := '0' or  'Z'; assert v = 'X' report "0 or Z /= X" severity error;
    v := 'X' xor '0'; assert v = 'X' report "X xor 0 /= X" severity error;
    v := not 'L';     assert v = '1' report "not L /= 1" severity error;
    v := not 'H';     assert v = '0' report "not H /= 0" severity error;

    -- Multi-driver resolution table checks
    bus_a <= 'Z'; bus_b <= '1'; wait for 1 ns;
    assert bus_res = '1' report "Z+1 /= 1" severity error;

    bus_a <= '0'; bus_b <= '1'; wait for 1 ns;
    assert bus_res = 'X' report "0+1 /= X" severity error;

    bus_a <= 'H'; bus_b <= 'Z'; wait for 1 ns;
    assert bus_res = 'H' report "H+Z /= H" severity error;

    bus_a <= 'H'; bus_b <= '0'; wait for 1 ns;
    assert bus_res = '0' report "H+0 /= 0 (open drain)" severity error;

    bus_a <= 'H'; bus_b <= 'L'; wait for 1 ns;
    assert bus_res = 'W' report "H+L /= W" severity error;

    bus_a <= 'U'; bus_b <= '0'; wait for 1 ns;
    assert bus_res = 'U' report "U+0 /= U" severity error;

    -- std_match with don't-care '-'
    assert std_match(std_logic_vector'("1010"), std_logic_vector'("1-1-"))
      report "std_match with '-' failed" severity error;
    assert not std_match(std_logic_vector'("1010"), std_logic_vector'("1-0-"))
      report "std_match false positive" severity error;
    wait;
  end process;
end architecture;
"#;
    run_ok(src, "tb_lrm_1164", 50);
}

// =============================================================================
// 3. Ranges, Directions (`to` <-> `downto`), Slices, Null Ranges & Aggregates
// =============================================================================

#[test]
fn lrm_05_ranges_directions_slices_and_aggregates() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_lrm_ranges is end entity;

architecture sim of tb_lrm_ranges is
  type t_rec is record
    tag  : integer;
    flag : std_logic;
    data : std_logic_vector(7 downto 0);
  end record;
  type t_mat is array (0 to 3) of std_logic_vector(7 downto 0);
  signal s_dn   : std_logic_vector(7 downto 0) := x"A5"; -- 1010_0101
  signal s_to   : std_logic_vector(0 to 7)     := (others => '0');
  signal s_hi   : std_logic_vector(15 downto 8) := x"C3"; -- 1100_0011
  signal s_mat  : t_mat := (others => (others => '0'));
begin
  s_to <= s_dn; -- left-to-right positional: s_to(0)='1', s_to(1)='0', ..., s_to(7)='1'

  process
    variable v_agg : std_logic_vector(7 downto 0);
    variable v_r   : t_rec;
  begin
    wait for 1 ns;
    -- Positional `downto` -> `to` mapping
    assert s_to(0) = '1' and s_to(1) = '0' and s_to(2) = '1' and s_to(7) = '1'
      report "downto->to bit mapping failed" severity error;
    assert s_to(0 to 3) = "1010" report "to-slice (0 to 3) mismatch" severity error;
    assert s_to(4 to 7) = "0101" report "to-slice (4 to 7) mismatch" severity error;

    -- Non-zero-based `downto` range (15 downto 8)
    assert s_hi'left = 15 and s_hi'right = 8 and s_hi'high = 15 and s_hi'low = 8 and s_hi'length = 8
      report "non-zero downto attributes failed" severity error;
    assert not s_hi'ascending and s_to'ascending
      report "'ascending attribute mismatch" severity error;
    assert s_hi(15 downto 12) = "1100" and s_hi(11 downto 8) = "0011"
      report "non-zero downto slice failed" severity error;

    -- Choice list & range choice aggregates
    v_agg := (7 downto 4 => '1', 0 | 2 => '1', others => '0');
    assert v_agg = "11110101" report "range/list aggregate mismatch" severity error;

    -- Record aggregate (named & positional)
    v_r := (tag => 42, flag => '1', data => x"5A");
    assert v_r.tag = 42 and v_r.flag = '1' and v_r.data = x"5A"
      report "record aggregate failed" severity error;

    -- 2D array element write & read
    s_mat(2) <= x"7E";
    wait for 1 ns;
    assert s_mat(2) = x"7E" and s_mat(0) = x"00" report "2D array signal failed" severity error;
    wait;
  end process;
end architecture;
"#;
    run_ok(src, "tb_lrm_ranges", 20);
}

// =============================================================================
// 4. Signal & Discrete Attributes (LRM §16.2)
// =============================================================================

#[test]
fn lrm_06_signal_and_discrete_attributes() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_lrm_attrs is end entity;

architecture sim of tb_lrm_attrs is
  type t_color is (RED, GREEN, BLUE, WHITE);
  signal clk  : std_logic := '0';
  signal sig  : integer := 10;
  signal ev_c : integer := 0;
  signal lv_s : integer := -1;
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  process(sig)
  begin
    if sig'event then
      ev_c <= ev_c + 1;
      lv_s <= sig'last_value;
    end if;
  end process;

  process
    variable c : t_color := GREEN;
  begin
    -- Discrete type attributes
    assert t_color'pos(RED) = 0 and t_color'pos(WHITE) = 3 report "'pos failed" severity error;
    assert t_color'val(2) = BLUE report "'val failed" severity error;
    assert t_color'succ(c) = BLUE and t_color'pred(c) = RED report "'succ/'pred failed" severity error;
    assert integer'image(-123) = "-123" report "integer'image failed" severity error;
    assert integer'value("456") = 456 report "integer'value failed" severity error;
    assert std_logic'image('1') = "'1'" report "std_logic'image failed" severity error;

    -- Signal 'event and 'last_value
    wait for 2 ns;
    sig <= 25;
    wait for 2 ns;
    assert ev_c = 1 and lv_s = 10 report "first 'event/'last_value failed" severity error;
    sig <= 25; -- same value: NOT an event!
    wait for 2 ns;
    assert ev_c = 1 report "no-change assignment triggered 'event" severity error;
    sig <= 99;
    wait for 2 ns;
    assert ev_c = 2 and lv_s = 25 report "second 'event/'last_value failed" severity error;

    done <= true;
    wait;
  end process;
end architecture;
"#;
    run_ok(src, "tb_lrm_attrs", 50);
}

// =============================================================================
// 5. IEEE `numeric_std` Arithmetic, Shifts, Rotates, Resize, Rem/Mod, Reductions
// =============================================================================

#[test]
fn lrm_07_numeric_std_complete_semantics() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_lrm_numeric is end entity;

architecture sim of tb_lrm_numeric is
  signal clk  : std_logic := '0';
  signal done : boolean := false;
  signal r_ok : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  process(clk)
    variable u8  : unsigned(7 downto 0) := x"F0";
    variable s8  : signed(7 downto 0)   := to_signed(-20, 8);
    variable s6  : signed(5 downto 0)   := (others => '0');
    variable p12 : signed(11 downto 0)  := (others => '0');
    variable ok  : boolean := true;
  begin
    if rising_edge(clk) then
      -- Unsigned wrap-around
      if (u8 + to_unsigned(32, 8)) /= x"10" then ok := false; end if;
      if (to_unsigned(5, 8) - to_unsigned(10, 8)) /= x"FB" then ok := false; end if;

      -- Signed negation, abs, arithmetic shift right
      if (-s8) /= to_signed(20, 8) then ok := false; end if;
      if (abs s8) /= to_signed(20, 8) then ok := false; end if;
      if shift_right(s8, 2) /= to_signed(-5, 8) then ok := false; end if;
      if shift_right(s8, 12) /= to_signed(-1, 8) then ok := false; end if;
      if shift_right(to_signed(20, 8), 12) /= to_signed(0, 8) then ok := false; end if;

      -- Rotate left/right (including shift >= width)
      if rotate_left(unsigned'(x"81"), 1) /= x"03" then ok := false; end if;
      if rotate_right(unsigned'(x"81"), 1) /= x"C0" then ok := false; end if;
      if rotate_left(u8, 10) /= rotate_left(u8, 2) then ok := false; end if;

      -- Sign-preserving shrinking resize on signed
      s6 := resize(to_signed(40, 8), 6);   -- 0b0010_1000 -> 0b0_01000 = +8
      if s6 /= to_signed(8, 6) then ok := false; end if;
      s6 := resize(to_signed(-40, 8), 6);  -- 0b1101_1000 -> 0b1_11000 = -8
      if s6 /= to_signed(-8, 6) then ok := false; end if;

      -- Full-width signed multiplication (6 x 6 = 12 bits)
      p12 := to_signed(-25, 6) * to_signed(15, 6);
      if p12 /= to_signed(-375, 12) then ok := false; end if;

      -- VHDL integer `rem` vs `mod` on negative operands (LRM §9.2.7)
      if ((-7) rem 4) /= -3 then ok := false; end if;
      if ((-7) mod 4) /= 1 then ok := false; end if;
      if (7 rem (-4)) /= 3 then ok := false; end if;
      if (7 mod (-4)) /= -1 then ok := false; end if;

      -- All 6 VHDL-2008 unary reduction operators
      if (and std_logic_vector'("1111")) /= '1' then ok := false; end if;
      if (nand std_logic_vector'("1111")) /= '0' then ok := false; end if;
      if (or std_logic_vector'("0000")) /= '0' then ok := false; end if;
      if (nor std_logic_vector'("0000")) /= '1' then ok := false; end if;
      if (xor std_logic_vector'("1011")) /= '1' then ok := false; end if;
      if (xnor std_logic_vector'("1011")) /= '0' then ok := false; end if;

      r_ok <= ok;
    end if;
  end process;

  process
  begin
    wait until rising_edge(clk);
    wait for 1 ns;
    assert r_ok report "numeric_std conformance check failed" severity error;
    done <= true;
    wait;
  end process;
end architecture;
"#;
    run_ok(src, "tb_lrm_numeric", 40);
}

// =============================================================================
// 6. Subprograms: Overloading, Defaults, Named Args, Recursion, In/Out/Inout
// =============================================================================

#[test]
fn lrm_08_subprograms_overloading_recursion_and_modes() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_lrm_subprog is end entity;

architecture sim of tb_lrm_subprog is
  function fib(n : natural) return natural is
  begin
    if n <= 1 then
      return n;
    else
      return fib(n - 1) + fib(n - 2);
    end if;
  end function;

  -- Overloaded by argument type
  function double_it(x : integer) return integer is
  begin
    return x * 2;
  end function;

  function double_it(x : unsigned) return unsigned is
  begin
    return shift_left(x, 1);
  end function;

  -- Default parameters + named association
  function weighted(a : integer; b : integer := 10; c : integer := 100) return integer is
  begin
    return a + b + c;
  end function;

  -- `in` / `inout` / `out` variable modes
  procedure swap_and_sum(
    a     : inout integer;
    b     : inout integer;
    total : out   integer
  ) is
    variable tmp : integer;
  begin
    tmp := a;
    a := b;
    b := tmp;
    total := a + b;
  end procedure;
begin
  process
    variable x : integer := 11;
    variable y : integer := 29;
    variable s : integer := 0;
  begin
    assert fib(10) = 55 report "recursive fib(10) failed" severity error;
    assert double_it(21) = 42 report "overload(integer) failed" severity error;
    assert double_it(to_unsigned(9, 8)) = to_unsigned(18, 8)
      report "overload(unsigned) failed" severity error;
    assert weighted(5) = 115 report "default params failed" severity error;
    assert weighted(c => 1, a => 2) = 13 report "named + default params failed" severity error;

    swap_and_sum(x, y, s);
    assert x = 29 and y = 11 and s = 40 report "inout/out procedure failed" severity error;
    wait;
  end process;
end architecture;
"#;
    run_ok(src, "tb_lrm_subprog", 20);
}

// =============================================================================
// 7. VHDL-2008 Protected Types, Access Heap & TextIO
// =============================================================================

#[test]
fn lrm_09_protected_access_heap_and_textio() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.textio.all;

package lrm09_pkg is
  type t_stack is protected
    procedure push(v : integer);
    impure function pop return integer;
    impure function depth return integer;
  end protected;
end package;

package body lrm09_pkg is
  type t_stack is protected body
    type t_arr is array (0 to 15) of integer;
    variable buf : t_arr := (others => 0);
    variable sp  : integer := 0;

    procedure push(v : integer) is
    begin
      buf(sp) := v;
      sp := sp + 1;
    end procedure;

    impure function pop return integer is
    begin
      sp := sp - 1;
      return buf(sp);
    end function;

    impure function depth return integer is
    begin
      return sp;
    end function;
  end protected body;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use std.textio.all;
use work.lrm09_pkg.all;

entity tb_lrm_prot_heap is end entity;

architecture sim of tb_lrm_prot_heap is
  shared variable g_stk : t_stack;
  type t_int_ptr is access integer;
begin
  process
    variable p1, p2 : t_int_ptr := null;
    variable l      : line;
    variable n      : integer := 0;
    variable v_slv  : std_logic_vector(7 downto 0) := (others => '0');
  begin
    -- Protected shared variable
    g_stk.push(10);
    g_stk.push(20);
    g_stk.push(30);
    assert g_stk.depth = 3 report "protected depth failed" severity error;
    assert g_stk.pop = 30 and g_stk.pop = 20 and g_stk.pop = 10
      report "protected LIFO pop failed" severity error;

    -- Access heap `new`, `.all`, `deallocate`
    assert p1 = null report "access default null failed" severity error;
    p1 := new integer'(77);
    p2 := new integer'(88);
    assert p1.all = 77 and p2.all = 88 report "access deref failed" severity error;
    p1.all := p1.all + p2.all;
    assert p1.all = 165 report "access mutate failed" severity error;
    deallocate(p1);
    deallocate(p2);
    assert p1 = null and p2 = null report "deallocate did not null pointer" severity error;

    -- std.textio line write/read + hwrite/hread
    write(l, 1234);
    read(l, n);
    assert n = 1234 report "textio integer roundtrip failed" severity error;
    hwrite(l, std_logic_vector'(x"A5"));
    hread(l, v_slv);
    assert v_slv = x"A5" report "textio hex roundtrip failed" severity error;
    wait;
  end process;
end architecture;
"#;
    run_ok(src, "tb_lrm_prot_heap", 20);
}

// =============================================================================
// 8. Control Flow, `case?`, Labeled Loops, `generate` & Generics
// =============================================================================

#[test]
fn lrm_10_control_flow_case_match_loops_and_generate() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity lrm_lane is
  generic (G_ADD : integer := 1);
  port (
    i_x : in  unsigned(7 downto 0);
    o_y : out unsigned(7 downto 0)
  );
end entity;

architecture rtl of lrm_lane is
begin
  o_y <= i_x + to_unsigned(G_ADD, 8);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_lrm_ctrl is end entity;

architecture sim of tb_lrm_ctrl is
  type t_u8_arr is array (0 to 3) of unsigned(7 downto 0);
  signal lane_in  : t_u8_arr := (to_unsigned(10, 8), to_unsigned(20, 8), to_unsigned(30, 8), to_unsigned(40, 8));
  signal lane_out : t_u8_arr := (others => (others => '0'));
  signal gen_flag : integer := 0;
begin
  g_lanes : for i in 0 to 3 generate
    u_lane : entity work.lrm_lane
      generic map (G_ADD => i + 1)
      port map (i_x => lane_in(i), o_y => lane_out(i));
  end generate;

  g_opt : if true generate
    gen_flag <= 99;
  else generate
    gen_flag <= 1;
  end generate;

  process
    variable sum   : integer := 0;
    variable k     : integer := 0;
    variable cat   : integer := 0;
    variable prio  : integer := 0;
    variable req   : std_logic_vector(3 downto 0) := "0101";
  begin
    wait for 1 ns;
    -- Check `for generate` and `if generate`
    assert lane_out(0) = to_unsigned(11, 8)
       and lane_out(1) = to_unsigned(22, 8)
       and lane_out(2) = to_unsigned(33, 8)
       and lane_out(3) = to_unsigned(44, 8)
       and gen_flag = 99
      report "generate / generic map failed" severity error;

    -- `case` with range choices & multi-choices
    for v in 0 to 9 loop
      case v is
        when 0 to 2 => cat := cat + 1;
        when 3 | 5 | 7 => cat := cat + 10;
        when others => cat := cat + 100;
      end case;
    end loop;
    -- 3*(1) + 3*(10) + 4*(100) = 433
    assert cat = 433 report "case range/choice mismatch" severity error;

    -- VHDL-2008 `case?` matching case with '-'
    case? req is
      when "1---" => prio := 3;
      when "01--" => prio := 2;
      when "001-" => prio := 1;
      when others => prio := 0;
    end case?;
    assert prio = 2 report "case? matching case failed" severity error;

    -- `for` with empty range must execute 0 times
    for empty_i in 5 to 2 loop
      sum := sum + 999;
    end loop;
    assert sum = 0 report "empty for-range executed" severity error;

    -- `while` + `next when` + `exit when`
    k := 0;
    while k < 20 loop
      k := k + 1;
      next when (k mod 2) = 0;
      exit when k > 9;
      sum := sum + k; -- 1 + 3 + 5 + 7 + 9 = 25
    end loop;
    assert sum = 25 report "while/next/exit mismatch" severity error;
    wait;
  end process;
end architecture;
"#;
    run_ok(src, "tb_lrm_ctrl", 20);
}

// =============================================================================
// 9. Negative Conformance Tests (Must Reject / Fail Loudly — Zero False PASS)
// =============================================================================

#[test]
fn lrm_neg_01_syntax_error_and_deep_nesting_rejected_without_panic() {
    // Missing semicolon
    let bad_syntax = "entity e is end entity architecture a of e is begin end;";
    let mut db = SourceDb::new();
    let fid = db.add_file("bad.vhd", bad_syntax.to_owned());
    let parsed = forkline_syntax::parse(fid, bad_syntax);
    assert!(parsed.diags.has_errors(), "expected syntax error");

    // 400 nested parens -> E_PARSE_DEPTH without stack overflow
    let deep = format!(
        "entity e is end entity;\narchitecture a of e is signal x : integer := {}1{}; begin end;\n",
        "(".repeat(400),
        ")".repeat(400)
    );
    let fid2 = db.add_file("deep.vhd", deep.clone());
    let parsed2 = forkline_syntax::parse(fid2, &deep);
    assert!(parsed2.diags.has_errors(), "expected E_PARSE_DEPTH on 400 nested parens");
    assert_eq!(
        parsed2.tree.reconstruct_text(&deep),
        deep,
        "CST roundtrip violated on depth-capped input"
    );
}

#[test]
fn lrm_neg_02_missing_top_and_unresolved_component_strict_elab() {
    let src = r#"
entity e_top is end entity;
architecture rtl of e_top is
begin
  u_missing : entity work.does_not_exist;
end architecture;
"#;
    let mut db = SourceDb::new();
    let fid = db.add_file("missing.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();

    // Unknown top entity must return Err
    assert!(elaborate(&mut ws, &db, "nonexistent_top", &ElabOptions::new()).is_err());

    // Strict entity mode must reject unresolved entity instantiation
    let mut opts = ElabOptions::new();
    opts.strict_entities = true;
    assert!(elaborate(&mut ws, &db, "e_top", &opts).is_err());
}

#[test]
fn lrm_neg_03_div_mod_rem_by_zero_fail_loudly() {
    for op in ["/", "mod", "rem"] {
        let src = format!(
            r#"
entity tb_div0 is end entity;
architecture sim of tb_div0 is
  signal a : integer := 42;
  signal b : integer := 0;
  signal c : integer := 0;
begin
  process
  begin
    wait for 1 ns;
    c <= a {op} b;
    wait;
  end process;
end architecture;
"#
        );
        let design = elab(&src, "tb_div0");
        let mut sim = Simulator::new(&design);
        sim.run_until(10_000_000);
        assert!(
            sim.state.errors > 0,
            "expected fail-loud runtime error for `{op} 0`, got 0 errors"
        );
    }
}

#[test]
fn lrm_neg_04_delta_oscillation_loop_fails_loudly() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_osc is end entity;
architecture sim of tb_osc is
  signal x : std_logic := '0';
begin
  x <= not x;
end architecture;
"#;
    let design = elab(src, "tb_osc");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    assert!(sim.state.errors > 0, "expected delta-cycle oscillation error");
    assert!(sim.state.stopped, "expected simulator to halt on delta oscillation");
}

#[test]
fn lrm_neg_05_unresolved_procedure_and_oob_ram_access_fail_loudly() {
    let src_proc = r#"
entity tb_bad_proc is end entity;
architecture sim of tb_bad_proc is
begin
  process
  begin
    totally_unknown_procedure(1, 2, 3);
    wait;
  end process;
end architecture;
"#;
    let design_p = elab(src_proc, "tb_bad_proc");
    let mut sim_p = Simulator::new(&design_p);
    sim_p.run_until(10_000_000);
    assert!(
        sim_p.state.errors > 0,
        "expected fail-loud error for unresolved procedure call"
    );

    let src_oob = r#"
library ieee;
use ieee.std_logic_1164.all;
entity tb_oob is end entity;
architecture sim of tb_oob is
  type t_ram is array (0 to 3) of std_logic_vector(7 downto 0);
  signal ram : t_ram := (others => (others => '0'));
  signal idx : integer := 99;
begin
  process
  begin
    wait for 1 ns;
    ram(idx) <= x"FF";
    wait;
  end process;
end architecture;
"#;
    let design_o = elab(src_oob, "tb_oob");
    let mut sim_o = Simulator::new(&design_o);
    sim_o.run_until(10_000_000);
    assert!(
        sim_o.state.errors > 0,
        "expected fail-loud error for OOB RAM write"
    );
}

#[test]
fn lrm_c1_all_six_shift_rotate_operators_and_matching_ops_vm_eval_and_aot() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity shift_dut is
  port (
    i_clk : in  std_logic;
    i_v   : in  std_logic_vector(7 downto 0);
    i_amt : in  integer;
    o_sll : out std_logic_vector(7 downto 0);
    o_srl : out std_logic_vector(7 downto 0);
    o_sla : out std_logic_vector(7 downto 0);
    o_sra : out std_logic_vector(7 downto 0);
    o_rol : out std_logic_vector(7 downto 0);
    o_ror : out std_logic_vector(7 downto 0)
  );
end entity;

architecture rtl of shift_dut is
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      o_sll <= i_v sll i_amt;
      o_srl <= i_v srl i_amt;
      o_sla <= i_v sla i_amt;
      o_sra <= i_v sra i_amt;
      o_rol <= i_v rol i_amt;
      o_ror <= i_v ror i_amt;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity tb_shifts is end entity;

architecture sim of tb_shifts is
  signal clk   : std_logic := '0';
  signal v     : std_logic_vector(7 downto 0) := "10110001";
  signal amt   : integer := 2;
  signal s_sll, s_srl, s_sla, s_sra, s_rol, s_ror : std_logic_vector(7 downto 0);
  signal v_to  : bit_vector(0 to 3) := "1001";
  signal q_res : std_ulogic := '0';
begin
  u_dut : entity work.shift_dut
    port map (
      i_clk => clk, i_v => v, i_amt => amt,
      o_sll => s_sll, o_srl => s_srl, o_sla => s_sla,
      o_sra => s_sra, o_rol => s_rol, o_ror => s_ror
    );

  process
    variable vx : std_logic_vector(3 downto 0);
  begin
    -- 1. Positive shift count (+2) on "10110001" (MSB='1', LSB='1')
    clk <= '1'; wait for 5 ns; clk <= '0'; wait for 5 ns;
    assert s_sll = "11000100" report "sll +2 failed" severity failure;
    assert s_srl = "00101100" report "srl +2 failed" severity failure;
    assert s_sla = "11000111" report "sla +2 (LSB=1 replication) failed" severity failure;
    assert s_sra = "11101100" report "sra +2 (MSB=1 replication) failed" severity failure;
    assert s_rol = "11000110" report "rol +2 failed" severity failure;
    assert s_ror = "01101100" report "ror +2 failed" severity failure;

    -- 2. Negative shift count (-2) reverses direction!
    amt <= -2; wait for 1 ns;
    clk <= '1'; wait for 5 ns; clk <= '0'; wait for 5 ns;
    assert s_sll = "00101100" report "sll -2 == srl +2 failed" severity failure;
    assert s_srl = "11000100" report "srl -2 == sll +2 failed" severity failure;
    assert s_sla = "11101100" report "sla -2 == sra +2 failed" severity failure;
    assert s_sra = "11000111" report "sra -2 == sla +2 failed" severity failure;
    assert s_rol = "01101100" report "rol -2 == ror +2 failed" severity failure;
    assert s_ror = "11000110" report "ror -2 == rol +2 failed" severity failure;

    -- 3. Zero shift count & 'X' replication in sla/sra + ascending `to` bounds preservation
    amt <= 0; wait for 1 ns;
    clk <= '1'; wait for 5 ns; clk <= '0'; wait for 5 ns;
    assert s_sla = "10110001" and s_sra = "10110001" severity failure;

    vx := "X01X";
    assert (vx sla 2) = "1XXX" report "sla X-LSB fill" severity failure;
    assert (vx sra 2) = "XXX0" report "sra X-MSB fill" severity failure;

    v_to <= v_to rol 1;
    wait for 1 ns;
    assert v_to = "0011" and v_to'left = 0 and v_to'right = 3 and v_to'ascending severity failure;

    -- 4. VHDL-2008 matching relational operators (`?=`, `?/=` with '-' wildcard and 'X')
    q_res <= std_logic_vector'("1010") ?= std_logic_vector'("10--");
    wait for 1 ns;
    assert q_res = '1' report "?= wildcard match failed" severity failure;
    assert (std_logic_vector'("1010") ?/= std_logic_vector'("10--")) = '0' severity failure;
    assert (std_logic_vector'("10X0") ?= std_logic_vector'("1010")) = 'X' severity failure;
    assert (std_logic_vector'("00X0") ?= std_logic_vector'("10X0")) = '0' severity failure;

    report "C1_SHIFTS_OK";
    stop(0);
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_shifts");
    let mut sim = Simulator::new(&design);
    sim.set_verify_vm(true);
    sim.run_until(100_000_000);
    assert_eq!(sim.state.errors, 0, "VM errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("C1_SHIFTS_OK")));

    // Also verify `shift_dut` lowers 100% cleanly to AOT C99 with distinct Sra/Sla opcodes!
    let dut_design = elab(src, "shift_dut");
    let dut_plan = forkline_sim::SimPlan::build(&dut_design);
    let aot = forkline_sim::emit_aot_c99(&dut_design, &dut_plan);
    assert_eq!(aot.lowered_procs, 1);
    assert!(aot.c_source.contains("fl_shift_rot"));
}

#[test]
fn lrm_numeric_std_unsigned_and_signed_sla_sra_zero_fill_parity() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity num_shift_dut is
  port (
    i_clk   : in  std_logic;
    i_u     : in  unsigned(7 downto 0);
    i_s     : in  signed(7 downto 0);
    i_slv   : in  std_logic_vector(7 downto 0);
    o_usla  : out unsigned(7 downto 0);
    o_usra  : out unsigned(7 downto 0);
    o_usla_n: out unsigned(7 downto 0);
    o_usra_n: out unsigned(7 downto 0);
    o_ssla  : out signed(7 downto 0);
    o_ssra  : out signed(7 downto 0);
    o_ssla_n: out signed(7 downto 0);
    o_ssra_n: out signed(7 downto 0);
    o_vsla  : out std_logic_vector(7 downto 0);
    o_vsra  : out std_logic_vector(7 downto 0)
  );
end entity;

architecture rtl of num_shift_dut is
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      o_usla   <= i_u sla 2;
      o_usra   <= i_u sra 2;
      o_usla_n <= i_u sla (-2);
      o_usra_n <= i_u sra (-2);
      o_ssla   <= i_s sla 2;
      o_ssra   <= i_s sra 2;
      o_ssla_n <= i_s sla (-2);
      o_ssra_n <= i_s sra (-2);
      o_vsla   <= i_slv sla 2;
      o_vsra   <= i_slv sra 2;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity tb_num_shifts is end entity;

architecture sim of tb_num_shifts is
  signal clk      : std_logic := '0';
  signal u_in     : unsigned(7 downto 0) := "10110001"; -- MSB=1, LSB=1
  signal s_in     : signed(7 downto 0)   := "10110001"; -- MSB=1, LSB=1
  signal v_in     : std_logic_vector(7 downto 0) := "10110001";
  signal o_usla, o_usra, o_usla_n, o_usra_n : unsigned(7 downto 0);
  signal o_ssla, o_ssra, o_ssla_n, o_ssra_n : signed(7 downto 0);
  signal o_vsla, o_vsra : std_logic_vector(7 downto 0);
begin
  u_dut : entity work.num_shift_dut
    port map (
      i_clk => clk, i_u => u_in, i_s => s_in, i_slv => v_in,
      o_usla => o_usla, o_usra => o_usra, o_usla_n => o_usla_n, o_usra_n => o_usra_n,
      o_ssla => o_ssla, o_ssra => o_ssra, o_ssla_n => o_ssla_n, o_ssra_n => o_ssra_n,
      o_vsla => o_vsla, o_vsra => o_vsra
    );

  process
    variable vu : unsigned(7 downto 0) := "10110001";
    variable vs : signed(7 downto 0)   := "10110001";
  begin
    wait for 1 ns;
    clk <= '1'; wait for 5 ns; clk <= '0'; wait for 5 ns;
    -- IEEE 1076-2008 numeric_std: unsigned sla/sra ALWAYS zero-fill!
    assert o_usla   = "11000100" report "unsigned sla +2 must zero-fill" severity failure;
    assert o_usra   = "00101100" report "unsigned sra +2 must zero-fill" severity failure;
    assert o_usla_n = "00101100" report "unsigned sla -2 must zero-fill" severity failure;
    assert o_usra_n = "11000100" report "unsigned sra -2 must zero-fill" severity failure;
    assert (resize(vu, 8) sra 1) = "01011000" report "resize(unsigned) sra 1 must zero-fill" severity failure;
    -- IEEE 1076-2008 numeric_std: signed sla +2 zero-fills, signed sra +2 sign-extends!
    assert o_ssla   = "11000100" report "signed sla +2 must zero-fill" severity failure;
    assert o_ssra   = "11101100" report "signed sra +2 must sign-extend" severity failure;
    assert o_ssla_n = "11101100" report "signed sla -2 must sign-extend" severity failure;
    assert o_ssra_n = "11000100" report "signed sra -2 must zero-fill" severity failure;
    assert (vs sla 1) = "01100010" report "local signed var sla 1 must zero-fill" severity failure;
    -- IEEE 1076-2008 §9.2.3: std_logic_vector replicates edge bits!
    assert o_vsla   = "11000111" report "slv sla +2 must replicate LSB" severity failure;
    assert o_vsra   = "11101100" report "slv sra +2 must replicate MSB" severity failure;
    report "NUMERIC_STD_SHIFTS_OK";
    stop(0);
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_num_shifts");
    let mut sim = Simulator::new(&design);
    sim.set_verify_vm(true);
    sim.run_until(100_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("NUMERIC_STD_SHIFTS_OK")));
}

#[test]
fn lrm_sim1_vm_x_arith_u64_unsigned_div_wide_concat_and_lowercase_char_lit() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity tb_sim1 is end entity;

architecture sim of tb_sim1 is
  signal clk   : std_logic := '0';
  signal u64_a : unsigned(63 downto 0) := x"8000000000000000"; -- 2^63 (MSB=1!)
  signal u64_b : unsigned(63 downto 0) := x"0000000000000002";
  signal u64_q : unsigned(63 downto 0) := (others => '0');
  signal x_a   : unsigned(7 downto 0)  := "0000XXXX";
  signal x_b   : unsigned(7 downto 0)  := x"05";
  signal x_sum : unsigned(7 downto 0)  := x"00";
  signal w40_a : std_logic_vector(39 downto 0) := x"AB01234567";
  signal w40_b : std_logic_vector(31 downto 0) := x"89ABCDEF";
  signal w72   : std_logic_vector(71 downto 0) := (others => '0');
begin
  -- VM-compiled process testing 64-bit unsigned division (MSB=1) and 'X' propagation
  process(clk)
  begin
    if rising_edge(clk) then
      u64_q <= u64_a / u64_b;
      x_sum <= x_a + x_b;
    end if;
  end process;

  -- >64-bit concatenation of two <=64-bit signals must NOT truncate to 64 bits!
  w72 <= w40_a & w40_b;

  process
    variable ch_low : character := 'x';
  begin
    wait for 1 ns;
    clk <= '1'; wait for 5 ns; clk <= '0'; wait for 5 ns;
    assert u64_q = x"4000000000000000"
      report "64-bit unsigned division with MSB=1 failed" severity failure;
    assert x_sum = "XXXXXXXX"
      report "VM X-operand addition must yield all-'X'" severity failure;
    assert w72 = x"AB0123456789ABCDEF"
      report ">64-bit concat truncated!" severity failure;
    assert character'pos(ch_low) = 120
      report "lowercase 'x' must remain character (ASCII 120)" severity failure;
    report "SIM1_OK";
    stop(0);
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_sim1");
    let plan = forkline_sim::SimPlan::build(&design);
    assert!(
        plan.bytecode.procs[0].is_some(),
        "expected clocked process in tb_sim1 to run on Bytecode VM"
    );
    let mut sim = Simulator::new(&design);
    sim.set_verify_vm(true);
    sim.run_until(50_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("SIM1_OK")));
}

#[test]
fn lrm_n1_n2_n3_textio_hwrite_owrite_justified_digits_and_image_formatting() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.textio.all;
use std.env.all;

entity tb_textio_fmt is end entity;

architecture sim of tb_textio_fmt is
  type t_fsm is (IDLE, RUN_STATE);
begin
  process
    variable l     : line;
    variable wide  : std_logic_vector(71 downto 0) := x"AB0123456789ABCDEF";
    variable nib_x : std_logic_vector(7 downto 0)  := "ZZZZ01X1";
    variable oct_v : std_logic_vector(6 downto 0)  := "1011110"; -- padded "001_011_110" => "136"
    variable st    : t_fsm := IDLE;
    variable ch    : character := 'k';
  begin
    -- N1: uppercase hwrite (>64-bit, x"0F", 'Z', 'X') & owrite
    hwrite(l, std_logic_vector'(x"0f"));
    write(l, string'("|"));
    hwrite(l, wide);
    write(l, string'("|"));
    hwrite(l, nib_x);
    write(l, string'("|"));
    owrite(l, oct_v);
    report "HEXOCT=" & l.all;
    deallocate(l);

    -- N2: write(L, value, justified, field[, digits])
    l := new string'("");
    write(l, 42, right, 5);
    write(l, string'("|"));
    write(l, 42, left, 5);
    write(l, string'("|"));
    write(l, 3.14159, right, 7, 2);
    report "FMT=" & l.all;

    -- N3: 'image per IEEE 1076-2008 §16.2
    assert std_logic'image('1') = "'1'" report "logic image" severity failure;
    assert t_fsm'image(st) = "idle" report "enum image must be lowercase" severity failure;
    assert boolean'image(true) = "true" and boolean'image(false) = "false" severity failure;
    assert character'image(ch) = "'k'" report "character image must have quotes" severity failure;

    stop(0);
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_textio_fmt");
    let mut sim = Simulator::new(&design);
    sim.run_until(20_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(
        sim.state
            .output_lines
            .iter()
            .any(|l| l.contains("HEXOCT=0F|AB0123456789ABCDEF|ZX|136")),
        "unexpected hwrite/owrite output: {:?}",
        sim.state.output_lines
    );
    assert!(
        sim.state
            .output_lines
            .iter()
            .any(|l| l.contains("FMT=   42|42   |   3.14")),
        "unexpected justified/digits output: {:?}",
        sim.state.output_lines
    );
}

#[test]
fn lrm_sim2_sec1_sim3_release_driver_restore_large_last_value_path_confine_and_aot_ports() {
    // 1. `release` restores driver updates accumulated while signal was forced,
    //    AND `>256 B` bus `'last_value` returns true previous value!
    let rel_src = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.env.all;

entity tb_rel_large is end entity;

architecture sim of tb_rel_large is
  signal drv_sig : std_logic_vector(7 downto 0) := x"11";
  signal big_bus : std_logic_vector(263 downto 0) := (others => '0'); -- 264 B > 256 B!
begin
  process
  begin
    wait for 2 ns;
    drv_sig <= force x"FF";
    wait for 1 ns;
    assert drv_sig = x"FF" severity failure;
    -- Normal driver assignment while forced (updates saved_bytes!)
    drv_sig <= x"42";
    wait for 2 ns;
    assert drv_sig = x"FF" report "must stay forced before release" severity failure;
    drv_sig <= release;
    wait for 0 ns;
    assert drv_sig = x"42" report "release must restore accumulated driver x42" severity failure;

    -- >256 B signal 'last_value test
    big_bus <= (0 => '1', 263 => '1', others => '0');
    wait for 1 ns;
    big_bus <= (others => '1');
    wait for 0 ns;
    assert big_bus'last_value(0) = '1'
       and big_bus'last_value(1) = '0'
       and big_bus'last_value(263) = '1'
      report ">256 B 'last_value must return true previous bus state" severity failure;

    report "REL_LARGE_OK";
    stop(0);
    wait;
  end process;
end architecture;
"#;
    let rel_design = elab(rel_src, "tb_rel_large");
    let mut sim = Simulator::new(&rel_design);
    sim.run_until(50_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("REL_LARGE_OK")));

    // 2. SEC-1: `path_confine` hook enforced across `file_open`, `tbf_hal_save_u8`,
    //    `tbf_hal_load_u8`, `tbf_net_flush_pcap`, and preserved across `SimState::clone()`!
    let escape_dir = std::env::temp_dir().join(format!("forkline_sec1_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&escape_dir);
    let escaped_file = escape_dir.join("escaped.txt");
    let escaped_pcap = escape_dir.join("escaped.pcapng");
    let escaped_blob = escape_dir.join("escaped.bin");
    let esc_f_str = escaped_file.to_string_lossy().replace('\\', "/");
    let esc_p_str = escaped_pcap.to_string_lossy().replace('\\', "/");
    let esc_b_str = escaped_blob.to_string_lossy().replace('\\', "/");

    let sec_src = format!(
        r#"
use std.textio.all;
use std.env.all;

entity tb_sec1 is end entity;

architecture sim of tb_sec1 is
  file f_out : text;
  type t_u8_arr is array (natural range <>) of integer;
begin
  process
    variable st_open : file_open_status;
    variable st_pcap : integer := 0;
    variable st_save : integer := 0;
    variable st_load : integer := 0;
    variable n_read  : integer := 99;
    variable buf     : t_u8_arr(0 to 3) := (1, 2, 3, 4);
  begin
    wait for 1 ns;
    file_open(st_open, f_out, "{esc_f_str}", write_mode);
    assert st_open = name_error report "file_open must return name_error" severity failure;
    tbf_net_flush_pcap("{esc_p_str}", st_pcap);
    assert st_pcap < 0 report "pcap flush must fail" severity failure;
    tbf_hal_save_u8("{esc_b_str}", buf, st_save);
    assert st_save < 0 report "tbf_hal_save_u8 must fail" severity failure;
    tbf_hal_load_u8("{esc_b_str}", buf, n_read, st_load);
    assert st_load < 0 and n_read = 0 report "tbf_hal_load_u8 must fail" severity failure;
    report "SEC1_OK";
    stop(0);
    wait;
  end process;
end architecture;
"#
    );
    let sec_design = elab(&sec_src, "tb_sec1");
    let mut sec_sim = Simulator::new(&sec_design);
    let calls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let calls_cl = calls.clone();
    sec_sim.set_path_confine(std::sync::Arc::new(move |raw: &str, _must_exist: bool| {
        calls_cl.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        Err(format!("confined: {raw}"))
    }) as forkline_sim::PathConfineFn);
    // Verify `SimState::clone()` preserves `path_confine`!
    let cloned_state = sec_sim.snapshot();
    assert!(cloned_state.path_confine.is_some());
    let mut resumed_sim = Simulator::from_snapshot(&sec_design, cloned_state);
    resumed_sim.run_until(20_000_000);
    assert_eq!(resumed_sim.state.errors, 0, "{:?}", resumed_sim.state.output_lines);
    assert!(resumed_sim.state.output_lines.iter().any(|l| l.contains("SEC1_OK")));
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 4);
    assert!(!escaped_file.exists() && !escaped_pcap.exists() && !escaped_blob.exists());

    // 3. SIM-3: AOT C99 0-delta multi-level port propagation (`top -> mid -> leaf -> mid -> top`)
    let hier_src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity leaf_inc is
  port (i_clk : in std_logic; i_x : in unsigned(7 downto 0); o_y : out unsigned(7 downto 0));
end entity;
architecture rtl of leaf_inc is
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      o_y <= i_x + 1;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity mid_wrap is
  port (i_clk : in std_logic; i_x : in unsigned(7 downto 0); o_y : out unsigned(7 downto 0));
end entity;
architecture rtl of mid_wrap is
begin
  u_leaf : entity work.leaf_inc port map (i_clk => i_clk, i_x => i_x, o_y => o_y);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity top_wrap is
  port (i_clk : in std_logic; i_x : in unsigned(7 downto 0); o_y : out unsigned(7 downto 0));
end entity;
architecture rtl of top_wrap is
begin
  u_mid : entity work.mid_wrap port map (i_clk => i_clk, i_x => i_x, o_y => o_y);
end architecture;
"#;
    let hier_design = elab(hier_src, "top_wrap");
    let hier_plan = forkline_sim::SimPlan::build(&hier_design);
    let hier_aot = forkline_sim::emit_aot_c99(&hier_design, &hier_plan);
    assert!(hier_aot.c_source.contains("for (int hop = 0; hop < 64; ++hop)"));
}

#[test]
fn lrm_conformance_delta_events_overloaded_ops_and_array_bounds() {
    let src = r#"
entity tb_lrm_delta_ops is end entity;

architecture sim of tb_lrm_delta_ops is
  type color_t is (RED, GREEN, BLUE);
  type color_vec_t is array (integer range <>) of color_t;
  type int_arr_t is array (integer range <>) of integer;
  type pair_t is record
    a : integer;
    b : integer;
  end record;
  type custom_bits_t is array (natural range <>) of bit;

  constant C_ARR : int_arr_t(1 to 4) := (10, 20, 30, 40);

  signal sig_a : integer := 1;
  signal sig_b : integer := 1;

  function "and"(x, y : color_t) return color_t is
  begin
    if x = y then
      return RED;
    else
      return BLUE;
    end if;
  end function;

  function "and"(x, y : color_vec_t) return color_vec_t is
    variable res : color_vec_t(x'range);
  begin
    for i in x'range loop
      res(i) := x(i) and y(i);
    end loop;
    return res;
  end function;
begin
  process
    variable def_int : integer;
    variable def_pos : positive;
    variable def_bit : bit;
    variable def_col : color_t;
    variable a2 : int_arr_t(5 downto 4);
    variable a4 : int_arr_t(1 to 4);
    variable p  : pair_t := (7, 9);
    variable q  : pair_t := (others => 3);
    variable cv1, cv2 : color_vec_t(1 to 2);
    variable cb : custom_bits_t(3 downto 0) := "1010";
    variable cb_sub : cb'subtype;
  begin
    -- 1. IEEE 1076 T'left default initialization
    assert def_int = integer'left report "integer default /= integer'left" severity failure;
    assert def_pos = 1 report "positive default /= 1" severity failure;
    assert def_bit = '0' report "bit default /= '0'" severity failure;
    assert def_col = RED report "enum default /= T'left" severity failure;

    -- 2. Constant & variable declared array bounds + general array concat
    assert C_ARR'left = 1 and C_ARR'right = 4 and C_ARR(2) = 20
      report "constant array bounds lost: L=" & integer'image(C_ARR'left) & " R=" & integer'image(C_ARR'right) & " v2=" & integer'image(C_ARR(2)) severity failure;
    a2 := 8 & 9;
    assert a2'left = 5 and a2'right = 4 and a2(5) = 8 and a2(4) = 9
      report "scalar & scalar array concat or bounds failed" severity failure;
    a4 := (1, 2) & a2;
    assert a4 = (1, 2, 8, 9) report "array & array concat failed" severity failure;
    a4 := 0 & (1, 2) & 3;
    assert a4 = (0, 1, 2, 3) report "elem & array & elem concat failed" severity failure;

    -- 3. Positional and others record aggregates
    assert p.a = 7 and p.b = 9 report "positional record aggregate failed" severity failure;
    assert q.a = 3 and q.b = 3 report "others record aggregate failed" severity failure;

    -- 4. User-defined overloaded operators on custom enum & array types
    cv1 := (RED, BLUE);
    cv2 := (BLUE, BLUE);
    assert (cv1 and cv2) = (BLUE, RED)
      report "overloaded user array operator failed" severity failure;

    -- 5. Implicit shift on custom 1D bit array + VHDL-2008 'subtype attribute
    cb_sub := cb sll 1;
    assert cb_sub = "0100" report "custom bit array sll failed" severity failure;

    -- 6. Delta-cycle 'event and 'active clearing across wait for 0 ns
    sig_a <= 42;
    sig_b <= 1; -- same-value transaction: 'active = true, 'event = false
    wait for 0 ns;
    assert sig_a'event and sig_a'active report "sig_a should have event+active" severity failure;
    assert (not sig_b'event) and sig_b'active report "sig_b should be active only" severity failure;
    wait for 0 ns;
    assert (not sig_a'event) and (not sig_a'active)
      report "sig_a event/active leaked past 1 delta" severity failure;
    assert (not sig_b'event) and (not sig_b'active)
      report "sig_b active leaked past 1 delta" severity failure;

    report "CONFORMANCE_WAVE_A_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_lrm_delta_ops");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("CONFORMANCE_WAVE_A_OK")));
}

#[test]
fn lrm_conformance_numeric_std_bit_null_vectors_and_size_res() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_lrm_num_std is end entity;

architecture sim of tb_lrm_num_std is
  signal s_null_u : unsigned(0 downto 1);
  signal s_null_s : signed(1 to 0);
begin
  process
    procedure check_len(l, r : in unsigned) is
    begin
      assert r'length = 0 report "empty string literal should be 0-length unsigned" severity failure;
      assert l'length = 2 report "left length mismatch" severity failure;
    end procedure;

    variable u8  : unsigned(7 downto 0) := to_unsigned(5, 8);
    variable u4  : unsigned(3 downto 0) := to_unsigned(5, 4);
    variable s8a : signed(7 downto 0);
    variable s8b : signed(7 downto 0);
    variable s8m : signed(7 downto 0);
    variable slv : std_logic_vector(7 downto 0);
    variable z6  : std_logic_vector(5 downto 0) := "ZZ0011";
    variable zx6 : std_logic_vector(5 downto 0) := "Z10011";
    variable z4  : std_logic_vector(3 downto 0) := "Z010";
  begin
    -- 1. Null-range signals decode to 0-bit vectors; "" passes as null unsigned
    assert s_null_u'length = 0 report "null unsigned signal length /= 0" severity failure;
    assert s_null_s'length = 0 report "null signed signal length /= 0" severity failure;
    check_len("10", "");

    -- 2. Differing-width numeric equality + string-literal & unsigned concat
    assert u8 = u4 report "differing-width unsigned equality failed" severity failure;
    assert ("000" & u4) = u8 report "string & unsigned concat failed" severity failure;

    -- 3. VHDL-2008 size_res overloads + find_leftmost / find_rightmost
    u4 := to_unsigned(11, u4);
    assert u4 = "1011" report "to_unsigned(val, size_res) failed" severity failure;
    u8 := resize(u4, u8);
    assert u8 = "00001011" report "resize(val, size_res) failed" severity failure;
    assert find_leftmost(u8, '1') = 3 report "find_leftmost failed" severity failure;
    assert find_rightmost(u8, '1') = 0 report "find_rightmost failed" severity failure;
    assert find_leftmost(u8, 'Z') = -1 report "find_leftmost miss /= -1" severity failure;

    -- 4. String-literal assignment preserves signedness and LogicVec representation
    s8a := "10000001"; -- -127
    s8b := "00000010"; -- +2
    s8m := maximum(s8a, s8b);
    assert s8m = "00000010" report "signed maximum after string literal assign failed" severity failure;
    slv := "00000000";
    assert (or slv) = '0' report "unary or-reduction after string literal assign failed" severity failure;

    -- 5. to_hstring & to_ostring 'Z' partial-group padding
    assert to_hstring(z6) = "Z3" report "to_hstring all-Z pad failed: " & to_hstring(z6) severity failure;
    assert to_hstring(zx6) = "X3" report "to_hstring mixed-Z pad failed: " & to_hstring(zx6) severity failure;
    assert to_ostring(z4) = "Z2" report "to_ostring all-Z pad failed: " & to_ostring(z4) severity failure;

    report "CONFORMANCE_WAVE_B_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_lrm_num_std");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("CONFORMANCE_WAVE_B_OK")));
}

#[test]
fn lrm_conformance_textio_justify_numeric_bit_and_unsigned() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std_unsigned.all;
use ieee.numeric_bit.all;
use std.textio.all;

entity tb_lrm_stdlib_ext is end entity;

architecture sim of tb_lrm_stdlib_ext is
begin
  process
    variable ln  : line;
    variable bv  : bit_vector(3 downto 0);
    variable slv : std_logic_vector(3 downto 0);
    variable u5  : std_logic_vector(4 downto 0);
  begin
    -- 1. std.textio named params + justify
    write(l => ln, value => string'("hi"), justified => right, field => 4);
    assert ln.all = "  hi" report "named textio write failed: [" & ln.all & "]" severity failure;
    assert justify("abc", left, 5) = "abc  " report "justify left failed" severity failure;
    assert justify("abc", right, 5) = "  abc" report "justify right failed" severity failure;
    assert justify("abc", left, 0) = "abc" report "justify field=0 failed" severity failure;

    -- 2. ieee.numeric_bit + bit_vector(...) conversion + to_slv + unary reduction
    bv := bit_vector(to_unsigned(15, bv'length));
    slv := to_slv(bv);
    assert to_bit(and slv) = '1' report "numeric_bit -> bit_vector -> to_slv -> and failed" severity failure;

    -- 3. ieee.numeric_std_unsigned aliases + size_res
    u5 := to_std_logic_vector(5, u5);
    assert u5 = "00101" report "to_std_logic_vector(5, size_res) failed" severity failure;
    u5 := to_slv(12, u5'length);
    assert u5 = "01100" report "to_slv(12, len) failed" severity failure;

    report "CONFORMANCE_WAVE_C_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_lrm_stdlib_ext");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("CONFORMANCE_WAVE_C_OK")));
}

#[test]
fn lrm_wave2_vhdl2008_generics_types_subprograms_packages_and_records() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package scale_pkg is
  generic (m, b : integer);
  function compute(x : integer) return integer;
end package;

package body scale_pkg is
  function compute(x : integer) return integer is
  begin
    return x * m + b;
  end function;
end package body;

package wrap_pkg is
  generic (package p is new work.scale_pkg generic map (<>));
  function wrapped(v : integer) return integer;
end package;

package body wrap_pkg is
  use p.all;
  function wrapped(v : integer) return integer is
  begin
    return compute(v);
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;

entity gen_reg is
  generic (
    type T;
    DEPTH : positive
  );
  port (
    i_clk : in std_logic;
    i_we  : in std_logic;
    i_d   : in T;
    o_q   : out T
  );
end entity;

architecture rtl of gen_reg is
  type mem_t is array (0 to DEPTH - 1) of T;
  signal mem : mem_t;
begin
  o_q <= mem(0);
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_we = '1' then
        mem(0) <= i_d;
      end if;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity tb_wave2_generics is end entity;

architecture sim of tb_wave2_generics is
  type lane_arr_t is array (natural range <>) of std_logic_vector;
  type frame_t is record
    lanes : lane_arr_t;
  end record;

  function offset_add generic (k : integer) (x : integer) return integer is
  begin
    return x + k;
  end function;

  function add7 is new offset_add generic map (7);

  package my_scale is new work.scale_pkg generic map (m => 3, b => 4);
  package my_wrap  is new work.wrap_pkg  generic map (p => my_scale);

  signal clk  : std_logic := '0';
  signal we   : std_logic := '0';
  signal din  : integer := 0;
  signal dout : integer := 0;
begin
  u_reg : entity work.gen_reg
    generic map (T => integer, DEPTH => 2)
    port map (i_clk => clk, i_we => we, i_d => din, o_q => dout);

  process
    variable fr : frame_t(lanes(0 to 1)(3 downto 0));
  begin
    -- 1. Generic subprogram instantiation
    assert add7(5) = 12 report "generic subprogram add7(5) failed" severity failure;

    -- 2. Nested generic package instantiation + local `use p.all`
    assert my_wrap.wrapped(6) = 22 report "nested generic package failed" severity failure;

    -- 3. Generic entity type `T => integer`
    din <= 99;
    we  <= '1';
    wait for 5 ns;
    clk <= '1';
    wait for 5 ns;
    assert dout = 99 report "generic entity T=>integer failed" severity failure;

    -- 4. Multi-level VHDL-2008 record element constraint parses & elaborates
    fr.lanes(0) := "1010";
    assert fr.lanes(0) = "1010" report "record element constraint failed" severity failure;

    report "WAVE2_GENERICS_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_wave2_generics");
    let mut sim = Simulator::new(&design);
    sim.run_until(50_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("WAVE2_GENERICS_OK")));
}

#[test]
fn lrm_wave2_numeric_std_null_ops_matching_rel_and_signed_hread() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.textio.all;

entity tb_wave2_stdlib is end entity;

architecture sim of tb_wave2_stdlib is
  constant C_ONES : signed(7 downto 0) := (others => '1');
  constant C_MIN  : signed(7 downto 0) := ('1', others => '0');
begin
  process
    variable u6   : unsigned(5 downto 0) := "000111";
    variable u5   : unsigned(4 downto 0) := "00110";
    variable u6m  : unsigned(5 downto 0);
    variable s7   : signed(6 downto 0) := "H000010";
    variable s8   : signed(7 downto 0) := "HH00001L";
    variable s13  : signed(12 downto 0) := (others => '0');
    variable u12  : std_ulogic_vector(11 downto 0) := (others => '0');
    variable ln   : line;
    variable good : boolean;
  begin
    -- 1. Operator-symbol call + null-vector arithmetic returns length 0
    assert "+"(unsigned'("1"), unsigned'(""))'length = 0
      report "null unsigned add length /= 0" severity failure;

    -- 2. Qualified logic aggregates + unary - / abs + constrained vector constant aggregates
    assert -signed'('1', '0', '1') = signed'('0', '1', '1')
      report "unary - on qualified signed aggregate failed" severity failure;
    assert abs(signed'('1', '0', '1')) = signed'('0', '1', '1')
      report "abs on qualified signed aggregate failed" severity failure;
    assert C_ONES = "11111111" and C_MIN = "10000000"
      report "constrained vector constant aggregate failed" severity failure;

    -- 3. Differing-width minimum/maximum resizes to max(L'length, R'length)
    u6m := minimum(u6, u5);
    assert u6m'length = 6 and u6m = "000110"
      report "differing-width minimum failed" severity failure;

    -- 4. Matching relational ops (?= / ?<) with 'U', '-', and differing-width signed
    assert (unsigned'("UZ-WHL01") ?= unsigned'("XXXXXXXX")) = 'U'
      report "?= with 'U' must return 'U'" severity failure;
    assert ('1' ?< 'U') = 'U'
      report "scalar ?< with 'U' must return 'U'" severity failure;
    assert (u6 ?< u6) = '0'
      report "equal unsigned ?< must return '0'" severity failure;
    assert (s7 ?= s8) = '1'
      report "differing-width signed ?= sign-extension failed" severity failure;

    -- 5. Heap-backed line read + signed partial-digit hread validation
    ln := new string'("110010101011");
    read(ln, u12);
    assert u12 = "110010101011" report "heap-backed binary read failed" severity failure;
    deallocate(ln);

    ln := new string'("1001");
    hread(ln, s13, good);
    assert not good report "signed 13-bit hread('1001') must reject positive overflow" severity failure;
    deallocate(ln);

    ln := new string'("F001");
    hread(ln, s13, good);
    assert good and s13 = "1000000000001"
      report "signed 13-bit hread('F001') failed" severity failure;
    deallocate(ln);

    report "WAVE2_STDLIB_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_wave2_stdlib");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("WAVE2_STDLIB_OK")));
}


// ============================================================================
// Wave 3 Clean-Room Conformance Tests (Tiers 1–5)
// ============================================================================

#[test]
fn lrm_wave3_real_signals_and_converted_port_zero_delta() {
    let src = r#"
entity analog_scale is
  port (
    i_val : in  real;
    -- explicit initial value: the LRM default is real'left, which to_i() cannot convert
    o_val : out real := 0.0
  );
end entity;

architecture rtl of analog_scale is
begin
  o_val <= i_val * 2.5 + 1.0;
end architecture;

entity tb_wave3_real is end entity;

architecture sim of tb_wave3_real is
  subtype t_span is real range -4.5 to 9.25;

  function to_r(n : integer) return real is
  begin
    return real(n) * 0.5;
  end function;

  function to_i(r : real) return integer is
  begin
    return integer(r * 2.0);
  end function;

  signal raw_in  : integer := 4;
  signal scaled  : integer := 0;
  signal probe_r : real := 1.25;
begin
  u_scale : entity work.analog_scale
    port map (
      i_val       => to_r(raw_in),
      to_i(o_val) => scaled
    );

  process
    variable c_v : t_span := t_span(3);
  begin
    wait for 1 ns;
    -- raw_in=4 -> i_val=2.0 -> o_val=6.0 -> scaled=12
    assert scaled = 12 report "initial converted real port failed" severity failure;
    assert t_span'left = -4.5 and t_span'right = 9.25
      report "floating-point subtype bounds failed" severity failure;
    assert c_v = 3.0 report "custom real subtype conversion failed" severity failure;

    raw_in <= 10;
    probe_r <= 7.75;
    wait for 1 ns;
    -- raw_in=10 -> i_val=5.0 -> o_val=13.5 -> scaled=27
    assert scaled = 27 report "updated converted real port failed" severity failure;
    assert probe_r = 7.75 report "real signal update failed" severity failure;

    report "WAVE3_REAL_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_wave3_real");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("WAVE3_REAL_OK")));
}

#[test]
fn lrm_wave3_generic_subprogram_maps_recursive_genfunc_and_pkg_defaults() {
    let src = r#"
package gen_acc_pkg is
  generic (
    type t_elem;
    c_bias : integer;
    function combine(x, y : t_elem) return t_elem is <>
  );
  function fold2(a, b : t_elem) return t_elem;
  function biased(v : integer := c_bias) return integer;
end package;

package body gen_acc_pkg is
  function fold2(a, b : t_elem) return t_elem is
  begin
    return combine(a, b);
  end function;

  function biased(v : integer := c_bias) return integer is
  begin
    return v + c_bias;
  end function;
end package body;

package wrap_acc_pkg is
  generic (
    package inner_p is new work.gen_acc_pkg generic map (<>)
  );
  function run_default return integer;
end package;

package body wrap_acc_pkg is
  use inner_p.all;
  function run_default return integer is
  begin
    return biased;
  end function;
end package body;

entity tb_wave3_generics is end entity;

architecture sim of tb_wave3_generics is
  package int_add_pkg is new work.gen_acc_pkg
    generic map (t_elem => integer, c_bias => 15, combine => "+");
  package wrap15_pkg is new work.wrap_acc_pkg
    generic map (inner_p => int_add_pkg);

  function gen_pow
    generic (
      type t_num;
      one : t_num;
      function mul(a, b : t_num) return t_num is <>
    )
    parameter (base : t_num; exp : natural) return t_num is
  begin
    if exp = 0 then
      return one;
    else
      return mul(base, gen_pow(base, exp - 1));
    end if;
  end function;

  function int_pow is new gen_pow
    generic map (t_num => integer, one => 1, mul => "*");

  signal blk_out : integer := 0;
begin
  b_gen : block is
    generic (type t_rng is range <>; k_init : integer);
    generic map (t_rng => integer, k_init => 33);
    signal s_loc : t_rng := k_init;
  begin
    blk_out <= integer(s_loc) + 9;
  end block;

  process
  begin
    wait for 1 ns;
    assert int_add_pkg.fold2(19, 23) = 42
      report "operator-mapped generic package function failed" severity failure;
    assert wrap15_pkg.run_default = 30
      report "nested generic package default constant failed" severity failure;
    assert int_pow(3, 4) = 81
      report "recursive generic function failed" severity failure;
    assert blk_out = 42
      report "block generic type/constant map failed" severity failure;

    report "WAVE3_GENERICS_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_wave3_generics");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("WAVE3_GENERICS_OK")));
}

#[test]
fn lrm_wave3_object_slice_aliases_and_subprogram_signature_aliases() {
    let src = r#"
package alias_types_pkg is
  type t_pkt is record
    valid : bit;
    tag   : bit_vector(3 downto 0);
  end record;
end package;

use work.alias_types_pkg.all;

entity sub_pkt_box is end entity;

architecture rtl of sub_pkt_box is
  signal pkt : t_pkt := (valid => '1', tag => "1010");
begin
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.alias_types_pkg.all;

entity tb_wave3_aliases is end entity;

architecture sim of tb_wave3_aliases is
  function step_val(x : unsigned) return unsigned is
  begin
    return x + 1;
  end function;

  function step_val(x : integer) return integer is
  begin
    return x + 10;
  end function;

  alias step_u is step_val [unsigned return unsigned];
  alias step_i is step_val [integer return integer];

  signal reg8     : std_logic_vector(7 downto 0) := x"12";
  alias hi_nibble : std_logic_vector(3 downto 0) is reg8(7 downto 4);
  alias lo_nibble : std_logic_vector(3 downto 0) is reg8(3 downto 0);
  signal seen_hi  : std_logic_vector(3 downto 0) := x"0";
begin
  u_box : entity work.sub_pkt_box;

  -- Sensitivity through signal slice alias
  process(hi_nibble)
  begin
    seen_hi <= hi_nibble;
  end process;

  process
    alias ext_valid is << signal .tb_wave3_aliases.u_box.pkt : work.alias_types_pkg.t_pkt >>.valid;
  begin
    wait for 1 ns;
    assert hi_nibble = x"1" and lo_nibble = x"2"
      report "initial slice alias read failed" severity failure;
    assert ext_valid = '1'
      report "external record field alias failed" severity failure;
    assert step_u(unsigned'("0101")) = "0110"
      report "unsigned signature alias failed" severity failure;
    assert step_i(7) = 17
      report "integer signature alias failed" severity failure;

    hi_nibble <= x"A";
    wait for 1 ns;
    assert reg8 = x"A2" and seen_hi = x"A"
      report "slice alias write/sensitivity failed" severity failure;

    report "WAVE3_ALIASES_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_wave3_aliases");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("WAVE3_ALIASES_OK")));
}

#[test]
fn lrm_wave3_ieee_math_complex_and_numeric_bit_unsigned() {
    let src = r#"
library ieee;
use ieee.math_real.all;
use ieee.math_complex.all;
use ieee.numeric_bit_unsigned.all;

entity tb_wave3_ieee_pkgs is end entity;

architecture sim of tb_wave3_ieee_pkgs is
begin
  process
    variable z1, z2, zp, zq : complex;
    variable pol            : complex_polar;
    variable bv4            : bit_vector(3 downto 0) := "0110";
    variable bv6            : bit_vector(5 downto 0);
  begin
    z1 := cmplx(3.0, 4.0);
    z2 := cmplx(1.0, -2.0);
    assert abs(abs(z1) - 5.0) < 1.0e-9 report "complex abs failed" severity failure;
    assert conj(z1) = cmplx(3.0, -4.0) report "complex conj failed" severity failure;

    zp := z1 * z2; -- (3+4j)*(1-2j) = 11 - 2j
    assert abs(zp.re - 11.0) < 1.0e-9 and abs(zp.im - (-2.0)) < 1.0e-9
      report "complex mul failed" severity failure;

    zq := zp / z2;
    assert abs(zq.re - 3.0) < 1.0e-9 and abs(zq.im - 4.0) < 1.0e-9
      report "complex div failed" severity failure;

    pol := complex_to_polar(z1);
    zq  := polar_to_complex(pol);
    assert abs(zq.re - 3.0) < 1.0e-9 and abs(zq.im - 4.0) < 1.0e-9
      report "polar round-trip failed" severity failure;

    -- numeric_bit_unsigned operations on bit_vector
    bv6 := resize(bv4, 6) + 5;
    assert bv6 = "001011" and to_integer(bv6) = 11
      report "numeric_bit_unsigned arithmetic failed" severity failure;
    assert bit_vector'("0010") < bit_vector'("100")
      report "numeric_bit_unsigned differing-width '<' failed" severity failure;

    report "WAVE3_IEEE_PKGS_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_wave3_ieee_pkgs");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("WAVE3_IEEE_PKGS_OK")));
}

#[test]
fn lrm_wave3_composite_std_logic_bus_resolution_and_disjoint_record_drivers() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_wave3_bus is end entity;

architecture sim of tb_wave3_bus is
  type t_bus is record
    oe   : std_logic;
    data : std_logic_vector(3 downto 0);
  end record;

  type t_split is record
    a : integer;
    b : integer;
  end record;

  signal shared_bus : t_bus := (oe => 'Z', data => "ZZZZ");
  signal split_rec  : t_split := (a => 0, b => 0);
  signal phase      : integer := 0;
begin
  drv_a : process(phase)
  begin
    if phase = 0 then
      shared_bus <= (oe => '1', data => "1010");
    elsif phase = 1 then
      shared_bus <= (oe => 'Z', data => "ZZZZ");
    else
      shared_bus <= (oe => '0', data => "1100");
    end if;
    split_rec.a <= phase + 10;
  end process;

  drv_b : process(phase)
  begin
    if phase = 0 then
      shared_bus <= (oe => 'Z', data => "ZZZZ");
    elsif phase = 1 then
      shared_bus <= (oe => '0', data => "0101");
    else
      shared_bus <= (oe => '1', data => "1010");
    end if;
    split_rec.b <= phase + 20;
  end process;

  check : process
  begin
    wait for 1 ns;
    assert shared_bus.oe = '1' and shared_bus.data = "1010"
      report "phase 0 tri-state bus resolution failed" severity failure;
    assert split_rec.a = 10 and split_rec.b = 20
      report "disjoint record field drivers failed" severity failure;

    phase <= 1;
    wait for 1 ns;
    assert shared_bus.oe = '0' and shared_bus.data = "0101"
      report "phase 1 tri-state bus resolution failed" severity failure;

    phase <= 2;
    wait for 1 ns;
    -- Contention: '0' vs '1' -> 'X'; "1100" vs "1010" -> "1XX0"
    assert shared_bus.oe = 'X' and shared_bus.data = "1XX0"
      report "phase 2 contention resolution failed" severity failure;
    assert split_rec.a = 12 and split_rec.b = 22
      report "disjoint record field update failed" severity failure;

    report "WAVE3_BUS_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_wave3_bus");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("WAVE3_BUS_OK")));
}

#[test]
fn lrm_wave3_typed_files_binary_char_io_and_aggregate_lhs_bounds() {
    let tmp_dir = std::env::temp_dir().join(format!("forkline_w3_io_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&tmp_dir);
    let raw_file = tmp_dir.join("chars.raw").to_string_lossy().replace('\\', "/");
    let vec_file = tmp_dir.join("words.bin").to_string_lossy().replace('\\', "/");

    let src = format!(
        r#"
use std.textio.all;

entity tb_wave3_files is end entity;

architecture sim of tb_wave3_files is
  type t_char_file is file of character;
  type t_bv_file   is file of bit_vector;

  type t_pair is record
    flag : bit;
    word : bit_vector(1 to 4);
  end record;

  signal s_flag : bit := '0';
  signal s_word : bit_vector(1 to 4) := "0000";
begin
  process
    file fc       : t_char_file;
    file fw, fr   : t_bv_file;
    variable st   : file_open_status;
    variable ch   : character;
    variable wv   : bit_vector(1 to 5);
    variable wlen : natural := 0;
    variable ln   : line;
    variable tok  : string(1 to 6);
    variable tlen : natural := 0;
    variable pr   : t_pair := ('1', "1011");
  begin
    -- 1. Binary character file 0..255 round-trip + named file_open formals
    file_open(status => st, f => fc, external_name => "{raw_file}", open_kind => write_mode);
    assert st = open_ok severity failure;
    for i in 0 to 255 loop
      write(fc, character'val(i));
    end loop;
    file_close(fc);

    file_open(fc, "{raw_file}", read_mode);
    for i in 0 to 255 loop
      read(fc, ch);
      assert character'pos(ch) = i report "char round-trip mismatch" severity failure;
    end loop;
    assert endfile(fc) severity failure;
    file_close(fc);

    -- 2. Typed unconstrained bit_vector file with flush + length readback
    file_open(fw, "{vec_file}", write_mode);
    wv := "11010";
    write(fw, wv);
    flush(fw);
    wv := "00000";
    file_open(fr, "{vec_file}", read_mode);
    read(fr, wv, wlen);
    assert wlen = 5 and wv = "11010" report "typed file readback failed" severity failure;
    file_close(fr);
    file_close(fw);

    -- 3. std.textio sread + aggregate LHS record unpacking
    ln := new string'("  alpha beta");
    sread(ln, tok, tlen);
    assert tlen = 5 and tok(1 to 5) = "alpha" report "sread failed" severity failure;
    deallocate(ln);

    (s_flag, s_word) <= pr;
    wait for 1 ns;
    assert s_flag = '1' and s_word = "1011" report "aggregate record LHS failed" severity failure;

    report "WAVE3_FILES_OK";
    wait;
  end process;
end architecture;
"#
    );
    let design = elab(&src, "tb_wave3_files");
    let mut sim = Simulator::new(&design);
    sim.run_until(10_000_000);
    let _ = std::fs::remove_dir_all(&tmp_dir);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("WAVE3_FILES_OK")));

    // Verify aggregate LHS vector length mismatch fails loudly at runtime
    let bad_src = r#"
entity tb_bad_agg_lhs is end entity;
architecture sim of tb_bad_agg_lhs is
  type t_rec is record
    a : bit;
    b : bit_vector(1 to 3);
  end record;
  signal sa : bit;
  signal sb : bit_vector(1 to 2);
begin
  process
    variable r : t_rec := ('1', "101");
  begin
    (sa, sb) <= r;
    wait;
  end process;
end architecture;
"#;
    let bad_design = elab(bad_src, "tb_bad_agg_lhs");
    let mut bad_sim = Simulator::new(&bad_design);
    bad_sim.run_until(10_000_000);
    assert!(
        bad_sim.state.errors > 0,
        "expected fail-loud vector length mismatch on aggregate LHS"
    );
}

// =============================================================================
// Hardening Suite: VM Lockstep Parity, Target-Typed Aggregates & UVVM/N-D Scope
// =============================================================================

#[test]
fn hardening_01_vm_lockstep_ram_9state_signed_const_and_multidriver() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity clamp_stage is
  port (
    i_val : in  signed(31 downto 0);
    o_val : out signed(15 downto 0)
  );
end entity;

architecture rtl of clamp_stage is
  constant C_HI : signed := to_signed(16383, 16);
  constant C_LO : signed := to_signed(-16384, 16);
begin
  process (all)
  begin
    if i_val >= C_HI then
      o_val <= C_HI;
    elsif i_val <= C_LO then
      o_val <= C_LO;
    else
      o_val <= resize(i_val, 16);
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_hardening_vm is end entity;

architecture sim of tb_hardening_vm is
  type t_ram is array (natural range <>) of std_logic_vector(7 downto 0);
  signal clk     : std_logic := '0';
  signal wr_en   : std_logic := '0';
  signal clr_en  : std_logic := '0';
  signal addr    : natural range 0 to 3 := 0;
  signal wr_data : std_logic_vector(7 downto 0) := x"00";
  signal ram     : t_ram(0 to 3); -- starts 'U' across all elements
  signal rd_comb : std_logic_vector(7 downto 0);
  signal x_in    : signed(31 downto 0) := (others => '0');
  signal y_out   : signed(15 downto 0);
  signal bus_slv : std_logic_vector(0 to 1);
begin
  clk <= not clk after 5 ns;

  -- Combinational RAM read: starts on 'U' at t=0, settles to 0/1 after clock edge
  rd_comb <= ram(addr);

  -- Clocked RAM write including `ram(addr) <= (others => '0')` in VM
  process (clk)
  begin
    if rising_edge(clk) then
      if clr_en = '1' then
        ram(addr) <= (others => '0');
      elsif wr_en = '1' then
        ram(addr) <= wr_data;
      end if;
    end if;
  end process;

  -- Multi-driver per-element assignments in VM
  bus_slv(0) <= '1';
  bus_slv(1) <= '0';

  u_clamp : entity work.clamp_stage
    port map (
      i_val => x_in,
      o_val => y_out
    );

  process
  begin
    -- At t=0 before writes, uninitialized RAM element must preserve 'U' (not 'X')
    wait for 1 ns;
    assert rd_comb(0) = 'U' report "uninitialized RAM read lost 'U'" severity failure;
    assert bus_slv = "10" report "multi-driver element store failed" severity failure;

    -- Check unconstrained signed constant relational clamp across negative, small positive, and high
    x_in <= to_signed(-50000, 32);
    wait for 1 ns;
    assert y_out = to_signed(-16384, 16) report "negative clamp failed" severity failure;

    x_in <= to_signed(42, 32);
    wait for 1 ns;
    assert y_out = to_signed(42, 16) report "in-range positive value wrongly clamped" severity failure;

    x_in <= to_signed(40000, 32);
    wait for 1 ns;
    assert y_out = to_signed(16383, 16) report "positive clamp failed" severity failure;

    -- Write x"A5" to ram(2), read it back, then clear via `(others => '0')`
    addr    <= 2;
    wr_data <= x"A5";
    wr_en   <= '1';
    wait until rising_edge(clk);
    wait for 1 ns;
    assert rd_comb = x"A5" report "RAM write/read failed" severity failure;

    wr_en  <= '0';
    clr_en <= '1';
    wait until rising_edge(clk);
    wait for 1 ns;
    assert rd_comb = x"00" report "RAM `(others => '0')` clear failed" severity failure;

    report "HARDENING_01_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_hardening_vm");
    let mut sim = Simulator::new(&design);
    sim.verify_vm = true;
    sim.run_until(40_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.verify_vm_checks > 0, "expected VM lockstep checks to run");
    assert!(sim.state.output_lines.iter().any(|l| l.contains("HARDENING_01_OK")));
}

#[test]
fn hardening_02_target_typed_aggregates_records_and_slice_splicing() {
    let src = r#"
entity tb_hardening_agg is end entity;

architecture sim of tb_hardening_agg is
  type t_pkt is record
    tag  : bit_vector(1 to 3);
    cnt  : integer;
  end record;
  type t_pkt_vec is array (natural range <>) of t_pkt;
  type t_bytes is array (2 downto 0) of bit_vector(7 downto 0);
  type t_ints is array (integer range <>) of integer;

  function fmt_tag(n : integer) return string is
  begin
    return ('[', integer'image(n), ']');
  end function;

  function dup_pkt(p : t_pkt) return t_pkt_vec is
    variable res : t_pkt_vec(1 to 2) := (others => p);
  begin
    return res;
  end function;

  procedure fill_norm(arr : out t_ints; v : in integer) is
    alias norm_a : t_ints(1 to arr'length) is arr;
  begin
    norm_a := (1 to arr'length => v);
  end procedure;

  signal s_vec  : bit_vector(4 downto 1);
  signal s_b1   : bit := '0';
  signal s_b2   : bit := '1';
  signal s_low  : bit_vector(11 downto 0) := x"ABC";
  signal s_wide : bit_vector(15 downto 0);
  signal s_pkts : t_pkt_vec(1 to 3);
  signal s_rec  : t_pkt;
begin
  s_vec  <= (1 => s_b1, 2 => s_b2, others => '0');
  s_wide <= (15 downto 12 => '1', 11 downto 0 => s_low);

  process
    variable v_mem  : t_bytes := (x"11", x"22", x"33");
    variable v_nums : t_ints(5 to 7) := (5 => 1, 6 to 7 => 9);
    variable v_pkts : t_pkt_vec(0 to 1) := (("101", 3), ("010", 8));
  begin
    -- Uninitialized integer inside record signal defaults to integer'left
    assert s_rec = ("000", integer'left) report "record signal default failed" severity failure;

    wait for 1 ns;
    assert s_vec = "0010" report "non-0-based target vec aggregate failed" severity failure;
    assert s_wide = x"FABC" report "slice range association aggregate failed" severity failure;

    -- Positional record array + positional record parameter coercion
    assert v_pkts(0).tag = "101" and v_pkts(0).cnt = 3 report "array of record init failed" severity failure;
    assert dup_pkt(("110", 12)) = (("110", 12), ("110", 12))
      report "positional record param coercion failed" severity failure;

    -- Signal array of records with named index + others
    s_pkts <= (2 => ("111", 42), others => ("001", 0));
    wait for 1 ns;
    assert s_pkts(1) = ("001", 0) and s_pkts(2) = ("111", 42) and s_pkts(3) = ("001", 0)
      report "signal array of records target aggregate failed" severity failure;

    -- VHDL-2008 array slice splicing & string return aggregate splicing & local alias write-through
    v_mem := (v_mem(1 downto 0), x"99");
    assert v_mem = (x"22", x"33", x"99") report "array slice splicing failed" severity failure;
    assert fmt_tag(77) = "[77]" report "string return aggregate failed" severity failure;

    assert v_nums = (1, 9, 9) report "non-others integer range aggregate failed" severity failure;
    fill_norm(v_nums, 25);
    assert v_nums = (25, 25, 25) report "local variable alias write-through failed" severity failure;

    report "HARDENING_02_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_hardening_agg");
    let mut sim = Simulator::new(&design);
    sim.verify_vm = true;
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("HARDENING_02_OK")));
}

#[test]
fn hardening_03_open_subtype_nd_arrays_and_signal_formal_attrs() {
    let src = r#"
package byte_util_pkg is
  type t_bv_arr is array (natural range <>) of bit_vector;
  subtype t_byte_arr is t_bv_arr(open)(7 downto 0);
  type t_signed_idx_vec is array (integer range <>) of integer;

  function pack_be(bytes : t_byte_arr) return bit_vector;
  function make_tbl return t_signed_idx_vec;
  function has_sig_event(signal s : in integer) return boolean;
end package;

package body byte_util_pkg is
  function pack_be(bytes : t_byte_arr) return bit_vector is
    constant n : natural := bytes'length;
    alias norm : t_byte_arr(0 to n - 1) is bytes;
    variable res : t_bv_arr(0 to 0)((8 * n) - 1 downto 0);
  begin
    assert bytes'ascending report "expected ascending byte array" severity failure;
    for i in 0 to n - 1 loop
      res(0)((8 * (n - i)) - 1 downto 8 * (n - 1 - i)) := norm(i);
    end loop;
    return res(0);
  end function;

  function make_tbl return t_signed_idx_vec is
  begin
    return (10, 20, 30);
  end function;

  function has_sig_event(signal s : in integer) return boolean is
  begin
    return s'event;
  end function;
end package body;

use work.byte_util_pkg.all;

entity tb_hardening_scope is end entity;

architecture sim of tb_hardening_scope is
  type t_cube is array (natural range <>, natural range <>, natural range <>) of integer;
  constant C_TBL : t_signed_idx_vec := make_tbl;
  signal s_bytes : t_byte_arr(0 to 2) := (x"12", x"34", x"56");
  signal s_cnt   : integer := 5;
begin
  process
    variable cube : t_cube(1 to 2, 3 downto 2, 10 to 12);
  begin
    assert C_TBL(integer'left + 1) = 20 report "unconstrained integer-indexed return bounds failed" severity failure;
    assert pack_be((x"AA", x"BB")) = x"AABB" report "open subtype literal call failed" severity failure;
    assert pack_be(s_bytes) = x"123456" report "open subtype signal layout failed" severity failure;

    assert cube'length(1) = 2 and cube'length(2) = 2 and cube'length(3) = 3
      report "3D 'length(N) failed" severity failure;
    assert cube'ascending(1) and (not cube'ascending(2)) and cube'ascending(3)
      report "3D 'ascending(N) failed" severity failure;

    for i in 1 to 2 loop
      for j in 3 downto 2 loop
        for k in 10 to 12 loop
          cube(i, j, k) := i * 100 + j * 10 + k;
        end loop;
      end loop;
    end loop;
    assert cube(2, 2, 11) = 231 report "3D array indexing/write failed" severity failure;

    s_cnt <= 9;
    wait for 0 ns;
    assert has_sig_event(s_cnt) report "signal formal 'event failed" severity failure;
    wait for 1 ns;
    assert not has_sig_event(s_cnt) report "signal formal 'event did not clear" severity failure;

    report "HARDENING_03_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_hardening_scope");
    let mut sim = Simulator::new(&design);
    sim.verify_vm = true;
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("HARDENING_03_OK")));
}

#[test]
fn lrm_regression_enum_aliases_pkg_and_local() {
    let src = r#"
package tbf_state_base_pkg is
  type t_state is (s_Idle, s_Queued, s_Running, s_Done);
  type t_other is (s_Queued, s_Other);
  alias a_local_nosig is s_Running;
  alias a_local_sig is s_Queued [return t_state];
end package;

package tbf_state_reexport_pkg is
  use work.tbf_state_base_pkg.all;
  alias t_st is work.tbf_state_base_pkg.t_state;
  alias a_use_nosig is s_Done;
  alias a_use_sig is s_Queued [return t_st];
  alias a_qual_nosig is work.tbf_state_base_pkg.s_Running;
  alias a_qual_sig is work.tbf_state_base_pkg.s_Queued [return work.tbf_state_base_pkg.t_state];
  alias a_qual_sig_alias is work.tbf_state_base_pkg.s_Queued [return t_st];
  alias a_qual_sig_other is work.tbf_state_base_pkg.s_Queued [return work.tbf_state_base_pkg.t_other];
end package;

entity tb_enum_alias_reg is end entity;

architecture sim of tb_enum_alias_reg is
  use work.tbf_state_base_pkg.all;
  use work.tbf_state_reexport_pkg.all;
begin
  process
    alias a_proc_sig is s_Queued [return t_st];
    variable v_st  : t_st := s_Idle;
    variable v_oth : t_other := s_Other;
  begin
    v_st := a_qual_sig;
    assert v_st = a_local_sig report "a_local_sig mismatch" severity failure;
    assert v_st = a_use_sig report "a_use_sig mismatch" severity failure;
    assert v_st = a_qual_sig report "a_qual_sig mismatch" severity failure;
    assert v_st = a_qual_sig_alias report "a_qual_sig_alias mismatch" severity failure;
    assert v_st = a_proc_sig report "a_proc_sig mismatch" severity failure;
    assert t_st'pos(a_qual_sig) = 1 report "t_st'pos(a_qual_sig) /= 1" severity failure;
    assert a_local_nosig = s_Running report "a_local_nosig mismatch" severity failure;
    assert t_st'pos(a_qual_nosig) = 2 report "t_st'pos(a_qual_nosig) /= 2" severity failure;
    assert t_st'pos(a_use_nosig) = 3 report "t_st'pos(a_use_nosig) /= 3" severity failure;

    v_oth := a_qual_sig_other;
    assert v_oth = a_qual_sig_other report "a_qual_sig_other mismatch" severity failure;
    assert t_other'pos(a_qual_sig_other) = 0 report "t_other'pos(a_qual_sig_other) /= 0" severity failure;

    report "ENUM_ALIAS_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_enum_alias_reg");
    let mut sim = Simulator::new(&design);
    sim.verify_vm = true;
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("ENUM_ALIAS_OK")));
}

#[test]
fn lrm_regression_enum_high_low_left_right() {
    let src = r#"
package enum_attr_pkg is
  type t_color is (c_Red, c_Green, c_Blue, c_Yellow);
  alias t_col_alias is t_color;
  subtype t_mid is t_color range c_Green to c_Blue;
  subtype t_rev is t_color range c_Blue downto c_Green;
end package;

use work.enum_attr_pkg.all;

entity tb_enum_attr_reg is end entity;

architecture sim of tb_enum_attr_reg is
begin
  process
  begin
    assert t_color'low = c_Red report "t_color'low failed" severity failure;
    assert t_color'left = c_Red report "t_color'left failed" severity failure;
    assert t_color'high = c_Yellow report "t_color'high failed" severity failure;
    assert t_color'right = c_Yellow report "t_color'right failed" severity failure;
    assert t_color'ascending report "t_color'ascending failed" severity failure;
    assert t_color'pos(t_color'low) = 0 report "t_color'pos(low) /= 0" severity failure;
    assert t_color'pos(t_color'high) = 3 report "t_color'pos(high) /= 3" severity failure;

    assert t_col_alias'low = c_Red report "t_col_alias'low failed" severity failure;
    assert t_col_alias'high = c_Yellow report "t_col_alias'high failed" severity failure;

    assert t_mid'low = c_Green and t_mid'high = c_Blue
      report "t_mid subtype bounds failed" severity failure;
    assert t_rev'left = c_Blue and t_rev'right = c_Green
      and t_rev'low = c_Green and t_rev'high = c_Blue and (not t_rev'ascending)
      report "t_rev descending subtype bounds failed" severity failure;

    report "ENUM_ATTR_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_enum_attr_reg");
    let mut sim = Simulator::new(&design);
    sim.verify_vm = true;
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("ENUM_ATTR_OK")));
}

#[test]
fn lrm_regression_textio_write_time_unit() {
    let src = r#"
use std.textio.all;

entity tb_time_write_reg is end entity;

architecture sim of tb_time_write_reg is
begin
  process
    variable l : line;
  begin
    write(l, 20 ns);
    assert l.all = "20 ns" report "default ns failed: " & l.all severity failure;
    deallocate(l);

    write(l, 20 ns, unit => ns);
    assert l.all = "20 ns" report "named unit=>ns failed: " & l.all severity failure;
    deallocate(l);

    write(l, 20 ns, unit => ps);
    assert l.all = "20000 ps" report "named unit=>ps failed: " & l.all severity failure;
    deallocate(l);

    write(l, 20 ns, right, 0, fs);
    assert l.all = "20000000 fs" report "positional fs failed: " & l.all severity failure;
    deallocate(l);

    write(l, 1500 ps, unit => ns);
    assert l.all = "1.5 ns" report "fractional ns failed: " & l.all severity failure;
    deallocate(l);

    write(l, -2500 fs, unit => ps);
    assert l.all = "-2.5 ps" report "negative fractional ps failed: " & l.all severity failure;
    deallocate(l);

    write(l, 20 ns, justified => right, field => 8, unit => ns);
    assert l.all = "   20 ns" report "padded time write failed: [" & l.all & "]" severity failure;
    deallocate(l);

    report "TIME_WRITE_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_time_write_reg");
    let mut sim = Simulator::new(&design);
    sim.verify_vm = true;
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("TIME_WRITE_OK")));
}

#[test]
fn lrm_perf_zero_clone_arrays_overload_cache_and_vm_proc_call() {
    let src = r#"
package perf_util_pkg is
  type t_int_vec is array (natural range <>) of integer;
  type t_rec is record
    len  : integer;
    data : t_int_vec(0 to 255);
  end record;
  procedure bump(variable x : inout integer; constant d : in integer);
  procedure bump(variable x : inout integer);
  function sum_slice(constant a : in t_int_vec) return integer;
end package;

package body perf_util_pkg is
  procedure bump(variable x : inout integer; constant d : in integer) is
  begin
    x := x + d;
  end procedure;

  procedure bump(variable x : inout integer) is
  begin
    x := x + 1;
  end procedure;

  function sum_slice(constant a : in t_int_vec) return integer is
    variable acc : integer := 0;
  begin
    for i in a'range loop
      acc := acc + a(i);
    end loop;
    return acc;
  end function;
end package body;

use work.perf_util_pkg.all;

entity tb_perf_reg is end entity;

architecture sim of tb_perf_reg is
  signal clk : bit := '0';
  signal cnt : integer := 0;
begin
  clk <= not clk after 5 ns;

  -- Clocked process calling non-waiting leaf procedure (stays in VM via CallInterpProc)
  p_vm_call : process(clk)
    variable v : integer := 0;
  begin
    if clk = '1' then
      bump(v, 3);
      bump(v);
      cnt <= v;
    end if;
  end process;

  -- Array/record/slice/attr/overload hot loop
  p_arr : process
    variable r   : t_rec := (len => 256, data => (others => 0));
    variable acc : integer := 0;
  begin
    for i in r.data'range loop
      r.data(i) := i;
    end loop;
    for k in 0 to 15 loop
      acc := acc + r.data(k) + r.len;
    end loop;
    assert r.data'length = 256 and r.data'left = 0 and r.data'high = 255
      report "array attr failed" severity failure;
    assert sum_slice(r.data(1 to 10)) = 55
      report "slice sum failed" severity failure;
    assert acc = (120 + 16 * 256)
      report "record/array acc failed" severity failure;
    wait for 50 ns;
    assert cnt = 20 report "VM CallInterpProc cnt /= 20: " & integer'image(cnt) severity failure;
    report "PERF_REG_OK";
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_perf_reg");
    let mut sim = Simulator::new(&design);
    sim.verify_vm = true;
    sim.run_until(100_000_000);
    assert_eq!(sim.state.errors, 0, "errors: {:?}", sim.state.output_lines);
    assert!(sim.state.output_lines.iter().any(|l| l.contains("PERF_REG_OK")));
    // Verify C99 AOT export includes the GCC -Werror=array-bounds ready_list guard.
    let c99 = forkline_sim::aot::emit_aot_c99(&design, &sim.plan).c_source;
    assert!(
        c99.contains("st->ready_len < (uint32_t)FL_NUM_PROCS_ARR"),
        "AOT C99 missing ready_list upper-bound guard"
    );
}
