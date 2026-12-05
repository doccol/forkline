//! Clean-room M23 IEEE 1076-2008 LRM conformance regression tests.
//! Covers all 12 LRM gaps closed during the out-of-tree conformance sprint.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run_sim(src: &str, top: &str, stop_ns: u64) -> (i32, usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("m23_lrm.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(
        !ws.diags.has_errors(),
        "sema errors: {:?}",
        ws.diags.items()
    );
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
    let mut sim = Simulator::new(&design);
    sim.set_verify_vm(true);
    sim.run_until(stop_ns * 1_000_000);
    (sim.state.exit_code, sim.state.errors, sim.state.output_lines.clone())
}

#[test]
fn m23_empty_process_design_and_bit_logic() {
    // 1. Design with 0 processes must elaborate & simulate without panicking
    let empty_src = r#"
entity tb_empty is end entity;
architecture a of tb_empty is
  signal x : integer := 42;
begin
end architecture;
"#;
    let (code, errs, _) = run_sim(empty_src, "tb_empty", 10);
    assert_eq!(code, 0);
    assert_eq!(errs, 0);

    // 2. `bit` & `bit_vector` default '0', signal assign, logical ops, and named `others` aggregate
    let bit_src = r#"
entity tb_bit_ops is end entity;
architecture a of tb_bit_ops is
  signal b  : bit;
  signal bv : bit_vector(7 downto 0) := (0 => '1', 3 => '1', 7 => '1', others => '0');
begin
  process
    variable v : bit_vector(3 downto 0);
  begin
    assert b = '0' report "bit default must be '0'" severity failure;
    assert v = "0000" report "bit_vector var default must be 0000" severity failure;
    assert bv = "10001001" report "named bit_vector agg failed" severity failure;
    b <= '1';
    wait for 5 ns;
    assert b = '1' severity failure;
    assert (b and '1') = '1' and (b xor '1') = '0' and (b nand '1') = '0' severity failure;
    report "BIT_OK";
    wait;
  end process;
end architecture;
"#;
    let (code, errs, lines) = run_sim(bit_src, "tb_bit_ops", 20);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0);
    assert!(lines.iter().any(|l| l.contains("BIT_OK")));
}

#[test]
fn m23_signal_active_last_event_and_scalar_attributes() {
    let src = r#"
entity tb_attr_sig is end entity;
architecture a of tb_attr_sig is
  type t_rev is range 10 downto 0;
  signal s : bit := '0';
begin
  process
    variable x : integer := 1;
    variable r : t_rev := 5;
  begin
    -- At t=0 before any transaction, neither 'event nor 'active is true
    assert not s'event report "t0 event" severity failure;
    assert not s'active report "t0 active" severity failure;
    assert integer'left = -2147483648 and integer'right = 2147483647 report "int_lr" severity failure;
    assert integer'ascending and not t_rev'ascending report "asc" severity failure;
    assert integer'succ(x) = 2 and integer'pred(x) = 0 report "sp" severity failure;
    assert t_rev'leftof(r) = 6 and t_rev'rightof(r) = 4 report "lr_of" severity failure;
    assert t_rev'base'left = 10 report "base_l" severity failure;

    wait for 10 ns;
    s <= '1';
    wait for 0 ns;
    assert s'event and s'active report "change must trigger event+active" severity failure;
    assert s'last_event = 0 fs and s'last_active = 0 fs severity failure;

    wait for 10 ns;
    assert s'last_event = 10 ns and s'last_active = 10 ns severity failure;
    -- Re-assigning same value ('1' -> '1'): active=true, event=false!
    s <= '1';
    wait for 0 ns;
    assert (not s'event) and s'active report "same-val assign must be active but not event" severity failure;
    report "ATTR_ACTIVE_OK";
    wait;
  end process;
end architecture;
"#;
    let (code, errs, lines) = run_sim(src, "tb_attr_sig", 50);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0);
    assert!(lines.iter().any(|l| l.contains("ATTR_ACTIVE_OK")));
}

#[test]
fn m23_time_units_minmax_synopsys_discrete_for_and_arrays() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.std_logic_unsigned.all;
entity tb_lrm_bundle is end entity;
architecture a of tb_lrm_bundle is
  type t_small is range -2 to 3;
  type t_col is (RED, GREEN, BLUE);
  type t_ivec is array (natural range <>) of integer;
  signal sv : t_ivec(0 to 3) := (10, 20, 30, 40);
begin
  process
    variable dt  : time := 5 * us + 2 * ns;
    variable acc : integer := 0;
    variable arr : t_ivec(0 to 3) := (1, 2, 3, 4);
    variable slv : std_logic_vector(7 downto 0);
  begin
    assert dt = 5002 ns severity failure;
    assert minimum(3, 9) = 3 and maximum(3, 9) = 9 severity failure;

    for k in t_small loop
      acc := acc + integer(k);
    end loop;
    assert acc = 3 report "sum(-2..3) must be 3" severity failure;

    acc := 0;
    for c in t_col loop
      acc := acc + 1;
    end loop;
    assert acc = 3 report "3 enum values" severity failure;

    arr(1 to 2) := (7, 8);
    assert arr = (1, 7, 8, 4) and arr(2 to 3) = (8, 4) severity failure;
    assert sv(1 to 2) = (20, 30) severity failure;

    slv := conv_std_logic_vector(42, 8);
    assert conv_integer(slv) = 42 severity failure;
    report "LRM_BUNDLE_OK";
    wait;
  end process;
end architecture;
"#;
    let (code, errs, lines) = run_sim(src, "tb_lrm_bundle", 20);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0);
    assert!(lines.iter().any(|l| l.contains("LRM_BUNDLE_OK")));
}

#[test]
fn m23_fatal_halt_bounds_oob_and_recursion_guard() {
    // 1. Runaway range violation must halt immediately (no timeout!)
    let range_src = r#"
entity tb_halt_rng is end entity;
architecture a of tb_halt_rng is
  type t_small is range 0 to 10;
  signal x : t_small := 0;
begin
  x <= x + 1 after 1 ns;
end architecture;
"#;
    let (code, errs, lines) = run_sim(range_src, "tb_halt_rng", 10_000_000);
    assert_ne!(code, 0);
    assert!(errs > 0, "expected range trap: {lines:?}");

    // 2. Variable array OOB read & write must trap and never reach `AFTER_UNREACHABLE`
    let oob_src = r#"
entity tb_arr_oob is end entity;
architecture a of tb_arr_oob is
  type t_iv is array (natural range <>) of integer;
begin
  process
    variable v : t_iv(1 to 4) := (others => 0);
    variable k : integer := 99;
  begin
    report integer'image(v(k));
    report "AFTER_UNREACHABLE";
    wait;
  end process;
end architecture;
"#;
    let (code, errs, lines) = run_sim(oob_src, "tb_arr_oob", 10);
    assert_ne!(code, 0);
    assert!(errs > 0 && lines.iter().any(|l| l.contains("outside of")), "lines={lines:?}");
    assert!(!lines.iter().any(|l| l.contains("AFTER_UNREACHABLE")), "lines={lines:?}");

    // 3. Unbounded recursion must trap cleanly (no stack overflow!) and never reach `AFTER_UNREACHABLE`
    let rec_src = r#"
entity tb_rec_guard is end entity;
architecture a of tb_rec_guard is
  function inf(n : integer) return integer is
  begin
    return inf(n + 1);
  end function;
begin
  process
    variable r : integer;
  begin
    r := inf(0);
    report "AFTER_UNREACHABLE";
    wait;
  end process;
end architecture;
"#;
    let (code, errs, lines) = run_sim(rec_src, "tb_rec_guard", 10);
    assert_ne!(code, 0);
    assert!(errs > 0 && lines.iter().any(|l| l.contains("recursion depth")), "lines={lines:?}");
    assert!(!lines.iter().any(|l| l.contains("AFTER_UNREACHABLE")), "lines={lines:?}");
}

#[test]
fn m23_array_var_element_range_sliding_for_chained_slices() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_arr_slide is end entity;

architecture sim of tb_arr_slide is
  type t_byte_arr is array (0 to 3) of std_logic_vector(7 downto 0);
  type t_rec is record
    buf : t_byte_arr;
  end record;
begin
  process
    variable v_word   : std_logic_vector(31 downto 0) := x"12345678";
    variable v_buf    : t_byte_arr := (others => (others => '0'));
    variable v_rec    : t_rec := (buf => (others => (others => '0')));
    variable v_slice6 : std_logic_vector(5 downto 0);
    variable v_slice5 : std_logic_vector(4 downto 0);
    variable v_k      : integer;
  begin
    -- Assign non-zero-based slices (15 downto 8, 23 downto 16, 31 downto 24) into elements
    v_buf(0) := v_word(7 downto 0);   -- 0x78
    v_buf(1) := v_word(15 downto 8);  -- 0x56
    v_buf(2) := v_word(23 downto 16); -- 0x34
    v_buf(3) := v_word(31 downto 24); -- 0x12

    for k in 0 to 3 loop
      v_k := k;
      v_slice6 := v_buf(v_k)(7 downto 2);
      v_slice5 := v_buf(v_k)(7 downto 3);
      assert v_slice6 = v_buf(v_k)(7 downto 2) severity failure;
      case k is
        when 0 =>
          assert v_slice6 = "011110" and v_slice5 = "01111"
            report "k=0 slice mismatch" severity failure;
        when 1 =>
          assert v_slice6 = "010101" and v_slice5 = "01010"
            report "k=1 slice mismatch" severity failure;
        when 2 =>
          assert v_slice6 = "001101" and v_slice5 = "00110"
            report "k=2 slice mismatch" severity failure;
        when 3 =>
          assert v_slice6 = "000100" and v_slice5 = "00010"
            report "k=3 slice mismatch" severity failure;
        when others => null;
      end case;
    end loop;

    -- Array slice write and whole-array aggregate write must also slide elements
    v_buf(1 to 2) := (v_word(31 downto 24), v_word(15 downto 8));
    assert v_buf(1)(7 downto 2) = "000100" and v_buf(2)(7 downto 2) = "010101"
      report "array slice write failed to slide bounds" severity failure;

    v_buf := (v_word(31 downto 24), v_word(23 downto 16), v_word(15 downto 8), v_word(7 downto 0));
    assert v_buf(0)(7 downto 2) = "000100" and v_buf(3)(7 downto 2) = "011110"
      report "whole-array assign failed to slide bounds" severity failure;

    v_rec.buf(2) := v_word(23 downto 16);
    assert v_rec.buf(2)(7 downto 2) = "001101"
      report "record array element assign failed to slide bounds" severity failure;

    report "ARRAY_SLIDE_OK";
    wait;
  end process;
end architecture;
"#;
    let (code, errs, lines) = run_sim(src, "tb_arr_slide", 20);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(lines.iter().any(|l| l.contains("ARRAY_SLIDE_OK")), "lines={lines:?}");
}
