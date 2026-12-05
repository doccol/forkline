//! Architecture configuration specifications and port-map conversion
//! initialization (VESTS billowitch tc406 / tc415 / tc429 families).

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run_sim(src: &str, top: &str, stop_ns: u64) -> (i32, usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("port_map.vhd", src.to_owned());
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
    assert!(
        design.warnings.iter().all(|w| !w.contains("black-box")),
        "unexpected black-box: {:?}",
        design.warnings
    );
    let mut sim = Simulator::new(&design);
    sim.set_verify_vm(true);
    sim.run_until(stop_ns * 1_000_000);
    (
        sim.state.exit_code,
        sim.state.errors,
        sim.state.output_lines.clone(),
    )
}

const CONV_INIT_SRC: &str = r#"
entity model is
  port (
    F1: out   integer := 3;
    F2: inout integer := 3;
    F3: in    integer
  );
end model;

architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "wrong initialization of F3 through type conversion" severity failure;
    assert F2 = 3 report "wrong initialization of F2 through type conversion" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;

architecture a of tb is
  constant C1 : boolean := true;

  function complex_scalar(s : boolean) return integer is
  begin
    return 3;
  end complex_scalar;

  function scalar_complex(s : integer) return boolean is
  begin
    return C1;
  end scalar_complex;

  component model1
    port (
      F1: out   integer;
      F2: inout integer;
      F3: in    integer
    );
  end component;

  for T1 : model1 use entity work.model(model);

  signal S1 : boolean;
  signal S2 : boolean;
  signal S3 : boolean := C1;
begin
  T1: model1
    port map (
      scalar_complex(F1) => S1,
      scalar_complex(F2) => complex_scalar(S2),
      F3 => complex_scalar(S3)
    );
  process
  begin
    wait for 1 ns;
    assert S1 = C1 report "S1 not initialized through formal conversion" severity failure;
    assert S2 = C1 report "S2 not initialized through inout formal conversion" severity failure;
    report "CONV_INIT_OK";
    wait;
  end process;
end;
"#;

#[test]
fn architecture_config_spec_binds_component_and_conversion_init() {
    let (code, errs, lines) = run_sim(CONV_INIT_SRC, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("CONV_INIT_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn architecture_config_spec_binds_component_without_conversions() {
    let src = r#"
entity dut is
  port (q : out integer := 11);
end dut;
architecture a of dut is
begin
end;

entity tb is
end tb;
architecture a of tb is
  component box
    port (q : out integer);
  end component;
  for u : box use entity work.dut(a);
  signal s : integer := 0;
begin
  u: box port map (q => s);
  process
  begin
    wait for 1 ns;
    assert s = 11 report "unmapped out-port default did not reach actual" severity failure;
    report "CFG_SPEC_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("CFG_SPEC_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn in_port_conversion_actual_stays_legal() {
    // Actual-side conversion only (`i1 => to_bit(r)`), no config spec. Must keep working
    // and must not conflict with formal-conversion init (NVC conv2 table_to_bit style).
    let src = r#"
entity sub is
  port (i1 : in bit);
end sub;
architecture a of sub is
begin
  process
  begin
    wait for 1 ns;
    assert i1 = '1' report "in-port conversion actual did not drive i1" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;
architecture a of tb is
  function to_bit(x : boolean) return bit is
  begin
    if x then
      return '1';
    else
      return '0';
    end if;
  end;
  signal r : boolean := true;
  signal seen : bit := '0';
begin
  u: entity work.sub port map (i1 => to_bit(r));
  process
  begin
    wait for 1 ns;
    report "ACTUAL_CONV_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("ACTUAL_CONV_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn bit_conversion_init_from_char_literal_constant() {
    // `constant C1 : bit := '1'` is a string-like const; encoding it onto the
    // bit enum layout must yield '1', including through a formal conversion.
    let src = r#"
entity model is
  port (F1: out integer := 3; F3: in integer);
end;
architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "F3 bad" severity failure;
    wait;
  end process;
end;
entity tb is end;
architecture a of tb is
  constant C1 : bit := '1';
  function complex_scalar(s : bit) return integer is
  begin
    return 3;
  end;
  function scalar_complex(s : integer) return bit is
  begin
    return C1;
  end;
  component model1
    port (F1: out integer; F3: in integer);
  end component;
  for T1 : model1 use entity work.model(model);
  signal S1 : bit;
  signal S3 : bit := C1;
begin
  T1: model1 port map (scalar_complex(F1) => S1, F3 => complex_scalar(S3));
  process
  begin
    wait for 1 ns;
    assert S1 = '1' report "S1 not '1'" severity failure;
    assert S1 = C1 report "S1 /= C1" severity failure;
    assert S3 = '1' report "S3 init from C1 failed" severity failure;
    report "BIT_CONV_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("BIT_CONV_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn time_conversion_actual_is_decoded_as_time() {
    // Physical `time` signals are 64-bit scalars; they must decode as TimeFs
    // so `complex_scalar(S3)` with `S3 : time` binds to a time formal.
    let src = r#"
entity model is
  port (F1: out integer := 3; F3: in integer);
end;
architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "F3 bad" severity failure;
    wait;
  end process;
end;
entity tb is end;
architecture a of tb is
  constant C1 : time := 3 ns;
  function complex_scalar(s : time) return integer is
  begin
    return 3;
  end;
  function scalar_complex(s : integer) return time is
  begin
    return C1;
  end;
  component model1
    port (F1: out integer; F3: in integer);
  end component;
  for T1 : model1 use entity work.model(model);
  signal S1 : time;
  signal S3 : time := C1;
begin
  T1: model1 port map (scalar_complex(F1) => S1, F3 => complex_scalar(S3));
  process
  begin
    wait for 1 ns;
    assert S1 = 3 ns report "S1 not 3 ns" severity failure;
    report "TIME_CONV_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("TIME_CONV_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn character_port_actual_compares_equal_to_char_literal() {
    // Character ports decode as Enum(idx, "'@'"); the literal is SimVal::Str("@").
    let src = r#"
entity sub is
  port (c : in character);
end;
architecture a of sub is
begin
  process
  begin
    wait for 1 ns;
    assert c = '@' report "char port /= '@'" severity failure;
    report "CHAR_EQ_OK";
    wait;
  end process;
end;
entity tb is end;
architecture a of tb is
  signal s : character := '@';
begin
  u: entity work.sub port map (c => s);
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("CHAR_EQ_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn severity_enum_literal_in_generic_map() {
    // `NOTE` must const-eval in a generic map, not leave the formal at pos 0 by luck.
    let src = r#"
entity sub is
  generic (g : severity_level);
end;
architecture a of sub is
begin
  process
  begin
    wait for 1 ns;
    assert g = NOTE report "g /= NOTE" severity failure;
    assert severity_level'pos(g) = 0 report "pos(g) /= 0" severity failure;
    report "NOTE_GENERIC_OK";
    wait;
  end process;
end;
entity tb is end;
architecture a of tb is
begin
  u: entity work.sub generic map (NOTE);
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("NOTE_GENERIC_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn concurrent_assert_preserves_report_and_note_severity() {
    // tc898 pattern: config spec with no generic map aspect, inst generic map (6),
    // child concurrent `assert NOT(g=6) report PASSED severity NOTE`.
    // Dropping severity would fire the passing assert as ERROR.
    let src = r#"
entity sub is
  generic (g : integer := 1);
end;
architecture a of sub is
begin
  assert NOT(g = 6)
    report "CONC_GENERIC_OK"
    severity NOTE;
  assert (g = 6)
    report "wrong generic value"
    severity ERROR;
end;
entity tb is end;
architecture a of tb is
  component ic_socket
    generic (g : integer := 5);
  end component;
  for instance : ic_socket use entity work.sub(a);
begin
  instance : ic_socket generic map (6);
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("CONC_GENERIC_OK")),
        "lines={lines:?}"
    );
    assert!(
        lines.iter().all(|l| !l.contains("wrong generic value")),
        "lines={lines:?}"
    );
}

#[test]
fn record_function_actual_in_generic_map() {
    // IntegerToRec returns a positional aggregate that must become a record
    // so field access `gc2.ch` works (tc742).
    let src = r#"
package p is
  type rec is record
    ch : character;
    int : integer;
    re : real;
    bo : boolean;
  end record;
  type arr is array (1 to 5) of integer;
end;
use work.p.all;
entity sub is
  generic (gc1 : arr; gc2 : rec; gc3 : boolean);
end;
architecture a of sub is
begin
  process
  begin
    wait for 1 ns;
    assert gc1 = (1,2,3,4,5) report "gc1 bad" severity failure;
    assert gc2.ch = 'a' report "gc2.ch bad" severity failure;
    assert gc2.int = 33 report "gc2.int bad" severity failure;
    assert gc2.re = 0.1234 report "gc2.re bad" severity failure;
    assert gc2.bo report "gc2.bo bad" severity failure;
    assert gc3 report "gc3 bad" severity failure;
    report "REC_GENERIC_OK";
    wait;
  end process;
end;
use work.p.all;
entity tb is end;
use work.p.all;
architecture a of tb is
  function BoolToArr(bin : boolean) return arr is
  begin
    if bin then return (1,2,3,4,5); else return (9,8,7,6,5); end if;
  end;
  function IntegerToRec(iin : integer) return rec is
  begin
    return ('a',33,0.1234,TRUE);
  end;
  function BitToBool(bin : bit) return boolean is
  begin
    return bin = '1';
  end;
  component c
    generic (dgc1 : arr; dgc2 : rec; dgc3 : boolean);
  end component;
  for u1 : c use entity work.sub(a)
    generic map (dgc1, dgc2, dgc3);
begin
  u1 : c generic map (BoolToArr(TRUE), IntegerToRec(1234), BitToBool('1'));
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("REC_GENERIC_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn subelement_generic_map_assembles_array() {
    // `gB(1) => ..., gB(2) => ...` must build an array with bounds 1 to 2 (vests37/tc1781).
    let src = r#"
package p is
  type info is record
    st : integer;
    lvd : real;
  end record;
  type stuff is array (1 to 2) of info;
end;
use work.p.all;
entity sub is
  generic (gB : stuff := ((9, 9.0), (8, 8.0)));
end;
architecture a of sub is
begin
  process
  begin
    wait for 1 ns;
    assert gB = ((123, 456.7), (890, 135.7)) report "gB aggregate bad" severity failure;
    assert gB(1).st = 123 report "gB(1).st bad" severity failure;
    assert gB(2).lvd = 135.7 report "gB(2).lvd bad" severity failure;
    report "SUBELEM_GENERIC_OK";
    wait;
  end process;
end;
use work.p.all;
entity tb is end;
use work.p.all;
architecture a of tb is
begin
  u: entity work.sub generic map (gB(1) => (123, 456.7), gB(2) => (890, 135.7));
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("SUBELEM_GENERIC_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn unconstrained_array_port_inherits_actual_bounds() {
    // Unconstrained String / bit_vector formals must take the actual's length (vests32 P9/PA).
    let src = r#"
entity sub is
  port (
    p9 : in string;
    pa : in bit_vector
  );
end;
architecture a of sub is
begin
  process
  begin
    wait for 1 ns;
    assert p9'length = 16 report "p9 length" severity failure;
    assert p9 = "abcdefghijklmnop" report "p9 val" severity failure;
    assert pa'length = 16 report "pa length" severity failure;
    assert pa = B"1010101010101010" report "pa val" severity failure;
    report "UNCONSTR_PORT_OK";
    wait;
  end process;
end;
entity tb is end;
architecture a of tb is
  subtype string16 is string(1 to 16);
  subtype bv16 is bit_vector(1 to 16);
  signal s9 : string16 := "abcdefghijklmnop";
  signal sa : bv16 := B"1010101010101010";
begin
  u: entity work.sub port map (p9 => s9, pa => sa);
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("UNCONSTR_PORT_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn string_port_preserves_spaces_in_actual() {
    // `enum_index_from_literal` used to `trim()` one-char strings, so spaces
    // in `"16 characters OK"` became NULs (vests32 / tc1785).
    let src = r#"
entity sub is
  port (p9 : in string);
end;
architecture a of sub is
begin
  process
  begin
    wait for 1 ns;
    assert p9'length = 16 report "p9 length" severity failure;
    assert p9 = "16 characters OK" report "p9 spaced string" severity failure;
    report "SPACED_STRING_OK";
    wait;
  end process;
end;
entity tb is end;
architecture a of tb is
  subtype string16 is string(1 to 16);
  signal s9 : string16 := "16 characters OK";
begin
  u: entity work.sub port map (p9 => s9);
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("SPACED_STRING_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn vector_constant_low_high_in_generic_map() {
    // tc917: `generic map (reg'low, real(reg'high))` on a downto bit_vector.
    // Use 7 downto 4 so an unset formal (0) cannot masquerade as 'low.
    let src = r#"
entity sub is
  generic (i_generic : integer; h_generic : integer; r_generic : real);
end;
architecture a of sub is
begin
  process
  begin
    wait for 1 ns;
    assert i_generic = 4 report "i_generic" severity failure;
    assert h_generic = 7 report "h_generic" severity failure;
    assert r_generic = 7.0 report "r_generic" severity failure;
    report "ATTR_GENERIC_OK";
    wait;
  end process;
end;
entity tb is
  subtype register4 is bit_vector(7 downto 4);
  constant reg : register4 := B"1010";
end;
architecture a of tb is
begin
  u: entity work.sub generic map (reg'low, reg'high, real(reg'high));
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("ATTR_GENERIC_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn omitted_component_generic_uses_default() {
    // tc1782: omitted component generic uses the component default, which
    // must override a different entity default under default binding.

    // tc1782-like: component generic has a default, inst omits it, config spec binds entity.
    let src = r#"
package p is
  type info is record
    st : integer;
    lvd : real;
  end record;
  type stuff is array (1 to 2) of info;
end;
use work.p.all;
entity sub is
  generic (gB : stuff);
end;
architecture a of sub is
begin
  process
  begin
    wait for 1 ns;
    assert gB(1).st = 1 report "default gB(1).st" severity failure;
    assert gB(2).lvd = 4.0 report "default gB(2).lvd" severity failure;
    report "DEFAULT_GENERIC_OK";
    wait;
  end process;
end;
use work.p.all;
entity tb is end;
use work.p.all;
architecture a of tb is
  component c
    generic (gB : stuff := ((1, 2.0), (3, 4.0)));
  end component;
  for u1 : c use entity work.sub(a);
begin
  u1 : c generic map ();
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("DEFAULT_GENERIC_OK")),
        "lines={lines:?}"
    );
}

#[test]
fn local_enum_homograph_is_not_hidden_by_use_clause() {
    // tc938: local `constant x : rgb := red` must win over package
    // `constant x : color := green` after `use work.pkg.all`.
    let src = r#"
package pkg is
  type color is (red, white, green, blue);
  constant x : color := green;
end;
entity tb is end;
architecture a of tb is
  type rgb is (red, green, blue);
  constant x : rgb := red;
  use work.pkg.all;
  procedure xxx is
  begin
    assert (x = red) report "x /= red" severity failure;
    report "HOMOGRAPH_OK";
  end xxx;
begin
  xxx;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("HOMOGRAPH_OK")),
        "lines={lines:?}"
    );
}

/// VESTS tc415: a conversion function whose result is a 1-D boolean array
/// must initialize the out/inout actuals S1/S2, and those actuals must
/// compare equal to the `(others => true)` constant (elements decode as Bool).
#[test]
fn conversion_init_boolean_array_out_actual() {
    let src = r#"
entity model is
  port (
    F1: out   integer := 3;
    F2: inout integer := 3;
    F3: in    integer
  );
end model;

architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "wrong initialization of F3 through type conversion" severity failure;
    assert F2 = 3 report "wrong initialization of F2 through type conversion" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;

architecture a of tb is
  type boolean_cons_vector is array (15 downto 0) of boolean;
  constant C1 : boolean_cons_vector := (others => true);

  function complex_scalar(s : boolean_cons_vector) return integer is
  begin
    return 3;
  end complex_scalar;

  function scalar_complex(s : integer) return boolean_cons_vector is
  begin
    return C1;
  end scalar_complex;

  component model1
    port (
      F1: out   integer;
      F2: inout integer;
      F3: in    integer
    );
  end component;

  for T1 : model1 use entity work.model(model);

  signal S1 : boolean_cons_vector;
  signal S2 : boolean_cons_vector;
  signal S3 : boolean_cons_vector := C1;
begin
  T1: model1
    port map (
      scalar_complex(F1) => S1,
      scalar_complex(F2) => complex_scalar(S2),
      F3 => complex_scalar(S3)
    );
  process
  begin
    wait for 1 ns;
    assert S1(15) report "S1(15) not true after formal conversion" severity failure;
    assert S1 = C1 report "S1 not initialized through formal conversion" severity failure;
    assert S2 = C1 report "S2 not initialized through inout formal conversion" severity failure;
    report "BOOL_ARRAY_OUT_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("BOOL_ARRAY_OUT_OK")),
        "lines={lines:?}"
    );
}

/// VESTS tc429: IN conversion of a 2-D array actual (`array (row, column)`)
/// must initialize formal F3 (and F2) through `complex_scalar`.
#[test]
fn conversion_init_2d_array_in_formal() {
    let src = r#"
entity model is
  port (
    F1: out   integer := 3;
    F2: inout integer := 3;
    F3: in    integer
  );
end model;

architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "wrong initialization of F3 through type conversion" severity failure;
    assert F2 = 3 report "wrong initialization of F2 through type conversion" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;

architecture a of tb is
  type column is range 1 to 2;
  type row is range 1 to 8;
  type s2boolean_cons_vector is array (row, column) of boolean;
  constant C1 : s2boolean_cons_vector := (others => (others => true));

  function complex_scalar(s : s2boolean_cons_vector) return integer is
  begin
    return 3;
  end complex_scalar;

  function scalar_complex(s : integer) return s2boolean_cons_vector is
  begin
    return C1;
  end scalar_complex;

  component model1
    port (
      F1: out   integer;
      F2: inout integer;
      F3: in    integer
    );
  end component;

  for T1 : model1 use entity work.model(model);

  signal S1 : s2boolean_cons_vector;
  signal S2 : s2boolean_cons_vector;
  signal S3 : s2boolean_cons_vector := C1;
begin
  T1: model1
    port map (
      scalar_complex(F1) => S1,
      scalar_complex(F2) => complex_scalar(S2),
      F3 => complex_scalar(S3)
    );
  process
  begin
    wait for 1 ns;
    assert S1 = C1 report "S1 not initialized through formal conversion" severity failure;
    assert S2 = C1 report "S2 not initialized through inout formal conversion" severity failure;
    report "ARRAY_2D_IN_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("ARRAY_2D_IN_OK")),
        "lines={lines:?}"
    );
}

/// VESTS tc454/tc455: a 1-D bit / bit_vector actual initialized through a
/// conversion function must compare equal to `(others => '0')` (LogicVec vs OthersLogic).
#[test]
fn conversion_init_bit_vector_others_equal() {
    let src = r#"
entity model is
  port (
    F1: out   integer := 3;
    F2: inout integer := 3;
    F3: in    integer
  );
end model;

architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "wrong initialization of F3 through type conversion" severity failure;
    assert F2 = 3 report "wrong initialization of F2 through type conversion" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;

architecture a of tb is
  type byte is array (0 to 7) of bit;
  constant C77 : byte := (others => '0');

  function complex_scalar(s : byte) return integer is
  begin
    return 3;
  end complex_scalar;

  function scalar_complex(s : integer) return byte is
  begin
    return C77;
  end scalar_complex;

  component model1
    port (
      F1: out   integer;
      F2: inout integer;
      F3: in    integer
    );
  end component;

  for T1 : model1 use entity work.model(model);

  signal S1 : byte;
  signal S2 : byte;
  signal S3 : byte := C77;
begin
  T1: model1
    port map (
      scalar_complex(F1) => S1,
      scalar_complex(F2) => complex_scalar(S2),
      F3 => complex_scalar(S3)
    );
  process
  begin
    wait for 1 ns;
    assert S1 = C77 report "S1 not initialized through formal conversion" severity failure;
    assert S2 = C77 report "S2 not initialized through inout formal conversion" severity failure;
    report "BIT_VEC_OTHERS_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("BIT_VEC_OTHERS_OK")),
        "lines={lines:?}"
    );
}

/// VESTS tc430: 2-D `array (row, column) of bit` actuals must compare equal
/// to `(others => (others => '1'))`.
#[test]
fn conversion_init_2d_bit_others_equal() {
    let src = r#"
entity model is
  port (
    F1: out   integer := 3;
    F2: inout integer := 3;
    F3: in    integer
  );
end model;

architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "wrong initialization of F3 through type conversion" severity failure;
    assert F2 = 3 report "wrong initialization of F2 through type conversion" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;

architecture a of tb is
  type column is range 1 to 2;
  type row is range 1 to 8;
  type s2bit_cons_vector is array (row, column) of bit;
  constant C1 : s2bit_cons_vector := (others => (others => '1'));

  function complex_scalar(s : s2bit_cons_vector) return integer is
  begin
    return 3;
  end complex_scalar;

  function scalar_complex(s : integer) return s2bit_cons_vector is
  begin
    return C1;
  end scalar_complex;

  component model1
    port (
      F1: out   integer;
      F2: inout integer;
      F3: in    integer
    );
  end component;

  for T1 : model1 use entity work.model(model);

  signal S1 : s2bit_cons_vector;
  signal S2 : s2bit_cons_vector;
  signal S3 : s2bit_cons_vector := C1;
begin
  T1: model1
    port map (
      scalar_complex(F1) => S1,
      scalar_complex(F2) => complex_scalar(S2),
      F3 => complex_scalar(S3)
    );
  process
  begin
    wait for 1 ns;
    assert S1 = C1 report "S1 not initialized through formal conversion" severity failure;
    assert S2 = C1 report "S2 not initialized through inout formal conversion" severity failure;
    report "BIT_2D_OTHERS_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("BIT_2D_OTHERS_OK")),
        "lines={lines:?}"
    );
}

/// VESTS tc452: IN conversion of a custom enum subtype (`binary` of `four_value`)
/// must initialize F3, encoding `'0'` with the base type's variant index.
#[test]
fn conversion_init_enum_subtype_uses_base_layout() {
    let src = r#"
entity model is
  port (
    F1: out   integer := 3;
    F2: inout integer := 3;
    F3: in    integer
  );
end model;

architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "wrong initialization of F3 through type conversion" severity failure;
    assert F2 = 3 report "wrong initialization of F2 through type conversion" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;

architecture a of tb is
  type four_value is ('Z', '0', '1', 'X');
  subtype binary is four_value range '0' to '1';
  constant C77 : binary := '0';

  function complex_scalar(s : binary) return integer is
  begin
    return 3;
  end complex_scalar;

  function scalar_complex(s : integer) return binary is
  begin
    return C77;
  end scalar_complex;

  component model1
    port (
      F1: out   integer;
      F2: inout integer;
      F3: in    integer
    );
  end component;

  for T1 : model1 use entity work.model(model);

  signal S1 : binary;
  signal S2 : binary;
  signal S3 : binary := C77;
begin
  T1: model1
    port map (
      scalar_complex(F1) => S1,
      scalar_complex(F2) => complex_scalar(S2),
      F3 => complex_scalar(S3)
    );
  process
  begin
    wait for 1 ns;
    assert S1 = C77 report "S1 not initialized through formal conversion" severity failure;
    assert S2 = C77 report "S2 not initialized through inout formal conversion" severity failure;
    report "ENUM_SUBTYPE_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("ENUM_SUBTYPE_OK")),
        "lines={lines:?}"
    );
}

/// VESTS tc453: a positional aggregate of a custom enum vector must be
/// encoded with that enum's variant index, not the Logic9 ordinal
/// (`four_value` `'1'` is 2, not 3/`'X'`).
#[test]
fn conversion_init_custom_enum_vector_positional() {
    let src = r#"
entity model is
  port (
    F1: out   integer := 3;
    F2: inout integer := 3;
    F3: in    integer
  );
end model;

architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "wrong initialization of F3 through type conversion" severity failure;
    assert F2 = 3 report "wrong initialization of F2 through type conversion" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;

architecture a of tb is
  type four_value is ('Z', '0', '1', 'X');
  type four_value_vector is array (natural range <>) of four_value;
  constant C77 : four_value_vector := ('1', '0', '1', '0');

  function complex_scalar(s : four_value_vector) return integer is
  begin
    return 3;
  end complex_scalar;

  function scalar_complex(s : integer) return four_value_vector is
  begin
    return C77;
  end scalar_complex;

  component model1
    port (
      F1: out   integer;
      F2: inout integer;
      F3: in    integer
    );
  end component;

  for T1 : model1 use entity work.model(model);

  signal S1 : four_value_vector(0 to 3);
  signal S2 : four_value_vector(0 to 3);
  signal S3 : four_value_vector(0 to 3) := C77;
begin
  T1: model1
    port map (
      scalar_complex(F1) => S1,
      scalar_complex(F2) => complex_scalar(S2),
      F3 => complex_scalar(S3)
    );
  process
  begin
    wait for 1 ns;
    assert S1 = C77 report "S1 not initialized through formal conversion" severity failure;
    assert S2 = C77 report "S2 not initialized through inout formal conversion" severity failure;
    report "ENUM_VEC_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("ENUM_VEC_OK")),
        "lines={lines:?}"
    );
}

/// VESTS tc457: the same conversion-init equality for an array of a
/// resolved subtype of a custom enum (`resolution14 four_value`).
#[test]
fn conversion_init_resolved_enum_vector() {
    let src = r#"
entity model is
  port (
    F1: out   integer := 3;
    F2: inout integer := 3;
    F3: in    integer
  );
end model;

architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "wrong initialization of F3 through type conversion" severity failure;
    assert F2 = 3 report "wrong initialization of F2 through type conversion" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;

architecture a of tb is
  type four_value is ('Z', '0', '1', 'X');
  type four_value_vector is array (natural range <>) of four_value;
  function resolution14(i : four_value_vector) return four_value is
    variable temp : four_value := 'Z';
  begin
    return temp;
  end resolution14;
  subtype four_value_state is resolution14 four_value;
  type state_vector is array (natural range <>) of four_value_state;
  constant C63 : state_vector := ('Z', 'Z', 'Z', 'Z');

  function complex_scalar(s : state_vector) return integer is
  begin
    return 3;
  end complex_scalar;

  function scalar_complex(s : integer) return state_vector is
  begin
    return C63;
  end scalar_complex;

  component model1
    port (
      F1: out   integer;
      F2: inout integer;
      F3: in    integer
    );
  end component;

  for T1 : model1 use entity work.model(model);

  signal S1 : state_vector(0 to 3);
  signal S2 : state_vector(0 to 3);
  signal S3 : state_vector(0 to 3) := C63;
begin
  T1: model1
    port map (
      scalar_complex(F1) => S1,
      scalar_complex(F2) => complex_scalar(S2),
      F3 => complex_scalar(S3)
    );
  process
  begin
    wait for 1 ns;
    assert S1 = C63 report "S1 not initialized through formal conversion" severity failure;
    assert S2 = C63 report "S2 not initialized through inout formal conversion" severity failure;
    report "RESOLVED_ENUM_VEC_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("RESOLVED_ENUM_VEC_OK")),
        "lines={lines:?}"
    );
}

/// VESTS tc431: formal conversion to a constrained 2-D character array.
#[test]
fn conversion_init_2d_char_cons_vector() {
    let src = r#"
entity model is
  port (
    F1: out   integer := 3;
    F2: inout integer := 3;
    F3: in    integer
  );
end model;

architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "wrong initialization of F3 through type conversion" severity failure;
    assert F2 = 3 report "wrong initialization of F2 through type conversion" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;

architecture a of tb is
  type column is range 1 to 2;
  type row is range 1 to 8;
  type s2char_cons_vector is array (row, column) of character;
  constant C1 : s2char_cons_vector := (others => (others => 's'));

  function complex_scalar(s : s2char_cons_vector) return integer is
  begin
    return 3;
  end complex_scalar;

  function scalar_complex(s : integer) return s2char_cons_vector is
  begin
    return C1;
  end scalar_complex;

  component model1
    port (
      F1: out   integer;
      F2: inout integer;
      F3: in    integer
    );
  end component;

  for T1 : model1 use entity work.model(model);

  signal S1 : s2char_cons_vector;
  signal S2 : s2char_cons_vector;
  signal S3 : s2char_cons_vector := C1;
begin
  T1: model1
    port map (
      scalar_complex(F1) => S1,
      scalar_complex(F2) => complex_scalar(S2),
      F3 => complex_scalar(S3)
    );
  process
  begin
    wait for 1 ns;
    assert S1 = C1 report "S1 not initialized through formal conversion" severity failure;
    assert S2 = C1 report "S2 not initialized through inout formal conversion" severity failure;
    report "CHAR_2D_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("CHAR_2D_OK")),
        "lines={lines:?}"
    );
}

/// VESTS tc440: formal conversion of a record of constrained 2-D arrays.
#[test]
fn conversion_init_record_of_2d_arrays() {
    let src = r#"
entity model is
  port (
    F1: out   integer := 3;
    F2: inout integer := 3;
    F3: in    integer
  );
end model;

architecture model of model is
begin
  process
  begin
    wait for 1 ns;
    assert F3 = 3 report "wrong initialization of F3 through type conversion" severity failure;
    assert F2 = 3 report "wrong initialization of F2 through type conversion" severity failure;
    wait;
  end process;
end;

entity tb is
end tb;

architecture a of tb is
  type column is range 1 to 2;
  type row is range 1 to 8;
  type s2boolean_cons_vector is array (row, column) of boolean;
  type s2bit_cons_vector is array (row, column) of bit;
  type s2char_cons_vector is array (row, column) of character;
  type s2integer_cons_vector is array (row, column) of integer;
  type record_2cons_array is record
    a: s2boolean_cons_vector;
    b: s2bit_cons_vector;
    c: s2char_cons_vector;
    e: s2integer_cons_vector;
  end record;

  constant C1 : boolean := true;
  constant C2 : bit := '1';
  constant C3 : character := 's';
  constant C5 : integer := 3;
  constant C41 : s2boolean_cons_vector := (others => (others => C1));
  constant C42 : s2bit_cons_vector := (others => (others => C2));
  constant C43 : s2char_cons_vector := (others => (others => C3));
  constant C45 : s2integer_cons_vector := (others => (others => C5));
  constant C52 : record_2cons_array := (C41, C42, C43, C45);

  function complex_scalar(s : record_2cons_array) return integer is
  begin
    return 3;
  end complex_scalar;
  function scalar_complex(s : integer) return record_2cons_array is
  begin
    return C52;
  end scalar_complex;

  component model1
    port (
      F1: out   integer;
      F2: inout integer;
      F3: in    integer
    );
  end component;
  for T1 : model1 use entity work.model(model);

  signal S1 : record_2cons_array;
  signal S2 : record_2cons_array;
  signal S3 : record_2cons_array := C52;
begin
  T1: model1
    port map (
      scalar_complex(F1) => S1,
      scalar_complex(F2) => complex_scalar(S2),
      F3 => complex_scalar(S3)
    );
  process
  begin
    wait for 1 ns;
    assert S1 = C52 report "S1 record conversion failed" severity failure;
    assert S2 = C52 report "S2 record conversion failed" severity failure;
    report "RECORD_2D_OK";
    wait;
  end process;
end;
"#;
    let (code, errs, lines) = run_sim(src, "tb", 10);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("RECORD_2D_OK")),
        "lines={lines:?}"
    );
}
