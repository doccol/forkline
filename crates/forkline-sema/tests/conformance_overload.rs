use forkline_base::SourceDb;
use forkline_sema::SemaWorkspace;

fn error_codes(src: &str) -> Vec<String> {
    let mut db = SourceDb::new();
    let fid = db.add_file("t.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags);
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    ws.diags
        .items()
        .iter()
        .map(|d| d.code.to_string())
        .collect()
}

#[test]
fn textio_file_write_string_is_legal() {
    let src = r#"
use std.textio.all;
entity e is end;
architecture a of e is
begin
  process
  begin
    write(output, "ok" & LF);
    write(OUTPUT, integer'image(1));
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn to_string_real_format_string_is_legal() {
    let src = r#"
entity e is end;
architecture a of e is
  signal r : real := 1.5;
begin
  process
    variable s : string(1 to 8);
  begin
    s := to_string(r, "%f");
    s := to_string(1.5, "%a");
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn implicit_logical_ops_on_user_bit_and_boolean_arrays_are_legal() {
    let src = r#"
entity e is end;
architecture a of e is
  type b4 is array (1 to 4) of boolean;
  type k4 is array (0 to 3) of bit;
  constant T : boolean := true;
  constant F : boolean := false;
begin
  process
  begin
    assert (b4'(T,T,F,F) and  b4'(T,F,T,F)) = b4'(T,F,F,F);
    assert (b4'(T,T,F,F) or   b4'(T,F,T,F)) = b4'(T,T,T,F);
    assert (b4'(T,T,F,F) nand b4'(T,F,T,F)) = b4'(F,T,T,T);
    assert (b4'(T,T,F,F) nor  b4'(T,F,T,F)) = b4'(F,F,F,T);
    assert (b4'(T,T,F,F) xor  b4'(T,F,T,F)) = b4'(F,T,T,F);
    assert (b4'(T,T,F,F) xnor b4'(T,F,T,F)) = b4'(T,F,F,T);
    assert (k4'('1','1','0','0') and k4'('1','0','1','0')) = k4'('1','0','0','0');
    assert (not k4'('1','1','0','0')) = k4'('0','0','1','1');
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn record_field_formals_in_call_are_legal() {
    let src = r#"
entity e is end;
architecture a of e is
  type rec is record x, y : integer; end record;
  function func (r : rec) return integer is begin return r.x + r.y; end function;
  procedure update (r : out rec) is begin r.x := 1; r.y := 2; end procedure;
begin
  process
    variable a, b : integer;
  begin
    assert func(r.x => 1, r.y => 2) = 3;
    update(r.x => a, r.y => b);
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn indexed_and_slice_formals_in_call_are_legal() {
    let src = r#"
entity e is end;
architecture a of e is
  type i2 is array (1 to 2) of integer;
  type i22 is array (1 to 2, 1 to 2) of integer;
  type i2i2 is array (1 to 2) of i2;
  procedure proc (signal x : inout bit_vector) is begin end procedure;
  procedure pvec (p : inout i2) is begin end procedure;
  procedure p2d (p : inout i22) is begin end procedure;
  procedure pnested (p : inout i2i2) is begin end procedure;
  procedure pslice (constant a : bit_vector(3 downto 0)) is begin end procedure;
  procedure asgn (signal o : out bit_vector) is begin end procedure;
  signal s : bit := '0';
  signal o : bit_vector(1 downto 0);
begin
  process
    variable v1, v2 : integer;
    variable v22 : i22;
    variable vn : i2i2;
    variable e11 : integer;
  begin
    proc(x(0) => s);
    pvec(p(1) => v2, p(2) => v1);
    p2d(p(1,1) => e11, p(1,2) => e11, p(2,1) => e11, p(2,2) => e11);
    pnested(p(1)(1) => e11, p(1)(2) => e11, p(2)(1) => e11, p(2)(2) => e11);
    pslice(a(1 downto 0) => "11", a(3 downto 2) => (others => '0'));
    asgn(o(1) => s, o(0) => s);
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn conversion_formals_in_call_are_legal() {
    let src = r#"
entity e is end;
architecture a of e is
  type type_t is range 0 to integer'high;
  procedure p2 (variable t : out type_t) is begin t := 1; end procedure;
  procedure p1 (a : in integer; b : out integer) is begin b := a; end procedure;
  function f1 (i : in integer) return real is begin return 10.0; end function;
begin
  process
    variable n : natural := 12;
    variable x : real := 1.0;
  begin
    p2(integer(t) => n);
    p1(10, f1(b) => x);
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn unknown_record_field_formal_is_rejected() {
    let src = r#"
entity e is end;
architecture a of e is
  type rec is record x, y : integer; end record;
  function func (r : rec) return integer is begin return r.x + r.y; end function;
begin
  process
  begin
    assert func(r.x => 1, r.z => 2) = 3;
    wait;
  end process;
end;
"#;
    assert!(!error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn conversion_formal_pair_is_legal() {
    // VESTS tc154: F1(b) => F2(x) is a pair of conversion functions.
    let src = r#"
package pkg is
  procedure p1 (a : in integer; b : inout integer);
  function f1 (i1 : in integer) return real;
  function f2 (i2 : in real) return integer;
end;
package body pkg is
  procedure p1 (a : in integer; b : inout integer) is
  begin
    b := a;
  end;
  function f1 (i1 : in integer) return real is
  begin
    return 10.0;
  end;
  function f2 (i2 : in real) return integer is
  begin
    return 10;
  end;
end;

use work.pkg.all;
entity e is end;
architecture a of e is
begin
  pr : process
    variable x : real := 1.0;
  begin
    p1 (10, f1(b) => f2(x));
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn whole_and_subelement_formal_together_is_rejected() {
    let src = r#"
entity e is end;
architecture a of e is
  type rec is record x, y : integer; end record;
  function func (r : rec) return integer is begin return r.x + r.y; end function;
begin
  process
    variable v : rec;
  begin
    assert func(r => v, r.x => 1) = 3;
    wait;
  end process;
end;
"#;
    assert!(!error_codes(src).is_empty(), "{:?}", error_codes(src));
}
