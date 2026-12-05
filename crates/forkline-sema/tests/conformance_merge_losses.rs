//! Semantic checks restored after the conformance merge:
//! gna issue2179, issue25, issue2477, and tc271.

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
    ws.diags.items().iter().map(|d| d.code.to_string()).collect()
}

#[test]
fn others_on_unconstrained_record_port_field_is_legal() {
    // issue1191 / pre-bac4c59: `others` on an unconstrained array field of an
    // unconstrained record port is legal under the same analysis as issue2179.
    let ok_port = r#"
package pkg is
  type rec is record
    elem : bit_vector;
  end record;
end;
entity t is
  port (p : out work.pkg.rec);
end;
architecture a of t is
begin
  p.elem <= (others => '0');
end;
"#;
    let c = error_codes(ok_port);
    assert!(
        !c.iter().any(|c| c == "E_AGGREGATE"),
        "record-port field must allow others: {c:?}"
    );
    assert!(c.is_empty(), "{c:?}");

    let ok = r#"
package pkg is
  type rec is record
    elem : bit_vector;
  end record;
end;
entity t is end;
architecture a of t is
  signal s1 : work.pkg.rec(elem(3 downto 0));
begin
  s1.elem <= (others => '0');
end;
"#;
    let c = error_codes(ok);
    assert!(
        !c.iter().any(|c| c == "E_AGGREGATE"),
        "constrained field must allow others: {c:?}"
    );
    assert!(c.is_empty(), "{c:?}");
}

#[test]
fn wrong_physical_unit_in_subprogram_default_rejected() {
    // issue25: `sec` is TIME, not a unit of T_ANGEL.
    let bad = r#"
package pkg is
  type T_ANGEL is range 0 to integer'high
    units
      second;
      minute = 60 second;
      deg = 60 minute;
    end units;
  function test1(Phase : T_ANGEL := 10 sec) return T_ANGEL;
end;
"#;
    let c = error_codes(bad);
    assert!(!c.is_empty(), "{c:?}");
    assert!(
        c.iter().any(|c| c == "E_TYPE_MISMATCH" || c == "E_NO_OVERLOAD"),
        "{c:?}"
    );

    let ok = r#"
package pkg is
  type T_ANGEL is range 0 to integer'high
    units
      second;
      minute = 60 second;
      deg = 60 minute;
    end units;
  function test1(Phase : T_ANGEL := 10 second) return T_ANGEL;
end;
package body pkg is
  function test1(Phase : T_ANGEL := 10 second) return T_ANGEL is
  begin
    return Phase + 1.0 deg;
  end;
end;
"#;
    let c = error_codes(ok);
    assert!(c.is_empty(), "{c:?}");
}

#[test]
fn record_element_constraint_on_constrained_array_is_legal() {
    // gna issue2477 repro5: `memmap_t (open) (name(1 to 4))`.
    let src = r#"
entity t is end;
architecture a of t is
  type mm_element_t is record
    name : string;
    base : bit_vector(31 downto 0);
    size : bit_vector(31 downto 0);
  end record;
  type memmap_t is array (0 to 2) of mm_element_t;
  subtype memmap_s is memmap_t (open) (name(1 to 4));
  constant top: memmap_s := (
    0 => ("null", 32x"0", 32x"0"),
    1 => ("reg1", 32x"0", 32x"1000"),
    2 => ("reg2", 32x"1000", 32x"480")
  );
begin
  assert top(0).name = "null";
end;
"#;
    let c = error_codes(src);
    assert!(
        !c.iter().any(|c| c == "E_INDEX_CONSTRAINED"),
        "{c:?}"
    );
    assert!(c.is_empty(), "{c:?}");
}

#[test]
fn physical_secondary_unit_outside_type_range_rejected() {
    // tc271: SEC2 = 36 SEC1 = 216, outside range 1 to 6.
    let bad = r#"
entity t is end;
architecture a of t is
  type GLORIA is range 1 to 6
    units
      PRIM;
      SEC1 = 6 PRIM;
      SEC2 = 36 SEC1;
    end units;
begin
end;
"#;
    let c = error_codes(bad);
    assert!(c.iter().any(|c| c == "E_PHYSICAL_UNIT"), "{c:?}");

    let ok = r#"
entity t is end;
architecture a of t is
  type ok is range 1 to 6
    units
      PRIM;
      SEC1 = 6 PRIM;
    end units;
begin
end;
"#;
    let c = error_codes(ok);
    assert!(!c.iter().any(|c| c == "E_PHYSICAL_UNIT"), "{c:?}");

    // tc279: a secondary unit may sit below the low bound of the range.
    let below = r#"
entity t is end;
architecture a of t is
  type T is range 5 to 500
    units
      I;
      J = 2 I;
    end units;
begin
end;
"#;
    let c = error_codes(below);
    assert!(!c.iter().any(|c| c == "E_PHYSICAL_UNIT"), "{c:?}");
    assert!(c.is_empty(), "{c:?}");
}

#[test]
fn component_port_of_generic_type_accepts_actual() {
    // genpack17: formal `p.t` is a generic type.
    let genpack = r#"
package adder is
  generic (type t);
end package;
entity top is end;
architecture a of top is
  component sub is
    generic (package p is new work.adder generic map (<>));
    port (x : in p.t; z : out p.t);
  end component;
  signal xr, zr : real := 0.0;
  package real_adder is new work.adder generic map (real);
begin
  u1: sub generic map (real_adder) port map (xr, zr);
end;
"#;
    let c = error_codes(genpack);
    assert!(!c.iter().any(|c| c == "E_TYPE_MISMATCH"), "{c:?}");
    assert!(c.is_empty(), "{c:?}");

    // gentype9: bare generic type formal.
    let gentype = r#"
entity top is end;
architecture a of top is
  component sub is
    generic (type t);
    port (cx : in t; cz : out t);
  end component;
  signal xi, zi : integer := 0;
begin
  u1: sub generic map (integer) port map (xi, zi);
end;
"#;
    let c = error_codes(gentype);
    assert!(!c.iter().any(|c| c == "E_TYPE_MISMATCH"), "{c:?}");
    assert!(c.is_empty(), "{c:?}");

    let bad = r#"
entity top is end;
architecture a of top is
  component sub is
    port (x : in integer);
  end component;
  signal xr : real := 0.0;
begin
  u1: sub port map (xr);
end;
"#;
    let c = error_codes(bad);
    assert!(c.iter().any(|c| c == "E_TYPE_MISMATCH"), "{c:?}");
}
