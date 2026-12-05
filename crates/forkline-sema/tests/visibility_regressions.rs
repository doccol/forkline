//! M27 Phase 3 — Sema Visibility, Library Scoping & Overload Regression Suite
//!
//! Maps each regression test to its M27 plan item:
//! - 3.5: `m27_3_5_use_without_all_does_not_import_items_and_homograph_clash_hides`
//! - 3.6: `m27_3_6_packages_scoped_by_library_do_not_collide`
//! - 3.8: `m27_3_8_ambiguous_write_string_vs_bit_vector_reported`

use forkline_base::SourceDb;
use forkline_sema::SemaWorkspace;

fn analyze_libs(files: &[(&str, &str, &str)]) -> SemaWorkspace {
    let mut db = SourceDb::new();
    let mut ws = SemaWorkspace::new();
    for &(lib, name, src) in files {
        let fid = db.add_file(name, src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(
            !parsed.diags.has_errors(),
            "parse errors in {name}: {:?}",
            parsed.diags.items()
        );
        ws.add_parsed_file(lib, &parsed.tree, src);
    }
    ws.analyze_all();
    ws
}

#[test]
fn m27_3_5_use_without_all_does_not_import_items_and_homograph_clash_hides() {
    // 1. `use work.p1;` without `.all` must NOT make C_A directly visible.
    let src_no_all = r#"
package p1 is
  constant C_A : integer := 42;
end package;

use work.p1;
entity e_no_all is end entity;
architecture rtl of e_no_all is
  signal s : integer := C_A;
begin
end architecture;
"#;
    let ws1 = analyze_libs(&[("work", "no_all.vhd", src_no_all)]);
    assert!(
        ws1.diags.has_errors(),
        "`use work.p1;` without `.all` must not import C_A unqualified"
    );

    // 2. Two `use ...all;` with clashing constant C_X must hide C_X (error on unqualified use).
    let src_clash = r#"
package p_one is
  constant C_X : integer := 1;
end package;
package p_two is
  constant C_X : integer := 2;
end package;

use work.p_one.all;
use work.p_two.all;
entity e_clash is end entity;
architecture rtl of e_clash is
  signal s : integer := C_X;
begin
end architecture;
"#;
    let ws2 = analyze_libs(&[("work", "clash.vhd", src_clash)]);
    assert!(
        ws2.diags.has_errors(),
        "clashing use-visible C_X from two packages must be hidden and error when referenced"
    );
}

#[test]
fn m27_3_6_packages_scoped_by_library_do_not_collide() {
    let lib_a = r#"
package util is
  subtype t_a is integer range 0 to 15;
  constant C_VAL : integer := 11;
end package;
"#;
    let lib_b = r#"
package util is
  subtype t_b is integer range 0 to 31;
  constant C_VAL : integer := 22;
end package;
"#;
    let top = r#"
library lib_a;
library lib_b;
entity e_libs is end entity;
architecture rtl of e_libs is
  signal sa : lib_a.util.t_a := lib_a.util.C_VAL;
  signal sb : lib_b.util.t_b := lib_b.util.C_VAL;
begin
end architecture;
"#;
    let ws = analyze_libs(&[
        ("lib_a", "a.vhd", lib_a),
        ("lib_b", "b.vhd", lib_b),
        ("work", "top.vhd", top),
    ]);
    assert!(
        !ws.diags.has_errors(),
        "lib_a.util and lib_b.util must resolve independently without colliding: {:?}",
        ws.diags.items()
    );
}

#[test]
fn m27_3_8_ambiguous_write_string_vs_bit_vector_reported() {
    let src = r#"
use std.textio.all;
entity e_ambig is end entity;
architecture sim of e_ambig is
begin
  process
    variable l : line;
  begin
    write(l, "01");
    wait;
  end process;
end architecture;
"#;
    let ws = analyze_libs(&[("work", "ambig.vhd", src)]);
    assert!(
        ws.diags
            .items()
            .iter()
            .any(|d| d.code == "E_AMBIGUOUS_CALL"),
        "write(l, \"01\") with both string and bit_vector overloads must report E_AMBIGUOUS_CALL, got {:?}",
        ws.diags.items()
    );
}

fn analyze_with_std(src: &str, std: u16) -> SemaWorkspace {
    let mut db = SourceDb::new();
    let fid = db.add_file("t.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.vhdl_std = std;
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    ws
}

/// IEEE 1076-2008 §12.4: `use pkg.t` of an enumeration type (or subtype) also
/// makes the literals potentially visible. 1993/2002 §10.4 do not (gna issue586,
/// issue72).
#[test]
fn use_of_enum_type_imports_literals_only_from_2008() {
    let src = r#"
package pack is
  type t_zero_one is (zero, one);
end package;
use work.pack.t_zero_one;
entity bug is
  generic (
    test : t_zero_one := zero
  );
end entity bug;
"#;
    let ws02 = analyze_with_std(src, 2002);
    assert!(
        ws02.diags.has_errors(),
        "VHDL-2002 must not import literal `zero` from `use work.pack.t_zero_one`: {:?}",
        ws02.diags.items()
    );
    assert!(
        ws02.diags.items().iter().any(|d| d.code == "E_UNDECLARED_NAME"),
        "expected E_UNDECLARED_NAME under 2002, got {:?}",
        ws02.diags.items()
    );
    let ws08 = analyze_with_std(src, 2008);
    assert!(
        !ws08.diags.has_errors(),
        "VHDL-2008 must import literal `zero` from `use work.pack.t_zero_one`: {:?}",
        ws08.diags.items()
    );
}

/// IEEE 1076-1993/2002 §5.1: an attribute specification must appear in the
/// same declarative part as the named entity. A port is declared in the
/// entity interface, so a specification in the architecture is illegal
/// (gna issue525 under strict `--std=93`). VHDL-2008 stays accepted here
/// to match GHDL's default (warning, not error).
#[test]
fn port_attribute_spec_must_be_in_entity_before_2008() {
    let src = r#"
entity repro1 is
  port (rst : in bit);
end entity;

architecture behav of repro1 is
  type t_my_attr is (foo, bar, baz);
  attribute my_attr : t_my_attr;
  attribute my_attr of rst : signal is foo;
begin
end architecture;
"#;
    let ws93 = analyze_with_std(src, 1993);
    assert!(
        ws93.diags.has_errors(),
        "VHDL-93 must reject an architecture attribute spec of a port: {:?}",
        ws93.diags.items()
    );
    assert!(
        ws93.diags.items().iter().any(|d| d.code == "E_ATTR_SPEC"),
        "expected E_ATTR_SPEC under 93, got {:?}",
        ws93.diags.items()
    );
    let ws08 = analyze_with_std(src, 2008);
    assert!(
        !ws08.diags.has_errors(),
        "VHDL-2008 default must still accept an architecture attribute spec of a port: {:?}",
        ws08.diags.items()
    );
}
