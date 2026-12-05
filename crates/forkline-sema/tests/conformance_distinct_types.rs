//! Conformance fix 2a: operators on two *different* named integer types are illegal
//! (VESTS billowitch non_compliant tc6 and ~100 siblings; GHDL and NVC both reject).

use forkline_base::SourceDb;
use forkline_sema::SemaWorkspace;

fn error_codes(src: &str) -> Vec<String> {
    let mut db = SourceDb::new();
    let fid = db.add_file("t.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    ws.diags
        .items()
        .iter()
        .map(|d| d.code.to_string())
        .collect()
}

fn body(cond: &str) -> String {
    format!(
        r#"
entity t is end;
architecture a of t is
  type r1 is range 1 to 5;
  type r2 is range 1 to 5;
  subtype s1 is r1 range 1 to 3;
  type f1 is range 0.0 to 1.0;
  type f2 is range 0.0 to 1.0;
begin
  p : process
    variable a1, a2 : r1;
    variable b1 : r2;
    variable s : s1;
    variable i : integer;
    variable x1, x2 : f1;
    variable y : f2;
    variable rr : real;
  begin
    if {cond} then null; end if;
    wait;
  end process;
end;
"#
    )
}

#[test]
fn distinct_integer_types_cannot_be_compared() {
    assert!(error_codes(&body("a1 = b1")).contains(&"E_NO_OVERLOAD".to_owned()));
    assert!(error_codes(&body("a1 < b1")).contains(&"E_NO_OVERLOAD".to_owned()));
    assert!(error_codes(&body("a1 = i")).contains(&"E_NO_OVERLOAD".to_owned()));
}

#[test]
fn same_base_or_literal_operands_stay_legal() {
    assert!(error_codes(&body("a1 = a2")).is_empty());
    assert!(error_codes(&body("a1 = s")).is_empty());
    assert!(error_codes(&body("a1 = 3")).is_empty());
    assert!(error_codes(&body("i = 3")).is_empty());
    assert!(error_codes(&body("i + 1 > 2")).is_empty());
    assert!(error_codes(&body("a1 ** i = a2")).is_empty());
}

#[test]
fn distinct_real_types_cannot_be_compared() {
    assert!(error_codes(&body("x1 = y")).contains(&"E_NO_OVERLOAD".to_owned()));
    assert!(error_codes(&body("x1 < rr")).contains(&"E_NO_OVERLOAD".to_owned()));
    assert!(error_codes(&body("x1 = x2")).is_empty());
    assert!(error_codes(&body("x1 + 0.25 < 1.0")).is_empty());
    assert!(error_codes(&body("rr = 0.5")).is_empty());
    assert!(error_codes(&body("x1 = 0.5")).is_empty());
    assert!(error_codes(&body("rr + 1.0 > 2.0")).is_empty());
}

fn entity_codes(generic: &str, port: &str) -> Vec<String> {
    error_codes(&format!(
        "entity t is\n generic ({generic});\n port ({port});\nend;\narchitecture a of t is begin end;\n"
    ))
}

#[test]
fn entity_interface_classes_are_checked() {
    let bad = "E_BAD_INTERFACE_CLASS".to_owned();
    assert!(entity_codes("signal g : in integer", "p : in bit").contains(&bad));
    assert!(entity_codes("variable g : in integer", "p : in bit").contains(&bad));
    assert!(entity_codes("g : integer", "constant p : integer").contains(&bad));
    assert!(entity_codes("g : integer", "variable p : integer").contains(&bad));
    assert!(entity_codes("constant g : integer := 1", "signal p : in bit").is_empty());
    assert!(entity_codes("g : integer := 1", "p : in bit").is_empty());
}
