//! Conformance: structurally illegal aggregates (VESTS 07.03).
//! GHDL and NVC reject these; legal mixes of positional, named, and a final `others` stay quiet.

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

fn assign(rhs: &str) -> String {
    format!(
        r#"
entity t is end;
architecture a of t is
  type iv is array (0 to 3) of integer;
  type ev is (a, b, c, d);
  type ea is array (ev) of integer;
begin
  p : process
    variable v : iv;
    variable e : ea;
  begin
    v := {rhs};
    wait;
  end process;
end;
"#
    )
}

fn has_agg(src: &str) -> bool {
    error_codes(src).iter().any(|c| c == "E_AGGREGATE")
}

#[test]
fn positional_after_named_is_illegal() {
    assert!(has_agg(&assign("(1 => 0, 2)")));
}

#[test]
fn others_with_another_choice_is_illegal() {
    assert!(has_agg(&assign("(others | 1 => 0)")));
}

#[test]
fn others_not_last_is_illegal() {
    assert!(has_agg(&assign("(others => 1, 2 => 0)")));
}

#[test]
fn duplicate_choices_are_illegal() {
    assert!(has_agg(&assign("(1 => 0, 1 => 1)")));
    assert!(has_agg(&assign("(a => 1, a => 2)").replace("v :=", "e :=")));
    assert!(has_agg(&assign("('0' => 1, '0' => 2)")));
}

#[test]
fn legal_aggregates_are_quiet() {
    for rhs in [
        "(1, 2, 3)",
        "(1 => 0, 2 => 1, others => 2)",
        "(0, 1, others => 2)",
        "(a => 1, b => 2)",
    ] {
        let src = if rhs.contains("a =>") {
            assign(rhs).replace("v :=", "e :=")
        } else {
            assign(rhs)
        };
        assert!(!has_agg(&src), "unexpected E_AGGREGATE for {rhs}");
    }
}
