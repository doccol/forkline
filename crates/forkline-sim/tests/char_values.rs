//! CHARACTER / STRING values: case-sensitive character literals ('a' /= 'A'), string
//! signals and string-subtype variables in reports, and aggregate targets fed from a
//! string variable or signal (tc1309). Each design runs on the VM and eval-only paths
//! and both must print the same lines.

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, eval_only: bool) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("c.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, "t", &ElabOptions::new()).expect("elab");
    let mut sim = if eval_only { Simulator::new_eval_only(&design) } else { Simulator::new(&design) };
    sim.run_until(1_000_000_000);
    (sim.state.errors, sim.state.output_lines.clone())
}

/// Runs on both paths, checks they agree, have no errors, and contain `want` lines.
fn check(src: &str, want: &[&str]) {
    let (e_vm, vm) = run(src, false);
    let (e_ev, ev) = run(src, true);
    assert_eq!(vm, ev, "VM vs eval-only output differs");
    assert_eq!((e_vm, e_ev), (0, 0), "{vm:?}");
    for w in want {
        assert!(vm.iter().any(|l| l.contains(w)), "missing `{w}` in {vm:?}");
    }
}

#[test]
fn lower_case_character_literal_is_not_folded() {
    check(
        r#"
entity t is end entity;
architecture a of t is
  signal c : character;
begin
  process
    variable v : character := 'b';
  begin
    c <= 'a';
    wait for 1 ns;
    assert c = 'a' and c /= 'A' report "c folded to upper case" severity error;
    assert v = 'b' and v /= 'B' report "v folded to upper case" severity error;
    report "c=" & character'image(c) & " v=" & character'image(v);
    c <= 'A';
    wait for 1 ns;
    report "C=" & character'image(c);
    wait;
  end process;
end architecture;
"#,
        &["c='a' v='b'", "C='A'"],
    );
}

#[test]
fn string_signal_and_string_subtype_variable_report_as_text() {
    check(
        r#"
entity t is end entity;
architecture a of t is
  subtype ch2 is string(1 to 2);
  signal s2 : ch2;
  signal s3 : string(1 to 3);
begin
  process
    variable v : ch2 := "ab";
  begin
    s2 <= v;
    s3 <= "xY" & 'z';
    wait for 1 ns;
    report "s2=" & s2;
    report "v=" & v & "!";
    assert s3(3) = 'z' and s3(2) = 'Y' and s3(2) /= 'y' report "s3 element wrong" severity error;
    report s3(1 to 2) & "=s3";
    wait;
  end process;
end architecture;
"#,
        &["s2=ab", "v=ab!", "xY=s3"],
    );
}

#[test]
fn aggregate_target_from_string_variable_and_signal() {
    check(
        r#"
entity t is end entity;
architecture a of t is
  subtype ch2 is string(1 to 2);
  signal c1, c2 : character;
  signal s2 : ch2 := "pq";
begin
  process
    variable strv : ch2 := "ab";
  begin
    (c1, c2) <= strv after 10 ns;
    wait on c1, c2;
    assert now = 10 ns report "wrong wake time" severity error;
    report "c1=" & character'image(c1) & " c2=" & character'image(c2);
    (c1, c2) <= s2;
    wait for 1 ns;
    report "d1=" & character'image(c1) & " d2=" & character'image(c2);
    wait;
  end process;
end architecture;
"#,
        &["c1='a' c2='b'", "d1='p' d2='q'"],
    );
}

#[test]
fn control_character_names_evaluate_to_their_characters() {
    check(
        r#"
entity t is end entity;
architecture a of t is
  signal s3 : string(1 to 3);
begin
  process
    variable c : character := nul;
    variable v : string(1 to 3);
  begin
    v := "xY" & nul;
    s3 <= esc & "ab";
    wait for 1 ns;
    assert v'length = 3 and v(3) = nul report "nul concat wrong" severity error;
    assert character'pos(del) = 127 and character'pos(lf) = 10 and character'pos(c) = 0
      report "control positions wrong" severity error;
    assert s3(1) = esc and s3(2 to 3) = "ab" report "esc signal wrong" severity error;
    report "pos=" & integer'image(character'pos(v(3))) & "," & integer'image(character'pos(s3(1)))
      & "," & integer'image(character'pos(del));
    wait;
  end process;
end architecture;
"#,
        &["pos=0,27,127"],
    );
}

/// tc213: an enumeration with both the identifier `a` and the character 'a'. The
/// character literal is position 3 in initial values, assignments and compares, on
/// VM and eval-only.
#[test]
fn char_literal_distinct_from_same_spelled_identifier() {
    let src = r#"
entity d is end;
architecture a of d is
  type pqr is (foo, swath, a, 'a');
  signal dude3 : pqr := a;
  signal dude4 : pqr := 'a';
  signal dude5 : pqr;
begin
  process begin
    dude5 <= 'a';
    wait for 1 ns;
    report "pos3=" & integer'image(pqr'pos(dude3)) & " pos4=" & integer'image(pqr'pos(dude4))
      & " pos5=" & integer'image(pqr'pos(dude5)) & " eq=" & boolean'image(dude4 = 'a' and dude3 = a and dude4 /= a);
    wait;
  end process;
end;
"#;
    for eval_only in [false, true] {
        let mut db = forkline_base::SourceDb::new();
        let fid = db.add_file("d.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        let mut ws = forkline_sema::SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = forkline_elab::elaborate(&mut ws, &db, "d", &forkline_elab::ElabOptions::new()).expect("elab");
        let mut sim = if eval_only {
            forkline_sim::Simulator::new_eval_only(&design)
        } else {
            forkline_sim::Simulator::new(&design)
        };
        sim.run_until(10_000_000);
        assert!(
            sim.state.output_lines.iter().any(|l| l.contains("pos3=2 pos4=3 pos5=3 eq=true")),
            "eval_only={eval_only}: {:?}",
            sim.state.output_lines
        );
    }
}


/// A user function with a `string` formal must accept a string *signal* actual
/// (decoded as an array of CHARACTER enums), not only a string literal or
/// variable. Covers identity, length, a Latin-1 (non-ASCII) element, and
/// non-canonical bounds (`2 to 3`, downto) so those stay on a correct path
/// rather than scoring as a type mismatch (null).
#[test]
fn string_signal_actual_matches_string_formal() {
    check(
        r#"
entity t is end entity;
architecture a of t is
  function id(i : in string) return string is begin return i; end;
  function first(i : in string) return character is begin return i(i'left); end;
  function len_of(i : in string) return integer is begin return i'length; end;
  function left_of(i : in string) return integer is begin return i'left; end;
  function right_of(i : in string) return integer is begin return i'right; end;
  constant CX : character := character'val(233);
  signal sv : string(1 to 2) := "qr";
  signal sl : string(1 to 2) := character'val(233) & "x";
  signal s23 : string(2 to 3) := "qr";
  signal sdt : string(3 downto 2) := "qr";
  constant c : character := first(sv);
begin
  process
    variable v : string(1 to 2) := "qr";
  begin
    assert first(v) = 'q' and first("ab") = 'a' report "literal/var path broken" severity error;
    assert first(sv) = 'q' and c = 'q' report "string signal actual null or wrong" severity error;
    assert id(sv) = "qr" and len_of(sv) = 2 report "identity/length of 1-to-n signal wrong" severity error;
    assert first(sl) = CX and id(sl) = CX & "x" and len_of(sl) = 2
      report "Latin-1 string signal actual null, wrong, or length used UTF-8 bytes" severity error;
    assert first(s23) = 'q' and id(s23) = "qr" and left_of(s23) = 2 and right_of(s23) = 3
      report "string(2 to 3) signal actual null or lost bounds" severity error;
    assert first(sdt) = 'q' and id(sdt) = "qr" and left_of(sdt) = 3 and right_of(sdt) = 2
      report "downto string signal actual null or lost bounds" severity error;
    report "ok sig=" & id(sv) & " lat=" & integer'image(character'pos(first(sl)))
      & " len=" & integer'image(len_of(sl))
      & " l23=" & integer'image(left_of(s23))
      & " ldt=" & integer'image(left_of(sdt));
    wait;
  end process;
end architecture;
"#,
        &["ok sig=qr lat=233 len=2 l23=2 ldt=3"],
    );
}
