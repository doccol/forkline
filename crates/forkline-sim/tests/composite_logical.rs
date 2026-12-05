//! IEEE 1076-2008 §9.2.2: implicit logical operators on 1-D BOOLEAN/BIT arrays.
//! Element-wise by position, result takes the left operand's index range,
//! length mismatch is a runtime error.

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, top: &str, eval_only: bool, fs: u64) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("composite_logical.vhd", src.to_owned());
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
    let mut sim = if eval_only {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
    sim.set_quiet(true);
    sim.run_until(fs);
    (sim.state.errors, sim.state.output_lines.clone())
}

fn both(src: &str, top: &str, fs: u64) -> Vec<String> {
    let (ve, vm) = run(src, top, false, fs);
    let (ee, ev) = run(src, top, true, fs);
    assert_eq!(ve, ee, "error count differs: vm {vm:?} eval {ev:?}");
    assert_eq!(vm, ev, "vm output differs from eval-only");
    assert_eq!(ve, 0, "unexpected errors: {vm:?}");
    vm
}

fn both_errs(src: &str, top: &str, fs: u64) -> (usize, Vec<String>) {
    let (ve, vm) = run(src, top, false, fs);
    let (ee, ev) = run(src, top, true, fs);
    assert_eq!(ve, ee, "error count differs: vm {vm:?} eval {ev:?}");
    assert_eq!(vm, ev, "vm output differs from eval-only");
    (ve, vm)
}

#[test]
fn boolean_array_all_six_ops_and_not() {
    let src = r#"
entity tb is end;
architecture a of tb is
  type b4 is array (1 to 4) of boolean;
  constant T : boolean := true;
  constant F : boolean := false;
begin
  process
  begin
    assert (b4'(T,T,F,F) and  b4'(T,F,T,F)) = b4'(T,F,F,F) report "AND" severity failure;
    assert (b4'(T,T,F,F) or   b4'(T,F,T,F)) = b4'(T,T,T,F) report "OR" severity failure;
    assert (b4'(T,T,F,F) nand b4'(T,F,T,F)) = b4'(F,T,T,T) report "NAND" severity failure;
    assert (b4'(T,T,F,F) nor  b4'(T,F,T,F)) = b4'(F,F,F,T) report "NOR" severity failure;
    assert (b4'(T,T,F,F) xor  b4'(T,F,T,F)) = b4'(F,T,T,F) report "XOR" severity failure;
    assert (b4'(T,T,F,F) xnor b4'(T,F,T,F)) = b4'(T,F,F,T) report "XNOR" severity failure;
    assert (not b4'(T,T,F,F)) = b4'(F,F,T,T) report "NOT" severity failure;
    assert ("and"(b4'(T,T,F,F), b4'(T,F,T,F))) = b4'(T,F,F,F) report "AND-sym" severity failure;
    report "BOOL_OPS_OK";
    wait;
  end process;
end;
"#;
    let lines = both(src, "tb", 1_000_000);
    assert!(lines.iter().any(|l| l.contains("BOOL_OPS_OK")), "{lines:?}");
}

#[test]
fn boolean_array_result_uses_left_range_and_positional_ops() {
    let src = r#"
entity tb is end;
architecture a of tb is
  type ba is array (integer range <>) of boolean;
  constant T : boolean := true;
  constant F : boolean := false;
begin
  process
    variable l : ba(1 to 4) := (T, T, F, F);
    variable r : ba(4 downto 1) := (T, F, T, F);
  begin
    -- Positional: l(1) and r(4), l(2) and r(3), l(3) and r(2), l(4) and r(1)
    -- r left-to-right is (T, F, T, F), so result is (T, F, F, F) with range 1 to 4.
    -- Assert on the expression itself: assignment would keep q's declared 1-to-4 bounds.
    assert (l and r) = ba'(T, F, F, F) report "positional AND" severity failure;
    assert (l and r)'left = 1 and (l and r)'right = 4 and (l and r)'ascending report "result range" severity failure;
    assert (r and l)'left = 4 and (r and l)'right = 1 and not (r and l)'ascending report "right-left range" severity failure;
    assert (r and l) = ba'(T, F, F, F) report "positional AND swapped values" severity failure;
    report "DIR_OK";
    wait;
  end process;
end;
"#;
    let lines = both(src, "tb", 1_000_000);
    assert!(lines.iter().any(|l| l.contains("DIR_OK")), "{lines:?}");
}

#[test]
fn boolean_array_slices_and_variables() {
    let src = r#"
entity tb is end;
architecture a of tb is
  type ba is array (integer range <>) of boolean;
  constant T : boolean := true;
  constant F : boolean := false;
begin
  process
    variable a : ba(0 to 5) := (T, T, F, F, T, F);
    variable b : ba(5 downto 0) := (F, T, T, F, F, T);
  begin
    -- a(0 to 5)=(T,T,F,F,T,F) so a(1 to 4)=(T,F,F,T)
    -- b(5 downto 0)=(F,T,T,F,F,T) so b(4 downto 1)=(T,T,F,F)
    -- AND => (T, F, F, F), result range 1 to 4
    assert (a(1 to 4) and b(4 downto 1)) = ba'(T, F, F, F) report "slice AND" severity failure;
    assert (a(1 to 4) and b(4 downto 1))'left = 1 report "slice left" severity failure;
    assert (not a(2 to 5)) = ba'(T, T, F, T) report "slice NOT" severity failure;
    report "SLICE_OK";
    wait;
  end process;
end;
"#;
    let lines = both(src, "tb", 1_000_000);
    assert!(lines.iter().any(|l| l.contains("SLICE_OK")), "{lines:?}");
}

#[test]
fn boolean_array_length_mismatch_is_runtime_error() {
    let src = r#"
entity tb is end;
architecture a of tb is
  type ba is array (natural range <>) of boolean;
  constant T : boolean := true;
  constant F : boolean := false;
begin
  process
    variable a : ba(1 to 4) := (T, T, F, F);
    variable b : ba(1 to 3) := (T, F, T);
    variable c : ba(1 to 4);
  begin
    c := a and b;
    report "NO_ERROR";
    wait;
  end process;
end;
"#;
    let (errs, lines) = both_errs(src, "tb", 1_000_000);
    assert!(errs > 0, "expected a runtime error, got lines={lines:?}");
    assert!(
        lines
            .iter()
            .any(|l| l.to_ascii_lowercase().contains("length")),
        "expected a length-mismatch message, got {lines:?}"
    );
    assert!(
        !lines.iter().any(|l| l.contains("NO_ERROR")),
        "length mismatch must stop before NO_ERROR: {lines:?}"
    );
}

#[test]
fn user_bit_array_logical_ops_still_work() {
    let src = r#"
entity tb is end;
architecture a of tb is
  type k4 is array (0 to 3) of bit;
  type k is array (integer range <>) of bit;
begin
  process
    variable l : k(1 to 4) := ('1', '1', '0', '0');
    variable r : k(4 downto 1) := ('1', '0', '1', '0');
    variable q : k(1 to 4);
  begin
    assert (k4'('1','1','0','0') and k4'('1','0','1','0')) = k4'('1','0','0','0')
      report "BIT AND" severity failure;
    assert (not k4'('1','1','0','0')) = k4'('0','0','1','1') report "BIT NOT" severity failure;
    q := l and r;
    assert q = k'('1', '0', '0', '0') report "BIT dir AND" severity failure;
    assert q'left = 1 and q'right = 4 and q'ascending report "BIT result range" severity failure;
    report "BIT_OK";
    wait;
  end process;
end;
"#;
    let lines = both(src, "tb", 1_000_000);
    assert!(lines.iter().any(|l| l.contains("BIT_OK")), "{lines:?}");
}
