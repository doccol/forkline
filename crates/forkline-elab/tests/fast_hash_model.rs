//! Hot elaborated-design maps use the workspace Fx hasher (not SipHash).

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;

fn assert_fx<K, V>(_: &forkline_base::FastHashMap<K, V>) {}

fn elab(src: &str, file: &str, top: &str) -> forkline_elab::ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file(file, src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()))
}

#[test]
fn elaborated_hot_maps_are_fx_and_resolve_signal() {
    let src = r#"
entity e is
end entity;
architecture a of e is
  signal s : integer := 1;
begin
end architecture;
"#;
    let design = elab(src, "fx_model.vhd", "e");

    assert_fx(&design.pkg_subprograms);
    assert_fx(&design.pkg_signals);
    let top_inst = design.top;
    assert_fx(&design.instances[top_inst.0 as usize].local_signals);

    let sym = design
        .interner
        .lookup_vhdl("s")
        .expect("signal symbol s");
    assert!(design.resolve_signal(top_inst, sym).is_some());
}

#[test]
fn imported_package_signals_resolve_on_bare_names() {
    let src = r#"
package pkg is
  signal ps : integer := 0;
end package;

package sigpack is
  generic (width : positive);
  signal s : bit_vector(1 to width);
  signal t : integer;
end package;

package p1 is new work.sigpack generic map (3);
use work.p1.all;

entity e is
end entity;
architecture a of e is
  use work.pkg.all;
  package p2 is new work.sigpack generic map (4);
begin
  ps <= 1;
  s <= "110";
  t <= 5;
  p2.s <= "1010";
  p2.t <= 7;
end architecture;
"#;
    let design = elab(src, "imported_pkg_sig.vhd", "e");
    let top_inst = design.top;
    let intern = |n: &str| {
        design
            .interner
            .lookup_vhdl(n)
            .unwrap_or_else(|| panic!("symbol {n}"))
    };

    let ps = intern("ps");
    assert!(
        design.resolve_signal(top_inst, ps).is_some(),
        "bare name from use work.pkg.all must resolve"
    );

    let s = intern("s");
    let tsym = intern("t");
    let sid_s = design
        .resolve_signal(top_inst, s)
        .expect("bare name from use work.p1.all must resolve");
    let sid_t = design
        .resolve_signal(top_inst, tsym)
        .expect("bare name t from use work.p1.all must resolve");
    assert_eq!(
        design.imported_bare_signals.get(&(top_inst, s)).copied(),
        Some(sid_s)
    );
    assert_eq!(
        design.imported_bare_signals.get(&(top_inst, tsym)).copied(),
        Some(sid_t)
    );

    let p2 = intern("p2");
    let p2s = design
        .lookup_pkg_signal(top_inst, p2, s)
        .expect("qualified p2.s must resolve");
    assert_ne!(p2s, sid_s, "p2.s must stay distinct from imported p1.s");
}
