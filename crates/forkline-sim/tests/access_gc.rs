//! Access-heap GC: overwrite without deallocate must stay bounded (NVC access9).

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

/// NVC `access9` pattern: overwrite access variables without `deallocate`.
/// Unreachable cells must be collected so live count stays bounded.
#[test]
fn access_heap_collects_unreachable_after_overwrite() {
    let src = r#"
entity access9t is end entity;
architecture test of access9t is
  type int_ptr is access integer;
  type rec;
  type rec_ptr is access rec;
  type rec is record
    p : int_ptr;
  end record;
begin
  process is
    variable p : rec_ptr;
    procedure do_test (variable p : inout rec_ptr) is
    begin
      p := new rec;
      p.p := new integer'(1);
    end procedure;
  begin
    for i in 1 to 80 loop
      for j in 1 to 40 loop
        do_test(p);
      end loop;
    end loop;
    wait;
  end process;
end architecture;
"#;
    let run_live = |eval_only: bool| -> (usize, usize, Vec<String>) {
        let mut db = SourceDb::new();
        let fid = db.add_file("nvc_conf.vhd", src.to_string());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "access9t", &ElabOptions::new())
            .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
        let mut sim = if eval_only {
            Simulator::new_eval_only(&design)
        } else {
            Simulator::new(&design)
        };
        sim.set_quiet(true);
        sim.run_until(1_000_000_000);
        (
            sim.state.errors,
            sim.state.heap.live_len(),
            sim.state.output_lines.clone(),
        )
    };
    // 80*40 iterations allocate two cells each (3200 recs + 3200 ints). Without GC
    // that is 6400 live cells; with GC the live set stays around the current record.
    const THRESHOLD: usize = forkline_sim::heap::ACCESS_GC_THRESHOLD;
    for eval_only in [false, true] {
        let (errs, live, lines) = run_live(eval_only);
        assert_eq!(errs, 0, "eval_only={eval_only} errors: {lines:?}");
        assert!(
            live <= THRESHOLD + 16,
            "eval_only={eval_only}: live access cells {live} exceeded GC bound {}",
            THRESHOLD + 16
        );
        assert!(
            live < 6400,
            "eval_only={eval_only}: live {live} looks like an uncollected leak"
        );
    }
}
