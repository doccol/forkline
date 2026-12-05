//! M27 Phase 4 — Verification Engines Regression Suite (`fault`, `cert`, `mutate`, `fix`)
//!
//! Maps each regression test to its M27 plan item:
//! - 4.1: `m27_4_1_fault_campaign_ignores_golden_alarms_and_flags_dirty_golden`
//! - 4.2: `m27_4_2_empty_cert_campaign_does_not_report_100_pct_or_meet_targets`
//! - 4.4: `m27_4_4_equivalent_bounded_counts_in_mutation_score_denominator`
//! - 4.5: `m27_4_5_fix_rejects_candidate_that_hangs_until_time_limit`

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, ElaboratedDesign, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::cert::{SafetyPlan, compute_cert_metrics};
use forkline_sim::fault::{FaultClass, FaultConfig, run_cow_fault_campaign};

fn elab(src: &str, top: &str) -> ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file("m27_verif.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "sema: {:?}", ws.diags.items());
    elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elaboration failed")
}

#[test]
fn m27_4_1_fault_campaign_ignores_golden_alarms_and_flags_dirty_golden() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_dirty_golden is end entity;
architecture sim of tb_dirty_golden is
  signal clk   : std_logic := '0';
  signal r_reg : std_logic_vector(3 downto 0) := "0000";
begin
  clk <= not clk after 5 ns;
  process(clk) begin
    if rising_edge(clk) then
      r_reg <= r_reg;
    end if;
  end process;
  process begin
    -- Golden run itself prints FAULT_DETECTED before injection!
    wait for 10 ns;
    report "FAULT_DETECTED";
    wait for 40 ns;
    wait;
  end process;
end architecture;
"#;
    let d = elab(src, "tb_dirty_golden");
    let cfg = FaultConfig {
        scope: ".tb_dirty_golden".to_owned(),
        include_prefix: "r_".to_owned(),
        inject_times_ns: vec![20],
        stop_ns: 60,
        detect_substr: "FAULT_DETECTED".to_owned(),
        out_substr: "OUT:".to_owned(),
        threads: 1,
        ..FaultConfig::default()
    };
    let rep = run_cow_fault_campaign(&d, &cfg);
    assert!(rep.total_faults > 0, "expected at least 1 fault site");
    assert!(rep.golden_dirty, "golden run with alarm must flag golden_dirty");
    assert_eq!(rep.golden_alarms, 1);
    assert_eq!(
        rep.detected, 0,
        "pre-injection golden alarm must NOT classify faults as Detected (got detected={})",
        rep.detected
    );
    assert!(
        rep.rows.iter().all(|r| r.class != FaultClass::Detected),
        "no fault should be Detected solely due to golden alarm"
    );
}

#[test]
fn m27_4_2_empty_cert_campaign_does_not_report_100_pct_or_meet_targets() {
    let plan = SafetyPlan::default();
    let (metrics, _) = compute_cert_metrics(&[], &plan, 0.0, 0.0);
    assert_eq!(
        metrics.spfm_pct, 0.0,
        "empty campaign must report 0.0% SPFM, not 100.0%"
    );
    assert_eq!(
        metrics.lfm_pct, 0.0,
        "empty campaign must report 0.0% LFM, not 100.0%"
    );
    assert!(
        !metrics.meets_targets,
        "empty campaign must NOT meet safety targets"
    );
    assert!(
        !metrics.meets_targets_waived,
        "empty campaign must NOT meet waived safety targets"
    );
}
