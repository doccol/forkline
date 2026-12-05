//! M27 Phase 1 — Formal Soundness Regression Suite
//!
//! Maps each regression test to its M27 plan item:
//! - 1.1: `m27_1_1_two_clocked_blocks_falsified_not_proved`, `m27_1_1_clocked_sibling_or_else_rejected_in_strict_mode`
//! - 1.2: `m27_1_2_falling_edge_and_gated_event_rejected_in_strict_mode`, `m27_1_2_multiclock_without_clock_or_bad_clock_rejected`
//! - 1.3: `m27_1_3_stateful_process_var_accumulator_falsified_not_proved`
//! - 1.4: `m27_1_4_seu_at_cycle_exceeding_bound_rejected_and_prove_not_vacuous`
//! - 1.5: `m27_1_5_btor2_honors_clock_unconstrained_init_overrides_and_fault_guard`
//! - 1.6: `m27_1_6_multiclock_self_equivalence_shares_foreign_clock_enables`
//! - 1.7: `m27_1_7_psl_next_cycles_zero_guarded`

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, ElaboratedDesign, elaborate};
use forkline_formal::{
    AtpgConfig, AtpgOutcome, DEFAULT_SOLVER_TIMEOUT_MS, EquivConfig, EquivOutcome, FormalConfig,
    FormalFaultKind, FormalFaultSpec, ProofOutcome, check_fault_miter, lower_to_btor2,
    lower_to_smt2, resolve_solver_bin, run_equiv_check, run_kinduction_proof, solve_smt2,
};
use forkline_sema::SemaWorkspace;

fn elab(src: &str, top: &str) -> ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file("m27_formal.vhd", src.to_owned());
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
fn m27_1_1_two_clocked_blocks_falsified_not_proved() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity two_blk is
  port (i_clk : in std_logic; i_a : in std_logic);
end entity;

architecture rtl of two_blk is
  signal r1 : std_logic := '0';
  signal r2 : std_logic := '0';
begin
  -- psl default clock is rising_edge(i_clk);
  -- psl a_r2_never : assert never (r2 = '1');

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r1 <= i_a;
    end if;
    if rising_edge(i_clk) then
      r2 <= '1';
    end if;
  end process;
end architecture;
"#;
    let design = elab(src, "two_blk");
    let cfg = FormalConfig {
        cycles: 4,
        check_psl: true,
        strict: true,
        ..FormalConfig::default()
    };
    let smt = lower_to_smt2(&design, &cfg).expect("two same-edge clocked blocks must lower");
    if resolve_solver_bin("z3").is_none() {
        return;
    }
    let res = solve_smt2(&smt.smt2, "z3").expect("z3 solve");
    assert_eq!(
        res.status,
        "sat",
        "second rising_edge block sets r2 <= '1', so BMC must be SAT, got {:?}",
        res.status
    );
    let proof = run_kinduction_proof(&design, &cfg, "z3", DEFAULT_SOLVER_TIMEOUT_MS)
        .expect("k-induction");
    assert!(
        matches!(proof.outcome, ProofOutcome::Falsified { .. }),
        "k-induction must FALSIFY two_blk, got {:?}",
        proof.outcome
    );
}

#[test]
fn m27_1_1_clocked_sibling_or_else_rejected_in_strict_mode() {
    let src_else = r#"
library ieee;
use ieee.std_logic_1164.all;

entity clk_with_else is
  port (i_clk : in std_logic; i_d : in std_logic; o_q : out std_logic);
end entity;

architecture rtl of clk_with_else is
  signal r_q : std_logic := '0';
begin
  o_q <= r_q;
  process(i_clk, i_d)
  begin
    if rising_edge(i_clk) then
      r_q <= i_d;
    else
      r_q <= '0';
    end if;
  end process;
end architecture;
"#;
    let d1 = elab(src_else, "clk_with_else");
    let strict_cfg = FormalConfig {
        cycles: 2,
        strict: true,
        ..FormalConfig::default()
    };
    assert!(
        lower_to_smt2(&d1, &strict_cfg).is_err(),
        "clocked if with else branch must be rejected in strict mode"
    );

    let src_sib = r#"
library ieee;
use ieee.std_logic_1164.all;

entity clk_with_sibling is
  port (i_clk : in std_logic; i_d : in std_logic; o_q : out std_logic);
end entity;

architecture rtl of clk_with_sibling is
  signal r_q : std_logic := '0';
  signal s_comb : std_logic := '0';
begin
  o_q <= r_q xor s_comb;
  process(i_clk, i_d)
  begin
    s_comb <= i_d;
    if rising_edge(i_clk) then
      r_q <= i_d;
    end if;
  end process;
end architecture;
"#;
    let d2 = elab(src_sib, "clk_with_sibling");
    assert!(
        lower_to_smt2(&d2, &strict_cfg).is_err(),
        "clocked process with non-clocked sibling statement must be rejected in strict mode"
    );
}

#[test]
fn m27_1_2_falling_edge_and_gated_event_rejected_in_strict_mode() {
    let src_fall = r#"
library ieee;
use ieee.std_logic_1164.all;

entity fall_dut is
  port (i_clk : in std_logic; i_d : in std_logic; o_q : out std_logic);
end entity;

architecture rtl of fall_dut is
  signal r_q : std_logic := '0';
begin
  o_q <= r_q;
  process(i_clk)
  begin
    if falling_edge(i_clk) then
      r_q <= i_d;
    end if;
  end process;
end architecture;
"#;
    let d_fall = elab(src_fall, "fall_dut");
    let strict_cfg = FormalConfig {
        cycles: 2,
        strict: true,
        ..FormalConfig::default()
    };
    assert!(
        lower_to_smt2(&d_fall, &strict_cfg).is_err(),
        "falling_edge process must be rejected in strict mode"
    );

    let src_gated = r#"
library ieee;
use ieee.std_logic_1164.all;

entity gated_event_dut is
  port (i_clk : in std_logic; i_en : in std_logic; i_d : in std_logic; o_q : out std_logic);
end entity;

architecture rtl of gated_event_dut is
  signal r_q : std_logic := '0';
begin
  o_q <= r_q;
  process(i_clk)
  begin
    if i_clk'event and i_en = '1' then
      r_q <= i_d;
    end if;
  end process;
end architecture;
"#;
    let d_gated = elab(src_gated, "gated_event_dut");
    assert!(
        lower_to_smt2(&d_gated, &strict_cfg).is_err(),
        "clk'event and arbitrary conjunct must be rejected in strict mode"
    );
}

#[test]
fn m27_1_2_multiclock_without_clock_or_bad_clock_rejected() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dual_clk is
  port (i_clk_a : in std_logic; i_clk_b : in std_logic; i_d : in std_logic; o_q : out std_logic);
end entity;

architecture rtl of dual_clk is
  signal r_a : std_logic := '0';
  signal r_b : std_logic := '0';
begin
  o_q <= r_a xor r_b;
  process(i_clk_a) begin
    if rising_edge(i_clk_a) then r_a <= i_d; end if;
  end process;
  process(i_clk_b) begin
    if rising_edge(i_clk_b) then r_b <= r_a; end if;
  end process;
end architecture;
"#;
    let d = elab(src, "dual_clk");
    let no_clk = FormalConfig {
        cycles: 2,
        strict: true,
        clock: None,
        ..FormalConfig::default()
    };
    assert!(
        lower_to_smt2(&d, &no_clk).is_err(),
        "multi-clock design without --clock must be rejected in strict mode"
    );
    let bad_clk = FormalConfig {
        cycles: 2,
        strict: true,
        clock: Some("i_nonexistent_clk".to_owned()),
        ..FormalConfig::default()
    };
    assert!(
        lower_to_smt2(&d, &bad_clk).is_err(),
        "unmatched --clock must be rejected in strict mode"
    );
}

#[test]
fn m27_1_3_stateful_process_var_accumulator_falsified_not_proved() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity var_acc is
  port (i_clk : in std_logic; o_cnt : out unsigned(3 downto 0));
end entity;

architecture rtl of var_acc is
  signal r_cnt : unsigned(3 downto 0) := (others => '0');
begin
  o_cnt <= r_cnt;
  -- psl default clock is rising_edge(i_clk);
  -- psl a_never_3 : assert never (r_cnt = to_unsigned(3, 4));
  process(i_clk)
    variable v_cnt : unsigned(3 downto 0) := (others => '0');
  begin
    if rising_edge(i_clk) then
      v_cnt := v_cnt + 1;
      r_cnt <= v_cnt;
    end if;
  end process;
end architecture;
"#;
    let d = elab(src, "var_acc");
    let cfg = FormalConfig {
        cycles: 5,
        check_psl: true,
        strict: true,
        ..FormalConfig::default()
    };
    // Either strict mode rejects stateful process variables OR promotes them so BMC finds SAT.
    // It MUST NEVER return UNSAT / Proved!
    match lower_to_smt2(&d, &cfg) {
        Err(_) => {}
        Ok(smt) => {
            if resolve_solver_bin("z3").is_none() {
                return;
            }
            let res = solve_smt2(&smt.smt2, "z3").expect("z3");
            assert_eq!(
                res.status,
                "sat",
                "stateful process variable accumulator must be SAT (never falsely UNSAT)"
            );
        }
    }
}

#[test]
fn m27_1_4_seu_at_cycle_exceeding_bound_rejected_and_prove_not_vacuous() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity plain_cnt is
  port (i_clk : in std_logic; o_val : out unsigned(3 downto 0));
end entity;

architecture rtl of plain_cnt is
  signal r_cnt : unsigned(3 downto 0) := (others => '0');
begin
  o_val <= r_cnt;
  process(i_clk) begin
    if rising_edge(i_clk) then
      r_cnt <= r_cnt + 1;
    end if;
  end process;
end architecture;
"#;
    let d = elab(src, "plain_cnt");
    let sig = d
        .signals
        .iter()
        .find(|s| s.path.ends_with(".r_cnt"))
        .expect("r_cnt")
        .id;

    // 1. seu@10 with cycles=4 must return Err
    let oob_fault = FormalFaultSpec {
        sig,
        bit: 0,
        kind: FormalFaultKind::SeuAtCycle(10),
    };
    let oob_cfg = AtpgConfig {
        cycles: 4,
        prove: false,
        ..AtpgConfig::default()
    };
    if resolve_solver_bin("z3").is_some() {
        assert!(
            check_fault_miter(&d, &oob_fault, &oob_cfg, "z3").is_err(),
            "seu@10 exceeding cycles=4 must return Err"
        );

        // 2. seu@3 with prove=true, cycles=6 on unprotected register MUST be Detectable, NEVER ProvedSafe
        let f3 = FormalFaultSpec {
            sig,
            bit: 0,
            kind: FormalFaultKind::SeuAtCycle(3),
        };
        let prove_cfg = AtpgConfig {
            cycles: 6,
            prove: true,
            ..AtpgConfig::default()
        };
        let row = check_fault_miter(&d, &f3, &prove_cfg, "z3").expect("check_fault_miter");
        assert!(
            matches!(row.outcome, AtpgOutcome::Detectable { .. }),
            "unprotected r_cnt with seu@3 under --prove must be Detectable, got {:?}",
            row.outcome
        );
    }
}

#[test]
fn m27_1_5_btor2_honors_clock_unconstrained_init_overrides_and_fault_guard() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dual_btor is
  port (i_clk_a : in std_logic; i_clk_b : in std_logic; i_d : in std_logic; o_q : out std_logic);
end entity;

architecture rtl of dual_btor is
  signal r_a : std_logic := '0';
  signal r_b : std_logic := '0';
begin
  o_q <= r_a xor r_b;
  process(i_clk_a) begin
    if rising_edge(i_clk_a) then r_a <= i_d; end if;
  end process;
  process(i_clk_b) begin
    if rising_edge(i_clk_b) then r_b <= r_a; end if;
  end process;
end architecture;
"#;
    let d = elab(src, "dual_btor");
    let cfg = FormalConfig {
        cycles: 3,
        strict: true,
        clock: Some("i_clk_a".to_owned()),
        ..FormalConfig::default()
    };
    let bt = lower_to_btor2(&d, &cfg).expect("btor2 with --clock");
    assert!(
        bt.btor2.contains("clk_en_"),
        "BTOR2 with --clock must emit foreign clock-enable input:\n{}",
        bt.btor2
    );

    let unc_cfg = FormalConfig {
        cycles: 3,
        strict: true,
        clock: Some("i_clk_a".to_owned()),
        unconstrained_init: true,
        ..FormalConfig::default()
    };
    let bt_unc = lower_to_btor2(&d, &unc_cfg).expect("btor2 unconstrained_init");
    assert!(
        !bt_unc.btor2.contains(" init "),
        "BTOR2 with unconstrained_init=true must not emit state init:\n{}",
        bt_unc.btor2
    );

    let sig = d
        .signals
        .iter()
        .find(|s| s.path.ends_with(".r_a"))
        .expect("r_a")
        .id;
    let fault_cfg = FormalConfig {
        cycles: 3,
        strict: true,
        clock: Some("i_clk_a".to_owned()),
        fault_injection: Some(FormalFaultSpec {
            sig,
            bit: 0,
            kind: FormalFaultKind::StuckAt0,
        }),
        ..FormalConfig::default()
    };
    assert!(
        lower_to_btor2(&d, &fault_cfg).is_err(),
        "BTOR2 with fault_injection must fail in strict mode"
    );
}

#[test]
fn m27_1_6_multiclock_self_equivalence_shares_foreign_clock_enables() {
    if resolve_solver_bin("z3").is_none() {
        return;
    }
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dual_eq is
  port (i_clk_a : in std_logic; i_clk_b : in std_logic; i_d : in std_logic; o_q : out std_logic);
end entity;

architecture rtl of dual_eq is
  signal r_a : std_logic := '0';
  signal r_b : std_logic := '0';
begin
  o_q <= r_a xor r_b;
  process(i_clk_a) begin
    if rising_edge(i_clk_a) then r_a <= i_d; end if;
  end process;
  process(i_clk_b) begin
    if rising_edge(i_clk_b) then r_b <= r_a; end if;
  end process;
end architecture;
"#;
    let d = elab(src, "dual_eq");
    let ecfg = EquivConfig {
        cycles: 4,
        clock: Some("i_clk_a".to_owned()),
        strict: true,
        ..EquivConfig::default()
    };
    let rep = run_equiv_check(&d, &d, &ecfg, "z3").expect("equiv");
    assert!(
        matches!(
            rep.outcome,
            EquivOutcome::ProvedEquivalent { .. } | EquivOutcome::BoundedEquivalent { .. }
        ),
        "identical dual-clock design must be Equivalent, got {:?}",
        rep.outcome
    );
}

#[test]
fn m27_1_7_psl_next_cycles_zero_guarded() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity psl_next0 is
  port (i_clk : in std_logic; i_a : in std_logic; o_b : out std_logic);
end entity;

architecture rtl of psl_next0 is
  signal r_b : std_logic := '0';
begin
  o_b <= r_b;
  -- psl default clock is rising_edge(i_clk);
  -- psl a_next : assert always (i_a = '1') -> next (r_b = '1');
  process(i_clk) begin
    if rising_edge(i_clk) then
      r_b <= i_a;
    end if;
  end process;
end architecture;
"#;
    let d = elab(src, "psl_next0");
    let cfg = FormalConfig {
        cycles: 0,
        check_psl: true,
        strict: true,
        ..FormalConfig::default()
    };
    assert!(
        lower_to_smt2(&d, &cfg).is_err(),
        "next-cycle PSL property with cycles=0 must error in strict mode"
    );
}
