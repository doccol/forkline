use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_formal::{
    DEFAULT_SOLVER_TIMEOUT_MS, EquivConfig, EquivOutcome, FormalConfig, ProofOutcome,
    lower_equiv_to_smt2, lower_to_smt2, resolve_solver_bin, run_equiv_check, run_kinduction_proof,
    solve_smt2,
};
use forkline_sema::SemaWorkspace;

fn elab_src(src: &str, top: &str) -> forkline_elab::ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file("formal_prove.vhd", src.to_string());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "sema: {:?}", ws.diags.items());
    elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elaborate")
}

#[test]
fn kinduction_proves_bounded_saturating_counter_for_all_time_and_falsifies_buggy() {
    // 1. Safe saturating counter: 0..=10 — PSL invariant `r_cnt <= 10` is 1-inductive!
    let safe_src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sat_cnt_safe is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_inc : in  std_logic;
    o_cnt : out unsigned(3 downto 0)
  );
end entity sat_cnt_safe;

architecture rtl of sat_cnt_safe is
  signal r_cnt : unsigned(3 downto 0) := (others => '0');
begin
  o_cnt <= r_cnt;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_cnt <= (others => '0');
      elsif i_inc = '1' and r_cnt < to_unsigned(10, 4) then
        r_cnt <= r_cnt + 1;
      end if;
    end if;
  end process;

  -- psl default clock is rising_edge(i_clk);
  -- psl assert always (r_cnt <= to_unsigned(10, 4));
end architecture rtl;
"#;

    // 2. Buggy counter: wraps past 10 -> falsified!
    let buggy_src = safe_src.replace("and r_cnt < to_unsigned(10, 4)", "");

    let safe_design = elab_src(safe_src, "sat_cnt_safe");
    let buggy_design = elab_src(&buggy_src, "sat_cnt_safe");

    // Always verify SMT-LIB2 inductive step generation (even without external solver)
    let step_cfg = FormalConfig {
        cycles: 2,
        check_psl: true,
        unconstrained_init: true,
        psl_inductive_step: true,
        ..FormalConfig::default()
    };
    let step_low = lower_to_smt2(&safe_design, &step_cfg).expect("inductive step smt2");
    assert!(step_low.smt2.contains("PSL k-induction inductive step"));
    assert!(step_low.smt2.contains("Simple-path constraint"));

    if resolve_solver_bin("z3").is_some() {
        let cfg = FormalConfig {
            cycles: 15,
            check_psl: true,
            ..FormalConfig::default()
        };
        let proved = run_kinduction_proof(&safe_design, &cfg, "z3", DEFAULT_SOLVER_TIMEOUT_MS)
            .expect("k-induction safe");
        assert!(
            matches!(proved.outcome, ProofOutcome::Proved { k } if k == 1),
            "expected PROVED at k=1, got {:?}",
            proved.outcome
        );

        let falsified = run_kinduction_proof(&buggy_design, &cfg, "z3", DEFAULT_SOLVER_TIMEOUT_MS)
            .expect("k-induction buggy");
        assert!(
            matches!(falsified.outcome, ProofOutcome::Falsified { k } if k == 11),
            "expected FALSIFIED at k=11, got {:?}",
            falsified.outcome
        );
        assert!(falsified.counterexample_model.is_some());
    }
}

#[test]
fn formal_equiv_proves_refactored_rtl_and_catches_subtle_bug() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity alu_ref is
  port (
    i_clk : in  std_logic;
    i_a   : in  unsigned(7 downto 0);
    i_b   : in  unsigned(7 downto 0);
    i_sel : in  std_logic;
    o_y   : out unsigned(7 downto 0)
  );
end entity alu_ref;

architecture rtl of alu_ref is
  signal r_y : unsigned(7 downto 0) := (others => '0');
begin
  o_y <= r_y;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_sel = '0' then
        r_y <= i_a + i_b;
      else
        r_y <= i_a xor i_b;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity alu_impl_ok is
  port (
    i_clk : in  std_logic;
    i_a   : in  unsigned(7 downto 0);
    i_b   : in  unsigned(7 downto 0);
    i_sel : in  std_logic;
    o_y   : out unsigned(7 downto 0)
  );
end entity alu_impl_ok;

architecture rtl of alu_impl_ok is
  signal w_add : unsigned(7 downto 0);
  signal w_xor : unsigned(7 downto 0);
  signal r_out : unsigned(7 downto 0) := (others => '0');
begin
  -- Refactored into explicit combinational wires + mux
  w_add <= i_b + i_a;
  w_xor <= (i_a and not i_b) or (not i_a and i_b);
  o_y   <= r_out;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      case i_sel is
        when '0' => r_out <= w_add;
        when others => r_out <= w_xor;
      end case;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity alu_impl_buggy is
  port (
    i_clk : in  std_logic;
    i_a   : in  unsigned(7 downto 0);
    i_b   : in  unsigned(7 downto 0);
    i_sel : in  std_logic;
    o_y   : out unsigned(7 downto 0)
  );
end entity alu_impl_buggy;

architecture rtl of alu_impl_buggy is
  signal r_out : unsigned(7 downto 0) := (others => '0');
begin
  o_y <= r_out;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_sel = '0' then
        if i_a = x"A5" and i_b = x"5A" then
          r_out <= x"00"; -- hidden corner-case bug!
        else
          r_out <= i_a + i_b;
        end if;
      else
        r_out <= i_a xor i_b;
      end if;
    end if;
  end process;
end architecture rtl;
"#;

    let ref_d = elab_src(src, "alu_ref");
    let ok_d = elab_src(src, "alu_impl_ok");
    let bug_d = elab_src(src, "alu_impl_buggy");

    let ecfg = EquivConfig {
        cycles: 4,
        prove: true,
        ..EquivConfig::default()
    };
    let miter = lower_equiv_to_smt2(&ref_d, &ok_d, &ecfg, false).expect("miter smt2");
    assert!(miter.smt2.contains("ref__"));
    assert!(miter.smt2.contains("impl__"));
    assert_eq!(miter.matched_outputs, vec!["o_y"]);

    if resolve_solver_bin("z3").is_some() {
        let ok_rep = run_equiv_check(&ref_d, &ok_d, &ecfg, "z3").expect("equiv ok");
        assert!(
            matches!(ok_rep.outcome, EquivOutcome::ProvedEquivalent { .. }),
            "expected PROVED EQUIVALENT, got {:?}",
            ok_rep.outcome
        );

        let bug_rep = run_equiv_check(&ref_d, &bug_d, &ecfg, "z3").expect("equiv buggy");
        assert!(
            matches!(bug_rep.outcome, EquivOutcome::NotEquivalent { .. }),
            "expected NOT EQUIVALENT, got {:?}",
            bug_rep.outcome
        );
        assert!(bug_rep.counterexample_model.is_some());
    }
}

#[test]
fn snapshot_state_override_teleports_formal_past_deep_counter() {
    // A counter that only unlocks `o_hit = '1'` when `r_cnt >= 200` and `i_key * 3 + i_salt = 0x123`.
    // Starting from `r_cnt = 0`, 4-cycle BMC is UNSAT. Starting from a frozen snapshot override
    // `r_cnt = 200`, 2-cycle QF_BV SMT cracks the computed key equation instantly!
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity deep_concolic_dut is
  port (
    i_clk  : in  std_logic;
    i_key  : in  unsigned(7 downto 0);
    i_salt : in  unsigned(7 downto 0);
    o_hit  : out std_logic
  );
end entity deep_concolic_dut;

architecture rtl of deep_concolic_dut is
  signal r_cnt : unsigned(7 downto 0) := (others => '0');
  signal r_hit : std_logic := '0';
begin
  o_hit <= r_hit;
  process(i_clk)
    variable v_sum : unsigned(7 downto 0);
  begin
    if rising_edge(i_clk) then
      if r_cnt < to_unsigned(200, 8) then
        r_cnt <= r_cnt + 1;
      else
        v_sum := (i_key + i_key + i_key) + i_salt;
        if v_sum = to_unsigned(171, 8) and i_key > to_unsigned(40, 8) then
          r_hit <= '1';
        end if;
      end if;
    end if;
  end process;
end architecture rtl;
"#;
    let design = elab_src(src, "deep_concolic_dut");
    let r_cnt_sig = design
        .signals
        .iter()
        .find(|s| s.display_name == "r_cnt")
        .expect("r_cnt")
        .id;

    if resolve_solver_bin("z3").is_some() {
        // Without snapshot override: unreachable in 2 cycles!
        let cold_cfg = FormalConfig {
            cycles: 2,
            target: Some(("o_hit".to_owned(), "1".to_owned())),
            ..FormalConfig::default()
        };
        let cold_low = lower_to_smt2(&design, &cold_cfg).expect("cold smt2");
        let cold_res = solve_smt2(&cold_low.smt2, "z3").expect("cold z3");
        assert_eq!(cold_res.status, "unsat", "should be unreachable from r_cnt=0 in 2 cycles");

        // With CoW snapshot override `r_cnt = 200`: SAT immediately in 2 cycles!
        let hot_cfg = FormalConfig {
            cycles: 2,
            target: Some(("o_hit".to_owned(), "1".to_owned())),
            init_state_overrides: vec![(r_cnt_sig, 200)],
            ..FormalConfig::default()
        };
        let hot_low = lower_to_smt2(&design, &hot_cfg).expect("hot smt2");
        let hot_res = solve_smt2(&hot_low.smt2, "z3").expect("hot z3");
        assert_eq!(
            hot_res.status, "sat",
            "expected SAT from frozen snapshot r_cnt=200!"
        );
    }
}
