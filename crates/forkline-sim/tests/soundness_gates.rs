//! M19 Pillar 5 Soundness Gates:
//!   1. Coverage Engine Parity: Bytecode-instrumented execution == pure `EvalCtx` execution
//!      (statement, branch, toggle, and FSM hit counts match bit-for-bit).
//!   2. Fault COI Pruning Soundness: `--coi-prune` never prunes any site that unpruned simulation
//!      classifies as `Detected` or `Undetected`.
//!   3. Static CDC Benchmark Suite: zero false negatives on unsynchronized single-bit crossings,
//!      multi-bit buses without Gray/handshake, and combinational logic before synchronizers;
//!      clean PASS on proper 2-FF single-bit synchronizer.

use std::collections::HashMap;

use forkline_base::SourceDb;
use forkline_elab::{CdcConfig, ElabOptions, analyze_cdc, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::{
    FaultClass, FaultConfig, FaultModel, Simulator, coverage_to_json, run_cow_fault_campaign,
};

fn elab(src: &str, top: &str) -> (forkline_elab::ElaboratedDesign, SourceDb) {
    let mut db = SourceDb::new();
    let fid = db.add_file(format!("{top}.vhd"), src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors for `{top}`: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).unwrap();
    (design, db)
}

#[test]
fn coverage_bytecode_on_equals_eval_ctx_off_bit_for_bit() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cov_parity_dut is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_go  : in  std_logic;
    i_val : in  unsigned(7 downto 0);
    o_acc : out unsigned(7 downto 0)
  );
end entity;

architecture rtl of cov_parity_dut is
  type t_st is (IDLE, RUN, DONE);
  signal r_st  : t_st := IDLE;
  signal r_acc : unsigned(7 downto 0) := (others => '0');
begin
  process(i_clk)
    variable v_tmp : unsigned(7 downto 0) := (others => '0');
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_st  <= IDLE;
        r_acc <= (others => '0');
      else
        case r_st is
          when IDLE =>
            if i_go = '1' then
              r_acc <= i_val;
              r_st  <= RUN;
            end if;
          when RUN =>
            v_tmp := r_acc + to_unsigned(3, 8);
            if v_tmp > to_unsigned(20, 8) then
              r_acc <= v_tmp xor x"55";
              r_st  <= DONE;
            elsif v_tmp > to_unsigned(10, 8) then
              r_acc <= v_tmp + to_unsigned(1, 8);
            else
              r_acc <= v_tmp;
            end if;
          when DONE =>
            r_st <= IDLE;
        end case;
      end if;
    end if;
  end process;
  o_acc <= r_acc;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_cov_parity is end entity;

architecture sim of tb_cov_parity is
  signal clk  : std_logic := '0';
  signal rst  : std_logic := '1';
  signal go   : std_logic := '0';
  signal val  : unsigned(7 downto 0) := to_unsigned(4, 8);
  signal acc  : unsigned(7 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.cov_parity_dut
    port map (i_clk => clk, i_rst => rst, i_go => go, i_val => val, o_acc => acc);

  process
  begin
    rst <= '1';
    wait until rising_edge(clk);
    rst <= '0';
    go  <= '1';
    for i in 1 to 12 loop
      wait until rising_edge(clk);
    end loop;
    done <= true;
    wait;
  end process;
end architecture;
"#;

    let (design, db) = elab(src, "tb_cov_parity");

    // Run 1: Bytecode VM instrumented coverage
    let mut sim_vm = Simulator::new(&design);
    sim_vm.set_quiet(true);
    let plan_vm = sim_vm.enable_coverage(Some(&db));
    sim_vm.run_until(300_000_000);
    let cov_vm = sim_vm
        .state
        .coverage
        .as_deref()
        .map(|c| coverage_to_json(&design, Some(&db), &plan_vm, c).to_string_pretty())
        .unwrap();

    // Run 2: Pure EvalCtx (`new_eval_only`)
    let mut sim_eval = Simulator::new_eval_only(&design);
    sim_eval.set_quiet(true);
    let plan_eval = sim_eval.enable_coverage(Some(&db));
    sim_eval.run_until(300_000_000);
    let cov_eval = sim_eval
        .state
        .coverage
        .as_deref()
        .map(|c| coverage_to_json(&design, Some(&db), &plan_eval, c).to_string_pretty())
        .unwrap();

    assert_eq!(sim_vm.state.errors, 0);
    assert_eq!(sim_eval.state.errors, 0);
    assert_eq!(
        sim_vm.state.effective, sim_eval.state.effective,
        "final signal slab diverged between VM and EvalCtx"
    );
    assert_eq!(
        cov_vm, cov_eval,
        "coverage JSON diverged between bytecode VM and EvalCtx!"
    );
}

#[test]
fn fault_coi_pruning_never_masks_detected_or_undetected_faults() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity coi_sound_dut is
  port (
    i_clk : in  std_logic;
    i_d   : in  std_logic_vector(3 downto 0);
    o_q   : out std_logic_vector(3 downto 0);
    o_err : out std_logic
  );
end entity;

architecture rtl of coi_sound_dut is
  signal r_data : std_logic_vector(3 downto 0) := (others => '0');
  signal r_par  : std_logic := '0';
  signal r_dead : std_logic_vector(3 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_data <= i_d;
      r_par  <= i_d(0) xor i_d(1) xor i_d(2) xor i_d(3);
      r_dead <= not r_dead; -- structurally unobservable!
    end if;
  end process;
  o_q   <= r_data;
  o_err <= r_par xor (r_data(0) xor r_data(1) xor r_data(2) xor r_data(3));
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity tb_coi_sound is end entity;

architecture sim of tb_coi_sound is
  signal clk  : std_logic := '0';
  signal d    : std_logic_vector(3 downto 0) := "1010";
  signal q    : std_logic_vector(3 downto 0);
  signal err  : std_logic;
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.coi_sound_dut
    port map (i_clk => clk, i_d => d, o_q => q, o_err => err);

  process
  begin
    for i in 1 to 6 loop
      wait until rising_edge(clk);
      wait for 1 ns;
      if err = '1' then
        report "FI_DETECTED";
      end if;
      if i >= 2 and q /= "1010" then
        report "FI_OUT_MISMATCH";
      end if;
    end loop;
    done <= true;
    wait;
  end process;
end architecture;
"#;

    let (design, _) = elab(src, "tb_coi_sound");
    let base_cfg = FaultConfig {
        scope: ".tb_coi_sound.u_dut".to_owned(),
        include_prefix: "r_".to_owned(),
        inject_times_ns: vec![22],
        stop_ns: 90,
        detect_substr: "FI_DETECTED".to_owned(),
        out_substr: "FI_OUT_MISMATCH".to_owned(),
        model: FaultModel::Seu,
        coi_prune: false,
        threads: 1,
        ..FaultConfig::default()
    };

    let unpruned = run_cow_fault_campaign(&design, &base_cfg);
    let mut pruned_cfg = base_cfg.clone();
    pruned_cfg.coi_prune = true;
    let pruned = run_cow_fault_campaign(&design, &pruned_cfg);

    assert_eq!(pruned.pruned_coi, 4, "expected 4 bits of r_dead COI-pruned");
    assert_eq!(
        pruned.detected, unpruned.detected,
        "COI pruning changed detected count!"
    );

    let unpruned_map: HashMap<(&str, usize, u64), FaultClass> = unpruned
        .rows
        .iter()
        .map(|r| ((r.path.as_str(), r.bit, r.time_ns), r.class))
        .collect();
    for row in &pruned.rows {
        if row.class == FaultClass::PrunedCoi {
            let actual = unpruned_map[&(row.path.as_str(), row.bit, row.time_ns)];
            assert!(
                !matches!(actual, FaultClass::Detected | FaultClass::Undetected),
                "COI unsoundly pruned observable fault {}[{}] (unpruned={actual:?})",
                row.path,
                row.bit
            );
        }
    }
}

#[test]
fn cdc_zero_false_negative_benchmark_suite() {
    // 1. Clean 2-FF single-bit synchronizer -> PASS (0 findings)
    let clean_sync = r#"
library ieee;
use ieee.std_logic_1164.all;

entity cdc_clean_2ff is
  port (
    clk_a : in  std_logic;
    clk_b : in  std_logic;
    i_sig : in  std_logic;
    o_sig : out std_logic
  );
end entity;

architecture rtl of cdc_clean_2ff is
  signal r_src : std_logic := '0';
  signal r_s1  : std_logic := '0';
  signal r_s2  : std_logic := '0';
begin
  process(clk_a)
  begin
    if rising_edge(clk_a) then
      r_src <= i_sig;
    end if;
  end process;

  process(clk_b)
  begin
    if rising_edge(clk_b) then
      r_s1 <= r_src;
      r_s2 <= r_s1;
    end if;
  end process;
  o_sig <= r_s2;
end architecture;
"#;
    let (d_clean, _) = elab(clean_sync, "cdc_clean_2ff");
    let r_clean = analyze_cdc(&d_clean, &CdcConfig::default());
    assert!(
        r_clean.ok,
        "clean 2-FF sync had unexpected CDC findings: {:?}",
        r_clean.findings
    );

    // 2. Unsynchronized single-bit crossing -> MUST flag (zero false negatives!)
    let unsync_bit = r#"
library ieee;
use ieee.std_logic_1164.all;

entity cdc_unsync_bit is
  port (
    clk_a : in  std_logic;
    clk_b : in  std_logic;
    i_sig : in  std_logic;
    o_sig : out std_logic
  );
end entity;

architecture rtl of cdc_unsync_bit is
  signal r_src : std_logic := '0';
  signal r_dst : std_logic := '0';
begin
  process(clk_a)
  begin
    if rising_edge(clk_a) then
      r_src <= i_sig;
    end if;
  end process;

  process(clk_b)
  begin
    if rising_edge(clk_b) then
      r_dst <= r_src;
    end if;
  end process;
  o_sig <= r_dst;
end architecture;
"#;
    let (d_bit, _) = elab(unsync_bit, "cdc_unsync_bit");
    let r_bit = analyze_cdc(&d_bit, &CdcConfig::default());
    assert!(!r_bit.ok && !r_bit.findings.is_empty(), "CDC missed unsynchronized 1-bit crossing!");

    // 3. Unsynchronized multi-bit bus crossing -> MUST flag!
    let unsync_bus = r#"
library ieee;
use ieee.std_logic_1164.all;

entity cdc_unsync_bus is
  port (
    clk_a : in  std_logic;
    clk_b : in  std_logic;
    i_bus : in  std_logic_vector(7 downto 0);
    o_bus : out std_logic_vector(7 downto 0)
  );
end entity;

architecture rtl of cdc_unsync_bus is
  signal r_src : std_logic_vector(7 downto 0) := (others => '0');
  signal r_s1  : std_logic_vector(7 downto 0) := (others => '0');
  signal r_s2  : std_logic_vector(7 downto 0) := (others => '0');
begin
  process(clk_a)
  begin
    if rising_edge(clk_a) then
      r_src <= i_bus;
    end if;
  end process;

  process(clk_b)
  begin
    if rising_edge(clk_b) then
      r_s1 <= r_src;
      r_s2 <= r_s1;
    end if;
  end process;
  o_bus <= r_s2;
end architecture;
"#;
    let (d_bus, _) = elab(unsync_bus, "cdc_unsync_bus");
    let r_bus = analyze_cdc(&d_bus, &CdcConfig::default());
    assert!(
        !r_bus.ok && !r_bus.findings.is_empty(),
        "CDC missed unsynchronized multi-bit bus crossing!"
    );

    // 4. Combinational glue before 2-FF synchronizer -> MUST flag!
    let comb_before_sync = r#"
library ieee;
use ieee.std_logic_1164.all;

entity cdc_comb_glue is
  port (
    clk_a : in  std_logic;
    clk_b : in  std_logic;
    i_a   : in  std_logic;
    i_b   : in  std_logic;
    o_sig : out std_logic
  );
end entity;

architecture rtl of cdc_comb_glue is
  signal r_a  : std_logic := '0';
  signal r_b  : std_logic := '0';
  signal w_gl : std_logic;
  signal r_s1 : std_logic := '0';
  signal r_s2 : std_logic := '0';
begin
  process(clk_a)
  begin
    if rising_edge(clk_a) then
      r_a <= i_a;
      r_b <= i_b;
    end if;
  end process;

  w_gl <= r_a and r_b;

  process(clk_b)
  begin
    if rising_edge(clk_b) then
      r_s1 <= w_gl;
      r_s2 <= r_s1;
    end if;
  end process;
  o_sig <= r_s2;
end architecture;
"#;
    let (d_comb, _) = elab(comb_before_sync, "cdc_comb_glue");
    let r_comb = analyze_cdc(&d_comb, &CdcConfig::default());
    assert!(
        !r_comb.ok && !r_comb.findings.is_empty(),
        "CDC missed combinational glue before synchronizer!"
    );
}
