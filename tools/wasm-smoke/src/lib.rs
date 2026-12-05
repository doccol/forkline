//! Tiny wasm32 smoke of the testbench SDK plus one CoW fuzz campaign.

const SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity w3_cnt is
  port (
    i_Clk : in std_logic;
    i_Rst : in std_logic;
    i_En  : in std_logic;
    o_Cnt : out unsigned(7 downto 0)
  );
end entity w3_cnt;

architecture rtl of w3_cnt is
  signal cnt : unsigned(7 downto 0) := (others => '0');
begin
  process (i_Clk) is
  begin
    if rising_edge(i_Clk) then
      if i_Rst = '1' then
        cnt <= (others => '0');
      elsif i_En = '1' then
        cnt <= cnt + 1;
      end if;
    end if;
  end process;
  o_Cnt <= cnt;
end architecture rtl;
"#;

#[unsafe(no_mangle)]
pub extern "C" fn smoke() -> i32 {
    match tb_flow() {
        0 => fuzz_once(),
        rc => rc,
    }
}

fn tb_flow() -> i32 {
    let mut tb = match forkline_sim::tb::ForklineTb::from_source(
        SRC,
        "w3_cnt",
        &forkline_elab::ElabOptions::new(),
    ) {
        Ok(tb) => tb,
        Err(_) => return 1,
    };
    tb.set_quiet(true);
    if tb.set_bits("i_Rst", "1").is_err() || tb.set_bits("i_En", "0").is_err() {
        return 1;
    }
    if tb.tick_clock("i_Clk", 2, 5).is_err() {
        return 1;
    }
    if tb.set_bits("i_Rst", "0").is_err() {
        return 1;
    }
    let clk = match tb.sig("i_Clk") {
        Ok(id) => id,
        Err(_) => return 1,
    };
    let en = match tb.sig("i_En") {
        Ok(id) => id,
        Err(_) => return 1,
    };
    let cnt = match tb.sig("o_Cnt") {
        Ok(id) => id,
        Err(_) => return 1,
    };
    let ones = [1i64; 10];
    let traces = tb.run_cycles_batch(clk, 5, &[(en, &ones)], &[cnt]);
    if traces.first().and_then(|col| col.last().copied()) != Some(Some(10)) {
        return 1;
    }
    tb.snapshot("s");
    let more = [1i64; 5];
    let _ = tb.run_cycles_batch(clk, 5, &[(en, &more)], &[cnt]);
    if tb.restore("s").is_err() {
        return 2;
    }
    if tb.get_int_id(cnt) == Some(10) { 0 } else { 2 }
}

fn fuzz_once() -> i32 {
    let mut db = forkline_base::SourceDb::new();
    let fid = db.add_file("w3_cnt.vhd", SRC.to_owned());
    let parsed = forkline_syntax::parse(fid, SRC);
    if parsed.diags.has_errors() {
        return 3;
    }
    let mut ws = forkline_sema::SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, SRC);
    ws.analyze_all();
    let design = match forkline_elab::elaborate(
        &mut ws,
        &db,
        "w3_cnt",
        &forkline_elab::ElabOptions::new(),
    ) {
        Ok(design) => design,
        Err(_) => return 3,
    };
    let mut cfg = forkline_sim::fuzz::FuzzConfig::default();
    cfg.max_iters = 200;
    cfg.budget_ms = 0;
    cfg.jobs = 0;
    match forkline_sim::fuzz::run_cow_fuzz_campaign(&design, Some(&db), &cfg) {
        Ok(report) if report.iterations > 0 => 0,
        _ => 3,
    }
}
