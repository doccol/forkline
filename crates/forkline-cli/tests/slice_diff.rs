
use forkline_base::Json;

const TB: &str = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (
    clk : in std_logic;
    i_d : in std_logic_vector(7 downto 0)
  );
end entity dut;

architecture rtl of dut is
  signal r_q   : std_logic_vector(7 downto 0) := (others => '0');
  signal r_out : std_logic_vector(7 downto 0) := (others => '0');
begin
  process(clk)
  begin
    if rising_edge(clk) then
      r_q <= i_d;
      r_out <= r_q;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb is
end entity tb;

architecture sim of tb is
  signal clk : std_logic := '0';
  signal i_d : std_logic_vector(7 downto 0) := (others => '0');
begin
  clk <= not clk after 5 ns;
  u_dut : entity work.dut port map (clk => clk, i_d => i_d);

  process
  begin
    i_d <= "10101010";
    wait;
  end process;
end architecture sim;
"#;

fn json_line(v: &Json) -> Option<u64> {
    match v.get("line") {
        Some(Json::UInt(n)) => Some(*n),
        Some(Json::Int(n)) if *n >= 0 => Some(*n as u64),
        _ => None,
    }
}

fn hops_of(v: &Json) -> Vec<&Json> {
    let key = if v.get("chain").is_some() { "chain" } else { "hops" };
    match v.get(key) {
        Some(Json::Array(items)) => items.iter().collect(),
        _ => Vec::new(),
    }
}

#[test]
fn cli_diff_and_slice_pinpoint_inject() {
    let tmp = std::env::temp_dir().join(format!("forkline-slice-diff-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let vhd = tmp.join("tb.vhd");
    std::fs::write(&vhd, TB).unwrap();
    let bin = env!("CARGO_BIN_EXE_forkline");
    let rq_line = TB
        .lines()
        .position(|l| l.contains("r_q <= i_d"))
        .unwrap() as u64
        + 1;
    let rout_line = TB
        .lines()
        .position(|l| l.contains("r_out <= r_q"))
        .unwrap() as u64
        + 1;

    let diff = cached_cmd(bin)
        .args([
            "diff",
            "--top",
            "tb",
            "--inject",
            ".tb.u_dut.r_q",
            "--bit",
            "0",
            "--at",
            "15ns",
            "--stop",
            "40ns",
            "--sig",
            ".tb.u_dut.r_out",
            "--json",
            vhd.to_str().unwrap(),
        ])
        .output()
        .expect("spawn diff");
    assert!(
        diff.status.success(),
        "diff status {:?} stderr {} stdout {}",
        diff.status,
        String::from_utf8_lossy(&diff.stderr),
        String::from_utf8_lossy(&diff.stdout)
    );
    let diff_txt = String::from_utf8_lossy(&diff.stdout);
    let diff_json = Json::parse(diff_txt.trim()).expect("diff json");
    assert_eq!(diff_json.get("ok").and_then(|j| j.as_bool()), Some(true));
    assert_eq!(diff_json.get("cmd").and_then(|j| j.as_str()), Some("diff"));
    let root = diff_json.get("root").expect("root");
    let path = root.get("path").and_then(|j| j.as_str()).unwrap_or("");
    assert!(
        path == "r_q" || path.ends_with("r_q"),
        "root path {path}"
    );
    let kind = root.get("kind").and_then(|j| j.as_str()).unwrap_or("");
    if let Some(line) = json_line(root) {
        let injected = kind.to_ascii_lowercase().contains("force")
            || kind.to_ascii_lowercase().contains("deposit");
        assert!(
            line == rq_line || injected,
            "root line {line} kind {kind}"
        );
    } else {
        assert!(
            kind.to_ascii_lowercase().contains("force")
                || kind.to_ascii_lowercase().contains("deposit"),
            "root kind {kind} path {path}"
        );
    }
    let chain = hops_of(&diff_json);
    assert!(!chain.is_empty(), "diff chain empty: {diff_txt}");

    let slice = cached_cmd(bin)
        .args([
            "slice",
            "--top",
            "tb",
            "--sig",
            ".tb.u_dut.r_out",
            "--stop",
            "40ns",
            "--inject",
            ".tb.u_dut.r_q",
            "--bit",
            "0",
            "--at-inject",
            "15ns",
            "--json",
            vhd.to_str().unwrap(),
        ])
        .output()
        .expect("spawn slice");
    assert!(
        slice.status.success(),
        "slice status {:?} stderr {} stdout {}",
        slice.status,
        String::from_utf8_lossy(&slice.stderr),
        String::from_utf8_lossy(&slice.stdout)
    );
    let slice_txt = String::from_utf8_lossy(&slice.stdout);
    let slice_json = Json::parse(slice_txt.trim()).expect("slice json");
    assert_eq!(slice_json.get("ok").and_then(|j| j.as_bool()), Some(true));
    let hops = match slice_json.get("hops") {
        Some(Json::Array(items)) => items,
        _ => panic!("hops missing: {slice_txt}"),
    };
    assert!(
        hops.iter().any(|h| {
            h.get("path")
                .and_then(|j| j.as_str())
                .is_some_and(|p| p.ends_with("r_q") || p.ends_with("r_out"))
        }),
        "slice paths {slice_txt}"
    );
    assert!(
        hops.iter().any(|h| {
            let line = json_line(h);
            let snip = h.get("snippet").and_then(|j| j.as_str()).unwrap_or("");
            match line {
                Some(n) if n == rout_line || n == rq_line => true,
                Some(n) if n > 0 && (snip.contains("r_out") || snip.contains("r_q")) => true,
                _ => false,
            }
        }),
        "expected a source line on r_out <= r_q or r_q <= i_d: {slice_txt}"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_help_filter_fail_on_timeout_and_unknown_flag_guards() {
    let bin = env!("CARGO_BIN_EXE_forkline");

    // 1. Subcommand `--help` works on every command without requiring `--top`
    for sub in ["formal", "eq", "diff", "slice", "cdc", "test", "sim", "cov", "fault", "fuzz"] {
        let out = cached_cmd(bin)
            .args([sub, "--help"])
            .output()
            .expect("spawn help");
        assert!(
            out.status.success(),
            "`forkline {sub} --help` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let txt = String::from_utf8_lossy(&out.stdout);
        assert!(
            txt.contains("Usage:"),
            "`forkline {sub} --help` missing Usage: {txt}"
        );
    }

    // 2. Unknown flags are rejected explicitly instead of silently treated as file paths
    let bad = cached_cmd(bin)
        .args(["test", "--definitely-not-a-flag", "."])
        .output()
        .expect("spawn bad flag");
    assert!(!bad.status.success());
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("unknown option"),
        "expected unknown option diagnostic, got: {}",
        String::from_utf8_lossy(&bad.stderr)
    );

    // 3. `forkline test --filter` + `--fail-on-timeout` + `--require-finish`
    let tmp = std::env::temp_dir().join(format!(
        "forkline_cli_ux_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir");
    let vhd = tmp.join("benches.vhd");
    std::fs::write(
        &vhd,
        r#"
library ieee;
use ieee.std_logic_1164.all;
use std.env.all;

entity tb_finishes is end entity;
architecture a of tb_finishes is
begin
  process
  begin
    wait for 5 ns;
    report "FINISH_OK" severity note;
    finish;
  end process;
end architecture;

entity tb_hangs is end entity;
architecture a of tb_hangs is
  signal clk : std_logic := '0';
begin
  process
  begin
    clk <= not clk;
    wait for 5 ns;
  end process;
  process
  begin
    report "STUCK_WAITING_LOCK" severity note;
    wait;
  end process;
end architecture;
"#,
    )
    .expect("write benches.vhd");

    // `--filter tb_finishes --require-finish --json` runs ONLY tb_finishes (1/1 PASS, stop_reason=finished)
    let pass_out = cached_cmd(bin)
        .args([
            "test",
            "--filter",
            "tb_finishes",
            "--stop",
            "100ns",
            "--require-finish",
            "--json",
            vhd.to_str().unwrap(),
        ])
        .output()
        .expect("spawn test filter");
    assert!(
        pass_out.status.success(),
        "expected filtered finish bench to pass: {}",
        String::from_utf8_lossy(&pass_out.stderr)
    );
    let pass_json =
        Json::parse(String::from_utf8_lossy(&pass_out.stdout).trim()).expect("pass json");
    assert_eq!(pass_json.get("total").and_then(|j| j.as_u64()), Some(1));
    assert_eq!(pass_json.get("passed").and_then(|j| j.as_u64()), Some(1));

    // `--filter tb_hangs --fail-on-timeout` fails loudly and surfaces the last report note!
    let hang_out = cached_cmd(bin)
        .args([
            "test",
            "--filter",
            "tb_hangs",
            "--stop",
            "50ns",
            "--fail-on-timeout",
            "--json",
            vhd.to_str().unwrap(),
        ])
        .output()
        .expect("spawn test hang");
    assert!(
        !hang_out.status.success(),
        "expected hung bench with --fail-on-timeout to FAIL, stdout={} stderr={}",
        String::from_utf8_lossy(&hang_out.stdout),
        String::from_utf8_lossy(&hang_out.stderr)
    );
    let hang_txt = String::from_utf8_lossy(&hang_out.stdout);
    assert!(
        hang_txt.contains("time_limit") && hang_txt.contains("STUCK_WAITING_LOCK"),
        "expected time_limit + last note in hang output: {hang_txt}"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_fuzz_end_to_end_and_check_disk_cache() {
    let bin = env!("CARGO_BIN_EXE_forkline");
    let tmp = std::env::temp_dir().join(format!("forkline_cli_fuzz_cache_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir");
    let cache_dir = tmp.join("cache");

    let dut = tmp.join("buggy_dut.vhd");
    std::fs::write(
        &dut,
        r#"
library ieee;
use ieee.std_logic_1164.all;

entity buggy_dut is
  port (
    i_clk  : in  std_logic;
    i_rst  : in  std_logic;
    i_cmd  : in  std_logic_vector(7 downto 0);
    o_flag : out std_logic
  );
end entity buggy_dut;

architecture rtl of buggy_dut is
  signal r_armed : std_logic := '0';
begin
  o_flag <= r_armed;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_armed <= '0';
      elsif r_armed = '0' and i_cmd = x"A5" then
        r_armed <= '1';
      elsif r_armed = '1' and i_cmd = x"3C" then
        assert false report "CLI_FUZZ_BOOM" severity failure;
      end if;
    end if;
  end process;
end architecture rtl;
"#,
    )
    .expect("write dut");

    // 1. First `forkline check` populates disk cache; second hits cache (`cached: true`).
    let c1 = cached_cmd(bin)
        .env("FORKLINE_CACHE_DIR", &cache_dir)
        .args(["check", "--json", dut.to_str().unwrap()])
        .output()
        .expect("check 1");
    assert!(c1.status.success(), "check 1 failed: {}", String::from_utf8_lossy(&c1.stderr));
    let c2 = cached_cmd(bin)
        .env("FORKLINE_CACHE_DIR", &cache_dir)
        .args(["check", "--json", dut.to_str().unwrap()])
        .output()
        .expect("check 2");
    assert!(c2.status.success());
    let j2 = Json::parse(String::from_utf8_lossy(&c2.stdout).trim()).expect("check 2 json");
    assert_eq!(j2.get("cached").and_then(|v| v.as_bool()), Some(true));

    // 2. `forkline fuzz` cracks the 2-step magic command sequence, shrinks it, and emits TB + FST + cov!
    let tb_out = tmp.join("tb_repro.vhd");
    let fst_out = tmp.join("repro.fst");
    let cov_out = tmp.join("fuzz.fcov.json");
    let fout = cached_cmd(bin)
        .env("FORKLINE_CACHE_DIR", &cache_dir)
        .args([
            "fuzz",
            "--top",
            "buggy_dut",
            "--budget",
            "3s",
            "--iters",
            "2000",
            "-j",
            "2",
            "--seed",
            "0x1337",
            "--emit-tb",
            tb_out.to_str().unwrap(),
            "--emit-wave",
            fst_out.to_str().unwrap(),
            "--cov",
            cov_out.to_str().unwrap(),
            "--json",
            dut.to_str().unwrap(),
        ])
        .output()
        .expect("run fuzz");
    // Bug found => non-zero exit code!
    assert!(!fout.status.success(), "expected non-zero exit on fuzz finding");
    let fj = Json::parse(String::from_utf8_lossy(&fout.stdout).trim()).expect("fuzz json");
    assert_eq!(fj.get("findings_count").and_then(|v| v.as_u64()), Some(1));
    assert!(tb_out.is_file(), "reproducer TB not emitted");
    assert!(
        std::fs::metadata(&fst_out).map(|m| m.len()).unwrap_or(0) > 64,
        "reproducer FST empty"
    );
    assert!(cov_out.is_file(), "fuzz coverage JSON not emitted");

    // 3. Running `forkline sim` on the emitted reproducer TB reproduces `CLI_FUZZ_BOOM`!
    let sim_out = cached_cmd(bin)
        .env("FORKLINE_CACHE_DIR", &cache_dir)
        .args([
            "sim",
            "--top",
            "tb_repro",
            "--stop",
            "200ns",
            dut.to_str().unwrap(),
            tb_out.to_str().unwrap(),
        ])
        .output()
        .expect("run sim repro");
    assert!(!sim_out.status.success(), "expected repro TB to fail assertion");
    let sim_combined = format!(
        "{}{}",
        String::from_utf8_lossy(&sim_out.stdout),
        String::from_utf8_lossy(&sim_out.stderr)
    );
    assert!(
        sim_combined.contains("CLI_FUZZ_BOOM"),
        "repro TB output missing CLI_FUZZ_BOOM: {sim_combined}"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_formal_prove_eq_and_concolic_from_sim_cycles() {
    if forkline_formal::resolve_solver_bin("z3").is_none() {
        return;
    }
    let bin = env!("CARGO_BIN_EXE_forkline");
    let tmp = std::env::temp_dir().join(format!("forkline_cli_prove_eq_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir");
    let vhd = tmp.join("prove_eq.vhd");
    std::fs::write(
        &vhd,
        r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cnt_ref is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_val : out unsigned(3 downto 0)
  );
end entity cnt_ref;

architecture rtl of cnt_ref is
  signal r_c : unsigned(3 downto 0) := (others => '0');
begin
  o_val <= r_c;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_c <= (others => '0');
      elsif i_en = '1' and r_c < to_unsigned(9, 4) then
        r_c <= r_c + 1;
      end if;
    end if;
  end process;
  -- psl default clock is rising_edge(i_clk);
  -- psl assert always (r_c <= to_unsigned(9, 4));
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cnt_impl is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_val : out unsigned(3 downto 0)
  );
end entity cnt_impl;

architecture rtl of cnt_impl is
  signal r_q    : unsigned(3 downto 0) := (others => '0');
  signal w_next : unsigned(3 downto 0);
begin
  w_next <= (others => '0') when i_rst = '1' else
            r_q + 1 when (i_en = '1' and r_q /= to_unsigned(9, 4) and r_q < to_unsigned(9, 4)) else
            r_q;
  o_val <= r_q;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_q <= w_next;
    end if;
  end process;
end architecture rtl;
"#,
    )
    .expect("write vhd");

    // 1. `forkline formal --prove` proves `r_c <= 9` for ALL TIME!
    let pout = cached_cmd(bin)
        .args([
            "formal",
            "--top",
            "cnt_ref",
            "--prove",
            "--cycles",
            "5",
            "--solve",
            "z3",
            "--json",
            vhd.to_str().unwrap(),
        ])
        .output()
        .expect("formal --prove");
    assert!(
        pout.status.success(),
        "formal --prove failed: stdout={} stderr={}",
        String::from_utf8_lossy(&pout.stdout),
        String::from_utf8_lossy(&pout.stderr)
    );
    let pj = Json::parse(String::from_utf8_lossy(&pout.stdout).trim()).expect("prove json");
    assert_eq!(pj.get("status").and_then(|v| v.as_str()), Some("proved"));

    // 2. `forkline eq --prove` proves `cnt_ref == cnt_impl`!
    let eqout = cached_cmd(bin)
        .args([
            "eq",
            "--ref",
            "cnt_ref",
            "--impl",
            "cnt_impl",
            "--cycles",
            "5",
            "--solve",
            "z3",
            "--json",
            vhd.to_str().unwrap(),
        ])
        .output()
        .expect("forkline eq");
    assert!(
        eqout.status.success(),
        "forkline eq failed: stdout={} stderr={}",
        String::from_utf8_lossy(&eqout.stdout),
        String::from_utf8_lossy(&eqout.stderr)
    );
    let eqj = Json::parse(String::from_utf8_lossy(&eqout.stdout).trim()).expect("eq json");
    assert_eq!(
        eqj.get("status").and_then(|v| v.as_str()),
        Some("bounded_equivalent")
    );

    // 3. `forkline fuzz --pin ... --concolic z3` cracks an arithmetic sum constraint
    //    `i_a + i_b = 12345` when pure fuzzing has only 3 iterations!
    let driller_vhd = tmp.join("driller.vhd");
    std::fs::write(
        &driller_vhd,
        r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity driller_dut is
  port (
    i_clk  : in  std_logic;
    i_rst  : in  std_logic;
    i_mode : in  std_logic;
    i_a    : in  unsigned(15 downto 0);
    i_b    : in  unsigned(15 downto 0);
    o_hit  : out std_logic
  );
end entity driller_dut;

architecture rtl of driller_dut is
  signal r_hit : std_logic := '0';
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_hit <= '0';
      elsif i_mode = '1' and i_a > to_unsigned(4000, 16) and i_b > to_unsigned(4000, 16)
            and (i_a + i_b) = to_unsigned(12345, 16) then
        r_hit <= '1';
      end if;
    end if;
  end process;
  o_hit <= r_hit;
end architecture rtl;
"#,
    )
    .expect("write driller");

    let fout = cached_cmd(bin)
        .args([
            "fuzz",
            "--top",
            "driller_dut",
            "--pin",
            "i_mode=1",
            "--iters",
            "3",
            "--max-depth",
            "4",
            "--target",
            "o_hit=1",
            "--concolic",
            "z3",
            "--concolic-cycles",
            "4",
            "--json",
            driller_vhd.to_str().unwrap(),
        ])
        .output()
        .expect("forkline fuzz --concolic");
    assert!(
        fout.status.success(),
        "expected concolic fuzz to hit o_hit=1 (exit 0 for --target), got {:?}: stdout={} stderr={}",
        fout.status.code(),
        String::from_utf8_lossy(&fout.stdout),
        String::from_utf8_lossy(&fout.stderr)
    );
    let fj = Json::parse(String::from_utf8_lossy(&fout.stdout).trim()).expect("fuzz json");
    assert_eq!(fj.get("findings_count").and_then(|v| v.as_u64()), Some(1));
    assert!(
        String::from_utf8_lossy(&fout.stdout).contains("via concolic z3"),
        "expected concolic Z3 fallback summary in stdout: {}",
        String::from_utf8_lossy(&fout.stdout)
    );

    // 4. `forkline formal --from-sim-cycles` teleports past reset/boot before solving.
    let fsout = cached_cmd(bin)
        .args([
            "formal",
            "--top",
            "driller_dut",
            "--from-sim-cycles",
            "2",
            "--cycles",
            "3",
            "--target",
            "o_hit=1",
            "--solve",
            "z3",
            "--json",
            driller_vhd.to_str().unwrap(),
        ])
        .output()
        .expect("formal --from-sim-cycles");
    assert!(
        fsout.status.success(),
        "formal --from-sim-cycles failed: stdout={} stderr={}",
        String::from_utf8_lossy(&fsout.stdout),
        String::from_utf8_lossy(&fsout.stderr)
    );
    let fsj = Json::parse(String::from_utf8_lossy(&fsout.stdout).trim()).expect("from-sim json");
    assert_eq!(fsj.get("status").and_then(|v| v.as_str()), Some("sat"));
    assert_eq!(
        fsj.get("from_sim_cycles").and_then(|v| v.as_u64()),
        Some(2)
    );

    // 5. `forkline atpg --prove` + `--emit-tb` + `forkline fault --formal-prove`:
    //    proves masked MSB safe for all time, synthesizes ATPG vectors for bits 0..2,
    //    simulates the generated ATPG VHDL testbench, and upgrades residual fault in `forkline fault`!
    let atpg_vhd = tmp.join("masked_atpg.vhd");
    std::fs::write(
        &atpg_vhd,
        r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity masked_cnt is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_low : out unsigned(3 downto 0)
  );
end entity masked_cnt;

architecture rtl of masked_cnt is
  signal r_cnt : unsigned(3 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_cnt <= (others => '0');
      elsif i_en = '1' then
        r_cnt <= r_cnt + 1;
      end if;
    end if;
  end process;
  o_low <= r_cnt and "0111";
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_masked is
end entity tb_masked;

architecture sim of tb_masked is
  signal s_clk : std_logic := '0';
  signal s_rst : std_logic := '1';
  signal s_en  : std_logic := '0';
  signal s_out : unsigned(3 downto 0);
begin
  u_dut : entity work.masked_cnt
    port map (i_clk => s_clk, i_rst => s_rst, i_en => s_en, o_low => s_out);

  p_stim : process
  begin
    for k in 0 to 15 loop
      if k >= 2 then
        s_rst <= '0';
        s_en  <= '1';
      end if;
      s_clk <= '0'; wait for 5 ns;
      s_clk <= '1'; wait for 5 ns;
      report "FI_OUT=" & integer'image(to_integer(s_out)) severity note;
    end loop;
    wait;
  end process;
end architecture sim;
"#,
    )
    .expect("write masked_atpg.vhd");

    let atpg_tb = tmp.join("tb_masked_cnt_atpg.vhd");
    let aout = cached_cmd(bin)
        .args([
            "atpg",
            "--top",
            "masked_cnt",
            "--prove",
            "--cycles",
            "6",
            "--models",
            "sa0,sa1",
            "--solve",
            "z3",
            "--emit-tb",
            atpg_tb.to_str().unwrap(),
            "--json",
            atpg_vhd.to_str().unwrap(),
        ])
        .output()
        .expect("forkline atpg");
    assert!(
        aout.status.success(),
        "forkline atpg failed: stdout={} stderr={}",
        String::from_utf8_lossy(&aout.stdout),
        String::from_utf8_lossy(&aout.stderr)
    );
    let aj = Json::parse(String::from_utf8_lossy(&aout.stdout).trim()).expect("atpg json");
    assert_eq!(aj.get("proved_safe").and_then(|v| v.as_u64()), Some(2));
    assert_eq!(aj.get("detectable").and_then(|v| v.as_u64()), Some(6));

    // Simulate the auto-generated ATPG VHDL testbench cleanly!
    let sim_atpg = cached_cmd(bin)
        .args([
            "sim",
            "--top",
            "tb_masked_cnt_atpg",
            "--stop",
            "5us",
            atpg_vhd.to_str().unwrap(),
            atpg_tb.to_str().unwrap(),
        ])
        .output()
        .expect("sim atpg tb");
    assert!(
        sim_atpg.status.success(),
        "generated ATPG TB failed to simulate: stdout={} stderr={}",
        String::from_utf8_lossy(&sim_atpg.stdout),
        String::from_utf8_lossy(&sim_atpg.stderr)
    );
    let sim_atpg_out = format!(
        "{}{}",
        String::from_utf8_lossy(&sim_atpg.stdout),
        String::from_utf8_lossy(&sim_atpg.stderr)
    );
    assert!(
        sim_atpg_out.contains("ATPG_SUITE_DONE patterns=6"),
        "missing ATPG_SUITE_DONE: {sim_atpg_out}"
    );

    // 6. `forkline fault --formal-prove z3 --formal-dut masked_cnt`:
    //    bit 3 SA1 is masked in simulation -> formal k-induction proves it SAFE FOR ALL TIME,
    //    while bits 0..2 SA1 are confirmed formally detectable with ATPG witnesses!
    let fltout = cached_cmd(bin)
        .args([
            "fault",
            "--top",
            "tb_masked",
            "--scope",
            ".tb_masked.u_dut",
            "--model",
            "sa1",
            "--at",
            "30ns",
            "--stop",
            "200ns",
            "--formal-prove",
            "z3",
            "--formal-dut",
            "masked_cnt",
            "--formal-cycles",
            "6",
            "--json",
            atpg_vhd.to_str().unwrap(),
        ])
        .output()
        .expect("forkline fault --formal-prove");
    assert!(
        fltout.status.success(),
        "forkline fault --formal-prove failed: stdout={} stderr={}",
        String::from_utf8_lossy(&fltout.stdout),
        String::from_utf8_lossy(&fltout.stderr)
    );
    let fltj = Json::parse(String::from_utf8_lossy(&fltout.stdout).trim()).expect("fault json");
    assert_eq!(
        fltj.get("formal_proved_safe").and_then(|v| v.as_u64()),
        Some(1),
        "expected bit 3 SA1 to be upgraded to formal_proved_safe == 1, got: {}",
        String::from_utf8_lossy(&fltout.stdout)
    );
    assert!(
        fltj.get("formal_detectable")
            .and_then(|v| v.as_u64())
            .unwrap_or(0)
            >= 1,
        "expected active bits to be formally detectable with ATPG witnesses, got: {}",
        String::from_utf8_lossy(&fltout.stdout)
    );

    // 7. `forkline why` auto-root-cause & `--whatif` + `--emit-wave` Dual-Universe VCD!
    let why_vhd = tmp.join("why_cli.vhd");
    std::fs::write(
        &why_vhd,
        r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_why_cli is
end entity tb_why_cli;

architecture sim of tb_why_cli is
  signal s_clk : std_logic := '0';
  signal r_cnt : unsigned(7 downto 0) := (others => '0');
begin
  process(s_clk)
  begin
    if rising_edge(s_clk) then
      if r_cnt = to_unsigned(2, 8) then
        r_cnt <= r_cnt + 2;
      else
        r_cnt <= r_cnt + 1;
      end if;
    end if;
  end process;

  p_tb : process
  begin
    for k in 1 to 4 loop
      s_clk <= '0'; wait for 5 ns;
      s_clk <= '1'; wait for 5 ns;
    end loop;
    assert r_cnt = to_unsigned(4, 8) report "CLI_OFF_BY_ONE" severity error;
    wait;
  end process;
end architecture sim;
"#,
    )
    .expect("write why_cli.vhd");

    let wout = cached_cmd(bin)
        .args([
            "why",
            "--top",
            "tb_why_cli",
            "--stop",
            "100ns",
            "--json",
            why_vhd.to_str().unwrap(),
        ])
        .output()
        .expect("forkline why");
    assert!(
        wout.status.success(),
        "forkline why failed: stdout={} stderr={}",
        String::from_utf8_lossy(&wout.stdout),
        String::from_utf8_lossy(&wout.stderr)
    );
    let wj = Json::parse(String::from_utf8_lossy(&wout.stdout).trim()).expect("why json");
    assert_eq!(wj.get("failed").and_then(|v| v.as_bool()), Some(true));
    assert!(
        wj.get("curing_causes_count")
            .and_then(|v| v.as_u64())
            .unwrap_or(0)
            >= 1,
        "expected curing root cause in JSON: {}",
        String::from_utf8_lossy(&wout.stdout)
    );

    let dual_vcd = tmp.join("dual_compare.vcd");
    let wiout = cached_cmd(bin)
        .args([
            "whatif",
            "--top",
            "tb_why_cli",
            "--whatif",
            "r_cnt:=3@25ns",
            "--stop",
            "100ns",
            "--emit-wave",
            dual_vcd.to_str().unwrap(),
            "--json",
            why_vhd.to_str().unwrap(),
        ])
        .output()
        .expect("forkline whatif");
    assert!(
        wiout.status.success(),
        "forkline whatif failed: stdout={} stderr={}",
        String::from_utf8_lossy(&wiout.stdout),
        String::from_utf8_lossy(&wiout.stderr)
    );
    let wij = Json::parse(String::from_utf8_lossy(&wiout.stdout).trim()).expect("whatif json");
    assert_eq!(wij.get("cured").and_then(|v| v.as_bool()), Some(true));
    let vcd_txt = std::fs::read_to_string(&dual_vcd).expect("read dual vcd");
    assert!(vcd_txt.contains("$scope module orig $end"));
    assert!(vcd_txt.contains("$scope module whatif $end"));

    // 8. `forkline fix`: simulation-verified repair AND Z3 k-induction formal-proved `--psl --apply` repair!
    let fix_sim = cached_cmd(bin)
        .args([
            "fix",
            "--top",
            "tb_why_cli",
            "--stop",
            "100ns",
            "--json",
            why_vhd.to_str().unwrap(),
        ])
        .output()
        .expect("forkline fix sim");
    assert!(
        fix_sim.status.success(),
        "forkline fix sim failed: stdout={} stderr={}",
        String::from_utf8_lossy(&fix_sim.stdout),
        String::from_utf8_lossy(&fix_sim.stderr)
    );
    let fsj2 = Json::parse(String::from_utf8_lossy(&fix_sim.stdout).trim()).expect("fix sim json");
    assert_eq!(fsj2.get("fixed").and_then(|v| v.as_bool()), Some(true));

    // Formal Z3-proved CEGAR repair of an off-by-one saturating counter (`<= 9` -> `< 9`)!
    let sat_bug_vhd = tmp.join("sat_bug.vhd");
    std::fs::write(
        &sat_bug_vhd,
        r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sat_bug is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_val : out unsigned(3 downto 0)
  );
end entity sat_bug;

architecture rtl of sat_bug is
  signal r_c : unsigned(3 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_c <= (others => '0');
      elsif i_en = '1' and r_c <= to_unsigned(9, 4) then
        r_c <= r_c + 1;
      end if;
    end if;
  end process;
  o_val <= r_c;
  -- psl default clock is rising_edge(i_clk);
  -- psl a_bound : assert always (r_c <= to_unsigned(9, 4));
end architecture rtl;
"#,
    )
    .expect("write sat_bug.vhd");

    let fix_psl = cached_cmd(bin)
        .args([
            "fix",
            "--top",
            "sat_bug",
            "--psl",
            "--solve",
            "z3",
            "--cycles",
            "5",
            "--apply",
            "--json",
            sat_bug_vhd.to_str().unwrap(),
        ])
        .output()
        .expect("forkline fix --psl");
    assert!(
        fix_psl.status.success(),
        "forkline fix --psl failed: stdout={} stderr={}",
        String::from_utf8_lossy(&fix_psl.stdout),
        String::from_utf8_lossy(&fix_psl.stderr)
    );
    let fpj = Json::parse(String::from_utf8_lossy(&fix_psl.stdout).trim()).expect("fix psl json");
    assert_eq!(fpj.get("fixed").and_then(|v| v.as_bool()), Some(true));

    // Re-verify the `--apply`-patched file with `forkline formal --prove`: MUST now be PROVED FOR ALL TIME!
    let re_prove = cached_cmd(bin)
        .args([
            "formal",
            "--top",
            "sat_bug",
            "--prove",
            "--cycles",
            "5",
            "--solve",
            "z3",
            "--json",
            sat_bug_vhd.to_str().unwrap(),
        ])
        .output()
        .expect("re-prove patched sat_bug");
    assert!(re_prove.status.success());
    let rpj = Json::parse(String::from_utf8_lossy(&re_prove.stdout).trim()).expect("re-prove json");
    assert_eq!(rpj.get("status").and_then(|v| v.as_str()), Some("proved"));

    // 9. `forkline mutate --elim-equiv z3`: eliminates semantically equivalent mutant
    //    (`r_c < 3` -> `r_c /= 3`) via Z3 while catching real TB blind spots (`survived_distinguishable`)!
    let mut_vhd = tmp.join("sat_mut.vhd");
    std::fs::write(
        &mut_vhd,
        r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sat_mut is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_val : out unsigned(3 downto 0)
  );
end entity sat_mut;

architecture rtl of sat_mut is
  signal r_c : unsigned(3 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_c <= (others => '0');
      elsif i_en = '1' and r_c < to_unsigned(3, 4) then
        r_c <= r_c + 1;
      end if;
    end if;
  end process;
  o_val <= r_c;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_sat_mut is
end entity tb_sat_mut;

architecture sim of tb_sat_mut is
  signal s_clk : std_logic := '0';
  signal s_rst : std_logic := '1';
  signal s_en  : std_logic := '0';
  signal s_val : unsigned(3 downto 0);
begin
  u_dut : entity work.sat_mut
    port map (i_clk => s_clk, i_rst => s_rst, i_en => s_en, o_val => s_val);

  p_tb : process
  begin
    -- Reset for 1 cycle, then count only 2 cycles (never tests saturation at 3!)
    s_rst <= '1'; s_en <= '0';
    s_clk <= '0'; wait for 5 ns; s_clk <= '1'; wait for 5 ns;
    assert s_val = to_unsigned(0, 4) severity error;
    s_rst <= '0'; s_en <= '1';
    s_clk <= '0'; wait for 5 ns; s_clk <= '1'; wait for 5 ns;
    assert s_val = to_unsigned(1, 4) severity error;
    s_clk <= '0'; wait for 5 ns; s_clk <= '1'; wait for 5 ns;
    assert s_val = to_unsigned(2, 4) severity error;
    wait;
  end process;
end architecture sim;
"#,
    )
    .expect("write sat_mut.vhd");

    let mout = cached_cmd(bin)
        .args([
            "mutate",
            "--top",
            "tb_sat_mut",
            "--dut",
            "sat_mut",
            "--elim-equiv",
            "z3",
            "--eq-cycles",
            "6",
            "--stop",
            "100ns",
            "--json",
            mut_vhd.to_str().unwrap(),
        ])
        .output()
        .expect("forkline mutate");
    assert!(
        mout.status.success(),
        "forkline mutate failed: stdout={} stderr={}",
        String::from_utf8_lossy(&mout.stdout),
        String::from_utf8_lossy(&mout.stderr)
    );
    let mj = Json::parse(String::from_utf8_lossy(&mout.stdout).trim()).expect("mutate json");
    let eq_total = mj.get("equivalent_proved").and_then(|v| v.as_u64()).unwrap_or(0)
        + mj.get("equivalent_bounded").and_then(|v| v.as_u64()).unwrap_or(0);
    assert!(
        eq_total >= 1,
        "expected Z3 to eliminate at least 1 equivalent mutant (`< 3` -> `/= 3`), got: {}",
        String::from_utf8_lossy(&mout.stdout)
    );
    assert!(
        mj.get("survived_distinguishable")
            .and_then(|v| v.as_u64())
            .unwrap_or(0)
            >= 1,
        "expected Z3 to flag unverified saturation bound (`< 3` -> `<= 3`) as a true TB blind spot, got: {}",
        String::from_utf8_lossy(&mout.stdout)
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

/// Phase 0 (M27): route the on-disk `.forkline/cache` of every spawned CLI process into
/// cargo's per-target temp dir instead of the crate directory (cargo runs integration
/// tests with CWD = crate root, which previously littered `crates/forkline-cli/.forkline`).
fn cached_cmd<P: AsRef<std::ffi::OsStr>>(program: P) -> std::process::Command {
    let mut c = std::process::Command::new(program);
    // Gate scripts export FORKLINE_NO_CACHE=1; cache tests must not inherit it.
    c.env_remove("FORKLINE_NO_CACHE");
    c.env(
        "FORKLINE_CACHE_DIR",
        std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("forkline-cache"),
    );
    c
}