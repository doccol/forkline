//! Wave 6 (W6-6a): hybrid wait-driven processes whose record locals stay with the
//! interpreter evaluate field reads and calls on them through `InterpExpr`
//! (`case v_Job.kind`, `while alive(v_Job)`), so the process stays compiled.
//! Output must match eval-only.
use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, eval_only: bool) -> (usize, Vec<String>, usize) {
    run_top(src, "tb_w6_rec", eval_only)
}

fn run_top(src: &str, top: &str, eval_only: bool) -> (usize, Vec<String>, usize) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave6_records.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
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
    sim.run_until(10_000_000_000);
    let st = sim.plan.vm_stats();
    (sim.state.errors, sim.state.output_lines.clone(), st.fallback_eval)
}

const SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
package w6_rec_pkg is
  type t_mode is (m_idle, m_run, m_stop);
  type t_job is record
    kind : integer;
    arg  : integer;
    arg2 : integer;
    mode : t_mode;
    flag : std_logic;
  end record;
  procedure next_job (signal clk : in std_logic; n : natural; j : out t_job);
  procedure step (signal clk : in std_logic; j : inout t_job);
  function alive (j : t_job) return boolean;
end package w6_rec_pkg;
package body w6_rec_pkg is
  procedure next_job (signal clk : in std_logic; n : natural; j : out t_job) is
  begin
    wait until rising_edge(clk);
    j.kind := n mod 5;
    j.arg := n * 3;
    j.arg2 := n + 7;
    j.mode := t_mode'val(n mod 3);
    if n mod 2 = 0 then j.flag := '1'; else j.flag := 'H'; end if;
  end procedure;
  procedure step (signal clk : in std_logic; j : inout t_job) is
  begin
    wait until rising_edge(clk);
    j.arg := j.arg - 1;
  end procedure;
  function alive (j : t_job) return boolean is
  begin
    return j.arg > j.arg2 - 6;
  end function;
end package body w6_rec_pkg;
library ieee;
use ieee.std_logic_1164.all;
use work.w6_rec_pkg.all;
entity tb_w6_rec is
end entity tb_w6_rec;
architecture sim of tb_w6_rec is
  signal clk : std_logic := '0';
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done;
  p_main : process
    variable v_Job : t_job;
    variable v_N, acc : integer := 0;
  begin
    for k in 1 to 30 loop
      next_job(clk, k, v_Job);
      v_N := 0;
      case v_Job.kind is
        when 1 =>
          while alive(v_Job) loop
            step(clk, v_Job);
            v_N := v_N + 1;
          end loop;
        when 2 =>
          v_N := v_Job.arg + v_Job.arg2;
        when 3 =>
          if v_Job.mode = m_run then
            v_N := 100;
          elsif v_Job.mode = m_stop and v_Job.flag = '1' then
            v_N := 200;
          else
            v_N := 300;
          end if;
        when others =>
          if to_x01(v_Job.flag) = '1' then v_N := -1; else v_N := -2; end if;
      end case;
      acc := acc + v_N * k;
      report "k=" & integer'image(k) & " n=" & integer'image(v_N) & " mode=" & t_mode'image(v_Job.mode);
    end loop;
    report "acc=" & integer'image(acc) & " t=" & time'image(now);
    done <= true;
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn record_local_field_reads_in_hybrid_process_match_eval() {
    let (e_vm, l_vm, fb_vm) = run(SRC, false);
    let (e_ev, l_ev, _) = run(SRC, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("acc=")), "{l_vm:?}");
    assert_eq!(fb_vm, 0, "record-local process should stay compiled");
}

const SRC_SIG: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
package w6_rs_pkg is
  type t_m2s is record
    we    : std_logic;
    wdata : std_logic_vector(7 downto 0);
  end record;
  procedure fetch (signal clk : in std_logic; n : natural; d : out std_logic_vector(7 downto 0));
end package w6_rs_pkg;
package body w6_rs_pkg is
  procedure fetch (signal clk : in std_logic; n : natural; d : out std_logic_vector(7 downto 0)) is
  begin
    wait until rising_edge(clk);
    case n mod 4 is
      when 0 => d := "0101ZZ01";
      when 1 => d := "UUUU1100";
      when 2 => d := "LHLH0011";
      when others => d := "11110000";
    end case;
  end procedure;
end package body w6_rs_pkg;
library ieee;
use ieee.std_logic_1164.all;
use work.w6_rs_pkg.all;
entity tb_w6_rs is
end entity tb_w6_rs;
architecture sim of tb_w6_rs is
  signal clk : std_logic := '0';
  signal done : boolean := false;
  signal m2s : t_m2s := (we => '0', wdata => (others => 'U'));
  signal mem : std_logic_vector(7 downto 0) := (others => '0');
begin
  clk <= not clk after 5 ns when not done;
  p_ram : process (clk)
  begin
    if rising_edge(clk) then
      if m2s.we = '1' then
        mem <= m2s.wdata;
      end if;
    end if;
  end process;
  p_main : process
    variable v_Job : t_m2s;
    variable v_D : std_logic_vector(7 downto 0);
  begin
    for k in 0 to 11 loop
      fetch(clk, k, v_D);
      v_Job.wdata := v_D;
      m2s.we <= '1';
      m2s.wdata <= v_D;
      wait until rising_edge(clk);
      wait for 1 ns;
      report "k=" & integer'image(k) & " d=" & to_string(v_D) & " mem=" & to_string(mem);
    end loop;
    done <= true;
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn record_signal_vector_field_read_and_vector_wait_actual_match_eval() {
    let (e_vm, l_vm, fb_vm) = run_top(SRC_SIG, "tb_w6_rs", false);
    let (e_ev, l_ev, _) = run_top(SRC_SIG, "tb_w6_rs", true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("mem=0101ZZ01")), "{l_vm:?}");
    assert!(l_vm.iter().any(|l| l.contains("mem=UUUU1100")), "{l_vm:?}");
    assert_eq!(fb_vm, 0, "p_ram and p_main should stay compiled");
}

const SRC_ST: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
library ieee;
use ieee.std_logic_1164.all;
entity tb_w6_st is
end entity tb_w6_st;
architecture sim of tb_w6_st is
  type t_mode is (m_a, m_b, m_c);
  type t_bus is record
    ack   : std_logic;
    ok    : boolean;
    mode  : t_mode;
    rdata : std_logic_vector(7 downto 0);
    pad   : std_logic;
  end record;
  signal clk : std_logic := '0';
  signal done : boolean := false;
  signal b : t_bus := (ack => '0', ok => false, mode => m_a, rdata => (others => '0'), pad => 'Z');
  signal cnt : integer := 0;
begin
  clk <= not clk after 5 ns when not done;
  p_drv : process (clk)
  begin
    if rising_edge(clk) then
      cnt <= cnt + 1;
      b.ack <= not b.ack;
      b.ok <= (cnt mod 3) = 0;
      if cnt mod 4 = 1 then b.mode <= m_b; elsif cnt mod 4 = 2 then b.mode <= m_c; else b.mode <= m_a; end if;
      if cnt mod 5 = 0 then
        b.rdata <= (others => 'Z');
      elsif cnt mod 5 = 1 then
        b.rdata <= "01XX1010";
      else
        b.rdata <= std_logic_vector(to_unsigned(cnt, 8));
      end if;
    end if;
  end process;
  p_mon : process
  begin
    for k in 0 to 14 loop
      wait until rising_edge(clk);
      wait for 1 ns;
      report "k=" & integer'image(k) & " ack=" & std_logic'image(b.ack) & " ok=" & boolean'image(b.ok)
        & " mode=" & t_mode'image(b.mode) & " rd=" & to_string(b.rdata) & " pad=" & std_logic'image(b.pad);
    end loop;
    done <= true;
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn record_signal_field_stores_match_eval() {
    let (e_vm, l_vm, fb_vm) = run_top(SRC_ST, "tb_w6_st", false);
    let (e_ev, l_ev, _) = run_top(SRC_ST, "tb_w6_st", true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("rd=01XX1010")), "{l_vm:?}");
    assert!(l_vm.iter().any(|l| l.contains("mode=m_c")), "{l_vm:?}");
    assert_eq!(fb_vm, 0, "field-store process should stay compiled");
}

const SRC_SL: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity tb_w6_sl is
end entity tb_w6_sl;
architecture sim of tb_w6_sl is
  type t_bus is record
    cyc  : std_logic;
    addr : std_logic_vector(15 downto 0);
  end record;
  signal clk : std_logic := '0';
  signal done : boolean := false;
  signal b : t_bus := (cyc => '0', addr => (others => 'U'));
  signal n : integer := 0;
begin
  clk <= not clk after 5 ns when not done;
  p_gen : process (clk)
  begin
    if rising_edge(clk) then
      n <= n + 1;
      b.cyc <= not b.cyc;
      if n mod 4 = 3 then
        b.addr <= (others => 'Z');
      else
        b.addr <= std_logic_vector(to_unsigned(n * 37, 16));
      end if;
    end if;
  end process;
  p_chk : process (clk)
    variable v_idx : integer := 0;
    variable v_hit : integer := 0;
  begin
    if rising_edge(clk) then
      if b.cyc = '1' then
        if b.addr = x"00A5" then v_hit := v_hit + 1; end if;
        if b.addr(15 downto 12) /= "0000" then v_hit := v_hit + 100; end if;
        v_idx := to_integer(unsigned(b.addr(5 downto 2)));
        report "n=" & integer'image(n) & " idx=" & integer'image(v_idx) & " hit=" & integer'image(v_hit);
      end if;
    end if;
  end process;
  p_end : process
  begin
    wait for 400 ns;
    done <= true;
    wait;
  end process;
end architecture sim;
"#;

#[test]
fn record_signal_vector_field_compare_and_slice_cast_match_eval() {
    let (e_vm, l_vm, fb_vm) = run_top(SRC_SL, "tb_w6_sl", false);
    let (e_ev, l_ev, _) = run_top(SRC_SL, "tb_w6_sl", true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("idx=")), "{l_vm:?}");
    assert_eq!(fb_vm, 0, "field-compare process should stay compiled");
}
