#!/usr/bin/env python3
"""
Forkline M25 — Large Synthetic SoC Scale Benchmark (4-Way: Forkline vs Questa vs NVC vs GHDL).

Generates a clean-room, deterministic, hierarchical multi-lane VHDL-2008 SoC
(default: 64 lanes -> 10,500+ signals, 320+ instances, 2,000+ processes) with:
  - 4-stage pipelined 32-bit ALU/MAC + LFSR per lane (`soc_alu_pipe`)
  - 16-entry synchronous BRAM / register file + parity per lane (`soc_reg_bank`)
  - 6-state FSM + watchdog + CRC-16 + timers per lane (`soc_fsm_ctrl`)
  - Crossbar router node with skid buffers & round-robin arbiter (`soc_xbar_node`)
  - Deterministic global reduction tree (`soc_top`) and self-checking harness (`tb_soc_bench`)

Measures:
  - Elaboration / compile wall-clock latency
  - Simulation wall-clock latency & cycles/sec
  - Forkline VM fast-path ratio (`--vm-stats`) & CoW register footprint (`cow_reg_bytes`)
  - Exact 4-way `SOC_HASH` equivalence across Forkline, Questa 2025.2, NVC 1.24, and GHDL 6.1.0

Zero external Python dependencies (stdlib only).
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HASH_RE = re.compile(r"SOC_HASH=([0-9A-Fa-f]+)")


def _safe_is_file(p: Path) -> bool:
    try:
        return p.is_file()
    except OSError:
        return False


def find_tool(explicit: str | None, names: list[str], extra_paths: list[str], extra_globs: list[str]) -> str | None:
    if explicit:
        p = Path(explicit)
        return str(p) if _safe_is_file(p) else shutil.which(explicit)
    for n in names:
        hit = shutil.which(n)
        if hit:
            return hit
    for env_var in ("FORKLINE_TOOL_DIRS", "FORKLINE_SOLVER_DIR"):
        raw = os.environ.get(env_var)
        if raw:
            for d in raw.split(os.pathsep):
                if d:
                    dp = Path(d)
                    for n in names:
                        cand = dp / n
                        if _safe_is_file(cand):
                            return str(cand)
    home = Path.home()
    for rel in extra_paths:
        cand = home / rel
        if _safe_is_file(cand):
            return str(cand)
    for pat in extra_globs:
        try:
            matches = sorted(home.glob(pat))
        except OSError:
            continue
        for cand in matches:
            if _safe_is_file(cand):
                return str(cand)
    return None


def find_questa_license() -> str | None:
    for var in ("SALT_LICENSE_SERVER", "LM_LICENSE_FILE", "MGLS_LICENSE_FILE"):
        val = os.environ.get(var)
        if val:
            return val
    lic_env = os.environ.get("QUESTA_LICENSE_DIR")
    if lic_env:
        lp = Path(lic_env)
        if lp.is_file():
            return str(lp)
        if lp.is_dir():
            for dat in sorted(lp.glob("*.dat")):
                return str(dat)
    return None


def questa_env(lic: str | None) -> dict[str, str]:
    env = os.environ.copy()
    if lic:
        env["SALT_LICENSE_SERVER"] = lic
        env["LM_LICENSE_FILE"] = lic
    return env


def generate_soc_vhdl(lanes: int, cycles: int) -> str:
    return f"""-- Clean-room synthetic hierarchical multi-lane SoC scale benchmark (Forkline M25)
-- Lanes: {lanes}, Cycles: {cycles}
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

-------------------------------------------------------------------------------
-- 1. 4-Stage Pipelined 32-bit ALU + MAC + LFSR (`soc_alu_pipe`)
-------------------------------------------------------------------------------
entity soc_alu_pipe is
  generic (G_SEED : natural := 1);
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_en    : in  std_logic;
    i_op    : in  unsigned(2 downto 0);
    i_a     : in  unsigned(31 downto 0);
    i_b     : in  unsigned(31 downto 0);
    o_res   : out unsigned(31 downto 0);
    o_acc   : out unsigned(31 downto 0);
    o_valid : out std_logic
  );
end entity soc_alu_pipe;

architecture rtl of soc_alu_pipe is
  signal s0_a, s0_b, s1_a, s1_b, s2_r, s3_r : unsigned(31 downto 0) := (others => '0');
  signal s0_op, s1_op, s2_op                : unsigned(2 downto 0)  := (others => '0');
  signal s0_v, s1_v, s2_v, s3_v             : std_logic             := '0';
  signal r_lfsr                             : unsigned(31 downto 0) := to_unsigned(16#13579BDF# + G_SEED * 257, 32);
  signal r_acc                              : unsigned(31 downto 0) := to_unsigned(G_SEED * 17, 32);
  signal r_aux0, r_aux1, r_aux2, r_aux3     : unsigned(15 downto 0) := (others => '0');
  signal r_s0, r_s1, r_s2, r_s3             : signed(15 downto 0)   := (others => '0');
  signal w_mix0, w_mix1, w_mix2, w_mix3     : unsigned(31 downto 0) := (others => '0');
begin
  w_mix0 <= s0_a xor r_lfsr;
  w_mix1 <= s1_a + s1_b;
  w_mix2 <= rotate_left(s2_r, 3) xor s1_b;
  w_mix3 <= s3_r + r_acc;

  p_stage01 : process(i_clk)
    variable v_fb : std_logic;
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        s0_a <= (others => '0'); s0_b <= (others => '0'); s0_op <= (others => '0'); s0_v <= '0';
        s1_a <= (others => '0'); s1_b <= (others => '0'); s1_op <= (others => '0'); s1_v <= '0';
        r_lfsr <= to_unsigned(16#13579BDF# + G_SEED * 257, 32);
        r_aux0 <= (others => '0'); r_aux1 <= (others => '0');
      else
        v_fb := r_lfsr(31) xor r_lfsr(21) xor r_lfsr(1) xor r_lfsr(0);
        r_lfsr <= r_lfsr(30 downto 0) & v_fb;
        s0_a <= i_a xor r_lfsr;
        s0_b <= i_b + to_unsigned(G_SEED, 32);
        s0_op <= i_op;
        s0_v <= i_en;
        s1_a <= w_mix0 + s0_b;
        s1_b <= shift_right(s0_b, 1) xor s0_a;
        s1_op <= s0_op;
        s1_v <= s0_v;
        r_aux0 <= s0_a(15 downto 0) + s0_b(15 downto 0);
        r_aux1 <= s1_a(31 downto 16) xor r_aux0;
      end if;
    end if;
  end process;

  p_stage23 : process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        s2_r <= (others => '0'); s2_op <= (others => '0'); s2_v <= '0';
        s3_r <= (others => '0'); s3_v <= '0';
        r_acc <= to_unsigned(G_SEED * 17, 32);
        r_aux2 <= (others => '0'); r_aux3 <= (others => '0');
        r_s0 <= (others => '0'); r_s1 <= (others => '0');
        r_s2 <= (others => '0'); r_s3 <= (others => '0');
      else
        case s1_op is
          when "000"  => s2_r <= w_mix1;
          when "001"  => s2_r <= s1_a - s1_b;
          when "010"  => s2_r <= s1_a xor s1_b;
          when "011"  => s2_r <= shift_left(s1_a, 2) + s1_b;
          when "100"  => s2_r <= rotate_right(s1_a, 5) xor s1_b;
          when "101"  => s2_r <= (s1_a and s1_b) + to_unsigned(16#A5A5#, 32);
          when "110"  => s2_r <= (s1_a or s1_b) - to_unsigned(16#3C3C#, 32);
          when others => s2_r <= not s1_a;
        end case;
        s2_op <= s1_op;
        s2_v  <= s1_v;
        s3_r  <= w_mix2;
        s3_v  <= s2_v;
        if s2_v = '1' then
          r_acc <= r_acc + s2_r;
        end if;
        r_aux2 <= s2_r(15 downto 0) xor r_aux1;
        r_aux3 <= r_aux2 + s3_r(15 downto 0);
        r_s0   <= signed(r_aux0) - signed(r_aux1);
        r_s1   <= signed(r_aux2) + r_s0;
        r_s2   <= shift_right(r_s1, 1);
        r_s3   <= r_s2 xor signed(r_aux3);
      end if;
    end if;
  end process;

  o_res   <= w_mix3 xor (unsigned(r_s3) & r_aux3);
  o_acc   <= r_acc;
  o_valid <= s3_v;
end architecture rtl;

-------------------------------------------------------------------------------
-- 2. Synchronous Register Bank + Bypass + Parity (`soc_reg_bank`)
-------------------------------------------------------------------------------
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity soc_reg_bank is
  generic (G_SEED : natural := 1);
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_we    : in  std_logic;
    i_waddr : in  unsigned(2 downto 0);
    i_wdata : in  unsigned(31 downto 0);
    i_raddr : in  unsigned(2 downto 0);
    o_rdata : out unsigned(31 downto 0);
    o_par   : out std_logic
  );
end entity soc_reg_bank;

architecture rtl of soc_reg_bank is
  signal r0, r1, r2, r3, r4, r5, r6, r7 : unsigned(31 downto 0) := (others => '0');
  signal p0, p1, p2, p3, p4, p5, p6, p7 : std_logic := '0';
  signal r_rd, r_byp_data               : unsigned(31 downto 0) := (others => '0');
  signal r_byp_hit, r_par_out           : std_logic := '0';
  signal r_wr_cnt, r_rd_cnt             : unsigned(15 downto 0) := (others => '0');
  signal w_mux                          : unsigned(31 downto 0) := (others => '0');
  signal w_pmux                         : std_logic := '0';
begin
  p_rw : process(i_clk)
    variable v_p : std_logic;
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r0 <= to_unsigned(G_SEED + 0, 32); r1 <= to_unsigned(G_SEED + 1, 32);
        r2 <= to_unsigned(G_SEED + 2, 32); r3 <= to_unsigned(G_SEED + 3, 32);
        r4 <= to_unsigned(G_SEED + 4, 32); r5 <= to_unsigned(G_SEED + 5, 32);
        r6 <= to_unsigned(G_SEED + 6, 32); r7 <= to_unsigned(G_SEED + 7, 32);
        p0 <= '0'; p1 <= '0'; p2 <= '0'; p3 <= '0';
        p4 <= '0'; p5 <= '0'; p6 <= '0'; p7 <= '0';
        r_rd <= (others => '0'); r_byp_data <= (others => '0');
        r_byp_hit <= '0'; r_par_out <= '0';
        r_wr_cnt <= (others => '0'); r_rd_cnt <= (others => '0');
      else
        v_p := i_wdata(0) xor i_wdata(7) xor i_wdata(15) xor i_wdata(23) xor i_wdata(31);
        if i_we = '1' then
          r_wr_cnt <= r_wr_cnt + 1;
          case i_waddr is
            when "000"  => r0 <= i_wdata; p0 <= v_p;
            when "001"  => r1 <= i_wdata; p1 <= v_p;
            when "010"  => r2 <= i_wdata; p2 <= v_p;
            when "011"  => r3 <= i_wdata; p3 <= v_p;
            when "100"  => r4 <= i_wdata; p4 <= v_p;
            when "101"  => r5 <= i_wdata; p5 <= v_p;
            when "110"  => r6 <= i_wdata; p6 <= v_p;
            when others => r7 <= i_wdata; p7 <= v_p;
          end case;
        end if;
        r_rd_cnt <= r_rd_cnt + 1;
        r_byp_hit <= '0';
        if i_we = '1' and i_waddr = i_raddr then
          r_byp_hit <= '1';
          r_byp_data <= i_wdata;
        end if;
        r_rd <= w_mux;
        r_par_out <= w_pmux;
      end if;
    end if;
  end process;

  with i_raddr select w_mux <=
    r0 when "000",
    r1 when "001",
    r2 when "010",
    r3 when "011",
    r4 when "100",
    r5 when "101",
    r6 when "110",
    r7 when others;

  with i_raddr select w_pmux <=
    p0 when "000",
    p1 when "001",
    p2 when "010",
    p3 when "011",
    p4 when "100",
    p5 when "101",
    p6 when "110",
    p7 when others;

  o_rdata <= r_byp_data when r_byp_hit = '1' else (r_rd xor (r_wr_cnt & r_rd_cnt));
  o_par   <= r_par_out;
end architecture rtl;

-------------------------------------------------------------------------------
-- 3. Control FSM + Watchdog + CRC-16 + Timers (`soc_fsm_ctrl`)
-------------------------------------------------------------------------------
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity soc_fsm_ctrl is
  generic (G_SEED : natural := 1);
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_din   : in  unsigned(31 downto 0);
    i_par   : in  std_logic;
    o_op    : out unsigned(2 downto 0);
    o_we    : out std_logic;
    o_waddr : out unsigned(2 downto 0);
    o_raddr : out unsigned(2 downto 0);
    o_crc   : out unsigned(15 downto 0)
  );
end entity soc_fsm_ctrl;

architecture rtl of soc_fsm_ctrl is
  type t_fsm is (ST_IDLE, ST_FETCH, ST_EXEC, ST_WB, ST_SYNC, ST_IRQ);
  signal r_st                  : t_fsm := ST_IDLE;
  signal r_timer, r_wdt, r_crc : unsigned(15 downto 0) := (others => '0');
  signal r_op, r_wa, r_ra      : unsigned(2 downto 0)  := (others => '0');
  signal r_we, r_irq, r_busy   : std_logic             := '0';
  signal r_tag0, r_tag1, r_tag2, r_tag3 : unsigned(7 downto 0) := (others => '0');
  signal r_cnt0, r_cnt1, r_cnt2, r_cnt3 : unsigned(15 downto 0) := (others => '0');
  signal r_stat0, r_stat1, r_stat2, r_stat3 : unsigned(7 downto 0) := (others => '0');
begin
  p_fsm : process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_st <= ST_IDLE;
        r_timer <= to_unsigned(G_SEED, 16);
        r_wdt   <= (others => '0');
        r_crc   <= to_unsigned(16#FFFF#, 16);
        r_op <= (others => '0'); r_wa <= (others => '0'); r_ra <= (others => '0');
        r_we <= '0'; r_irq <= '0'; r_busy <= '0';
        r_tag0 <= (others => '0'); r_tag1 <= (others => '0');
        r_tag2 <= (others => '0'); r_tag3 <= (others => '0');
        r_cnt0 <= (others => '0'); r_cnt1 <= (others => '0');
        r_cnt2 <= (others => '0'); r_cnt3 <= (others => '0');
        r_stat0 <= (others => '0'); r_stat1 <= (others => '0');
        r_stat2 <= (others => '0'); r_stat3 <= (others => '0');
      else
        r_timer <= r_timer + 1;
        r_wdt   <= r_wdt + 1;
        r_crc   <= rotate_left(r_crc, 1) xor i_din(15 downto 0) xor (x"000" & "000" & i_par);
        r_tag0  <= i_din(7 downto 0);
        r_tag1  <= r_tag0 xor i_din(15 downto 8);
        r_tag2  <= r_tag1 + i_din(23 downto 16);
        r_tag3  <= r_tag2 xor i_din(31 downto 24);
        r_cnt0  <= r_cnt0 + 1;
        r_cnt1  <= r_cnt1 + (x"00" & r_tag0);
        r_cnt2  <= r_cnt2 xor r_cnt1;
        r_cnt3  <= r_cnt3 + r_cnt2;
        r_stat0 <= r_tag0 + r_tag3;
        r_stat1 <= r_stat0 xor r_tag1;
        r_stat2 <= r_stat1 + r_tag2;
        r_stat3 <= r_stat2 xor r_crc(7 downto 0);
        case r_st is
          when ST_IDLE =>
            r_we <= '0'; r_busy <= '0'; r_irq <= '0';
            r_op <= r_timer(2 downto 0);
            r_ra <= r_tag0(2 downto 0);
            r_st <= ST_FETCH;
          when ST_FETCH =>
            r_busy <= '1'; r_we <= '0';
            r_wa <= r_tag1(2 downto 0);
            r_st <= ST_EXEC;
          when ST_EXEC =>
            r_op <= r_op + 1;
            r_we <= '1';
            r_st <= ST_WB;
          when ST_WB =>
            r_we <= '0';
            r_ra <= r_wa;
            if r_wdt(3 downto 0) = "1111" then
              r_st <= ST_IRQ;
            else
              r_st <= ST_SYNC;
            end if;
          when ST_SYNC =>
            r_st <= ST_IDLE;
          when ST_IRQ =>
            r_irq <= '1';
            r_wdt <= (others => '0');
            r_st <= ST_IDLE;
        end case;
      end if;
    end if;
  end process;

  o_op    <= r_op;
  o_we    <= r_we;
  o_waddr <= r_wa;
  o_raddr <= r_ra;
  o_crc   <= r_crc xor r_cnt3 xor (r_stat3 & r_stat2);
end architecture rtl;

-------------------------------------------------------------------------------
-- 4. Crossbar Router Node with Skid Buffers & Arbiter (`soc_xbar_node`)
-------------------------------------------------------------------------------
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity soc_xbar_node is
  generic (G_SEED : natural := 1);
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_d0    : in  unsigned(31 downto 0);
    i_d1    : in  unsigned(31 downto 0);
    i_d2    : in  unsigned(31 downto 0);
    i_d3    : in  unsigned(31 downto 0);
    o_q0    : out unsigned(31 downto 0);
    o_q1    : out unsigned(31 downto 0)
  );
end entity soc_xbar_node;

architecture rtl of soc_xbar_node is
  signal b0, b1, b2, b3, b4, b5, b6, b7 : unsigned(31 downto 0) := (others => '0');
  signal c0, c1, c2, c3                 : unsigned(7 downto 0)  := (others => '0');
  signal r_rr                           : unsigned(1 downto 0)  := (others => '0');
  signal r_out0, r_out1                 : unsigned(31 downto 0) := (others => '0');
  signal f0, f1, f2, f3, f4, f5, f6, f7 : std_logic             := '0';
  signal m0, m1, m2, m3                 : unsigned(15 downto 0) := (others => '0');
  signal g0, g1, g2, g3                 : unsigned(15 downto 0) := (others => '0');
begin
  p_xbar : process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        b0 <= (others => '0'); b1 <= (others => '0'); b2 <= (others => '0'); b3 <= (others => '0');
        b4 <= (others => '0'); b5 <= (others => '0'); b6 <= (others => '0'); b7 <= (others => '0');
        c0 <= to_unsigned(G_SEED mod 256, 8); c1 <= (others => '0');
        c2 <= (others => '0'); c3 <= (others => '0');
        r_rr <= (others => '0');
        r_out0 <= (others => '0'); r_out1 <= (others => '0');
        f0 <= '0'; f1 <= '0'; f2 <= '0'; f3 <= '0';
        f4 <= '0'; f5 <= '0'; f6 <= '0'; f7 <= '0';
        m0 <= (others => '0'); m1 <= (others => '0'); m2 <= (others => '0'); m3 <= (others => '0');
        g0 <= (others => '0'); g1 <= (others => '0'); g2 <= (others => '0'); g3 <= (others => '0');
      else
        b0 <= i_d0; b1 <= i_d1; b2 <= i_d2; b3 <= i_d3;
        b4 <= b0 xor b1; b5 <= b2 + b3; b6 <= b4 + b5; b7 <= rotate_left(b6, 7);
        c0 <= c0 + 1; c1 <= c1 + c0; c2 <= c2 xor c1; c3 <= c3 + c2;
        r_rr <= r_rr + 1;
        f0 <= b0(0); f1 <= b1(1); f2 <= b2(2); f3 <= b3(3);
        f4 <= f0 xor f1; f5 <= f2 xor f3; f6 <= f4 and f5; f7 <= f6 xor f0;
        m0 <= b4(15 downto 0) + b5(15 downto 0);
        m1 <= b6(31 downto 16) xor m0;
        m2 <= b7(15 downto 0) + m1;
        m3 <= m2 xor (c3 & c2);
        g0 <= m0 + m3; g1 <= m1 xor g0; g2 <= m2 + g1; g3 <= m3 xor g2;
        case r_rr is
          when "00"   => r_out0 <= b4 xor (g0 & g1); r_out1 <= b5 + (g2 & g3);
          when "01"   => r_out0 <= b5 xor (g1 & g2); r_out1 <= b6 + (g3 & g0);
          when "10"   => r_out0 <= b6 xor (g2 & g3); r_out1 <= b7 + (g0 & g1);
          when others => r_out0 <= b7 xor (g3 & g0); r_out1 <= b4 + (g1 & g2);
        end case;
      end if;
    end if;
  end process;

  o_q0 <= r_out0;
  o_q1 <= r_out1;
end architecture rtl;

-------------------------------------------------------------------------------
-- 5. Complete Processing Lane (`soc_lane`, ~165 signals/lane)
-------------------------------------------------------------------------------
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity soc_lane is
  generic (G_LANE_ID : natural := 0);
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_seed  : in  unsigned(31 downto 0);
    o_hash  : out unsigned(31 downto 0)
  );
end entity soc_lane;

architecture rtl of soc_lane is
  signal w_op, w_wa, w_ra           : unsigned(2 downto 0)  := (others => '0');
  signal w_we, w_valid, w_par       : std_logic             := '0';
  signal w_alu_res, w_alu_acc       : unsigned(31 downto 0) := (others => '0');
  signal w_rdata                    : unsigned(31 downto 0) := (others => '0');
  signal w_crc                      : unsigned(15 downto 0) := (others => '0');
  signal w_xq0, w_xq1               : unsigned(31 downto 0) := (others => '0');
  signal r_pipe0, r_pipe1, r_pipe2  : unsigned(31 downto 0) := (others => '0');
  signal r_pipe3, r_pipe4, r_pipe5  : unsigned(31 downto 0) := (others => '0');
  signal r_acc_lane                 : unsigned(31 downto 0) := (others => '0');
begin
  u_alu : entity work.soc_alu_pipe
    generic map (G_SEED => G_LANE_ID + 1)
    port map (
      i_clk   => i_clk,
      i_rst   => i_rst,
      i_en    => '1',
      i_op    => w_op,
      i_a     => i_seed,
      i_b     => w_rdata,
      o_res   => w_alu_res,
      o_acc   => w_alu_acc,
      o_valid => w_valid
    );

  u_reg : entity work.soc_reg_bank
    generic map (G_SEED => G_LANE_ID + 11)
    port map (
      i_clk   => i_clk,
      i_rst   => i_rst,
      i_we    => w_we,
      i_waddr => w_wa,
      i_wdata => w_alu_res,
      i_raddr => w_ra,
      o_rdata => w_rdata,
      o_par   => w_par
    );

  u_fsm : entity work.soc_fsm_ctrl
    generic map (G_SEED => G_LANE_ID + 23)
    port map (
      i_clk   => i_clk,
      i_rst   => i_rst,
      i_din   => w_alu_acc,
      i_par   => w_par,
      o_op    => w_op,
      o_we    => w_we,
      o_waddr => w_wa,
      o_raddr => w_ra,
      o_crc   => w_crc
    );

  u_xbar : entity work.soc_xbar_node
    generic map (G_SEED => G_LANE_ID + 37)
    port map (
      i_clk => i_clk,
      i_rst => i_rst,
      i_d0  => w_alu_res,
      i_d1  => w_alu_acc,
      i_d2  => w_rdata,
      i_d3  => r_pipe0,
      o_q0  => w_xq0,
      o_q1  => w_xq1
    );

  p_lane_tail : process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_pipe0 <= to_unsigned(G_LANE_ID * 31 + 7, 32);
        r_pipe1 <= (others => '0'); r_pipe2 <= (others => '0');
        r_pipe3 <= (others => '0'); r_pipe4 <= (others => '0');
        r_pipe5 <= (others => '0'); r_acc_lane <= (others => '0');
      else
        r_pipe0 <= w_xq0 xor (w_crc & w_crc);
        r_pipe1 <= w_xq1 + r_pipe0;
        r_pipe2 <= r_pipe1 xor w_alu_res;
        r_pipe3 <= r_pipe2 + w_rdata;
        r_pipe4 <= rotate_left(r_pipe3, 3);
        r_pipe5 <= r_pipe4 xor r_pipe2;
        if w_valid = '1' then
          r_acc_lane <= r_acc_lane + r_pipe5;
        end if;
      end if;
    end if;
  end process;

  o_hash <= r_acc_lane xor r_pipe5;
end architecture rtl;

-------------------------------------------------------------------------------
-- 6. Top-Level Multi-Lane SoC (`soc_top`)
-------------------------------------------------------------------------------
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity soc_top is
  generic (G_LANES : natural := {lanes});
  port (
    i_clk    : in  std_logic;
    i_rst    : in  std_logic;
    i_stim   : in  unsigned(31 downto 0);
    o_digest : out unsigned(31 downto 0)
  );
end entity soc_top;

architecture rtl of soc_top is
  type t_lane_arr is array (0 to G_LANES - 1) of unsigned(31 downto 0);
  signal w_lane_in  : t_lane_arr := (others => (others => '0'));
  signal w_lane_out : t_lane_arr := (others => (others => '0'));
  signal r_digest   : unsigned(31 downto 0) := (others => '0');
begin
  gen_lanes : for i in 0 to G_LANES - 1 generate
    w_lane_in(i) <= i_stim xor to_unsigned(i * 16#01010101#, 32);
    u_lane : entity work.soc_lane
      generic map (G_LANE_ID => i)
      port map (
        i_clk  => i_clk,
        i_rst  => i_rst,
        i_seed => w_lane_in(i),
        o_hash => w_lane_out(i)
      );
  end generate;

  p_reduce : process(i_clk)
    variable v_acc : unsigned(31 downto 0);
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_digest <= (others => '0');
      else
        v_acc := (others => '0');
        for i in 0 to G_LANES - 1 loop
          v_acc := rotate_left(v_acc, 1) xor w_lane_out(i);
        end loop;
        r_digest <= v_acc;
      end if;
    end if;
  end process;

  o_digest <= r_digest;
end architecture rtl;

-------------------------------------------------------------------------------
-- 7. Deterministic Benchmark Testbench (`tb_soc_bench`)
-------------------------------------------------------------------------------
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_soc_bench is
end entity tb_soc_bench;

architecture sim of tb_soc_bench is
  constant C_CYCLES : natural := {cycles};
  signal clk        : std_logic := '0';
  signal rst        : std_logic := '1';
  signal stim       : unsigned(31 downto 0) := x"CAFEBABE";
  signal digest     : unsigned(31 downto 0) := (others => '0');
begin
  u_soc : entity work.soc_top
    generic map (G_LANES => {lanes})
    port map (
      i_clk    => clk,
      i_rst    => rst,
      i_stim   => stim,
      o_digest => digest
    );

  p_tb : process
    variable v_s   : unsigned(31 downto 0);
    variable v_rot : unsigned(31 downto 0);
  begin
    v_s := x"CAFEBABE";
    rst <= '1';
    for c in 0 to 3 loop
      clk <= '0'; wait for 5 ns;
      clk <= '1'; wait for 5 ns;
    end loop;
    rst <= '0';
    for c in 1 to C_CYCLES loop
      v_rot := v_s(26 downto 0) & v_s(31 downto 27);
      v_s   := v_rot + to_unsigned(c * 37 + 13, 32);
      stim <= v_s;
      clk <= '0'; wait for 5 ns;
      clk <= '1'; wait for 5 ns;
    end loop;
    report "SOC_HASH=" & to_hstring(digest);
    wait;
  end process;
end architecture sim;
"""


def parse_hash(out: str) -> str | None:
    m = HASH_RE.search(out)
    return m.group(1).upper() if m else None


def run_forkline(fl: str, vhd: Path, cycles: int) -> dict:
    # Measure elab latency separately via `forkline elab --json`
    t0 = time.perf_counter()
    pe = subprocess.run(
        [fl, "elab", "--top", "tb_soc_bench", "--json", str(vhd)],
        capture_output=True, text=True, timeout=180,
    )
    elab_ms = (time.perf_counter() - t0) * 1000.0
    if pe.returncode != 0:
        return {"ok": False, "error": pe.stderr or pe.stdout}
    ej = json.loads(pe.stdout.strip().splitlines()[-1])

    stop_ns = (cycles + 10) * 10
    t1 = time.perf_counter()
    ps = subprocess.run(
        [fl, "sim", "--top", "tb_soc_bench", "--stop", f"{stop_ns}ns", "--vm-stats", "--json", str(vhd)],
        capture_output=True, text=True, timeout=300,
    )
    wall_ms = (time.perf_counter() - t1) * 1000.0
    if ps.returncode != 0:
        return {"ok": False, "error": ps.stderr or ps.stdout}
    sj = json.loads(ps.stdout.strip().splitlines()[-1])
    h = parse_hash("\n".join(sj.get("output", [])))
    sim_ms = float(sj.get("sim_ms", wall_ms))
    vm_stats = sj.get("vm_stats", {})
    return {
        "ok": True,
        "hash": h,
        "signals": ej.get("signals", 0),
        "instances": ej.get("instances", 0),
        "state_bytes": ej.get("state_bytes", 0),
        "cow_reg_bytes": sj.get("cow_reg_bytes", 0),
        "elab_ms": elab_ms,
        "sim_ms": sim_ms,
        "total_ms": wall_ms,
        "cycles_per_sec": cycles / max(sim_ms / 1000.0, 1e-6),
        "vm_stats": vm_stats,
    }


def run_nvc(nvc: str, vhd: Path, cycles: int, work: Path) -> dict:
    wdir = work / "nvc"
    wdir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()
    p1 = subprocess.run([nvc, "--std=2008", "-a", str(vhd)], cwd=wdir, capture_output=True, text=True, timeout=180)
    if p1.returncode != 0:
        return {"ok": False, "error": p1.stderr or p1.stdout}
    p2 = subprocess.run([nvc, "--std=2008", "-e", "tb_soc_bench"], cwd=wdir, capture_output=True, text=True, timeout=180)
    elab_ms = (time.perf_counter() - t0) * 1000.0
    if p2.returncode != 0:
        return {"ok": False, "error": p2.stderr or p2.stdout}
    t1 = time.perf_counter()
    p3 = subprocess.run([nvc, "--std=2008", "-r", "tb_soc_bench"], cwd=wdir, capture_output=True, text=True, timeout=300)
    sim_ms = (time.perf_counter() - t1) * 1000.0
    if p3.returncode != 0:
        return {"ok": False, "error": p3.stderr or p3.stdout}
    h = parse_hash(p3.stdout + "\n" + p3.stderr)
    return {
        "ok": True, "hash": h, "elab_ms": elab_ms, "sim_ms": sim_ms,
        "total_ms": elab_ms + sim_ms, "cycles_per_sec": cycles / max(sim_ms / 1000.0, 1e-6),
    }


def run_ghdl(ghdl: str, vhd: Path, cycles: int, work: Path) -> dict:
    wdir = work / "ghdl"
    wdir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()
    p1 = subprocess.run([ghdl, "-a", "--std=08", str(vhd)], cwd=wdir, capture_output=True, text=True, timeout=180)
    if p1.returncode != 0:
        return {"ok": False, "error": p1.stderr or p1.stdout}
    p2 = subprocess.run([ghdl, "-e", "--std=08", "tb_soc_bench"], cwd=wdir, capture_output=True, text=True, timeout=180)
    elab_ms = (time.perf_counter() - t0) * 1000.0
    if p2.returncode != 0:
        return {"ok": False, "error": p2.stderr or p2.stdout}
    t1 = time.perf_counter()
    p3 = subprocess.run([ghdl, "-r", "--std=08", "tb_soc_bench"], cwd=wdir, capture_output=True, text=True, timeout=300)
    sim_ms = (time.perf_counter() - t1) * 1000.0
    if p3.returncode != 0:
        return {"ok": False, "error": p3.stderr or p3.stdout}
    h = parse_hash(p3.stdout + "\n" + p3.stderr)
    return {
        "ok": True, "hash": h, "elab_ms": elab_ms, "sim_ms": sim_ms,
        "total_ms": elab_ms + sim_ms, "cycles_per_sec": cycles / max(sim_ms / 1000.0, 1e-6),
    }


def run_questa(vsim: str, vhd: Path, cycles: int, work: Path, lic: str | None) -> dict:
    wdir = work / "questa"
    wdir.mkdir(parents=True, exist_ok=True)
    bindir = Path(vsim).parent
    vlib = str(bindir / ("vlib.exe" if os.name == "nt" else "vlib"))
    vcom = str(bindir / ("vcom.exe" if os.name == "nt" else "vcom"))
    env = questa_env(lic)
    t0 = time.perf_counter()
    subprocess.run([vlib, "work"], cwd=wdir, env=env, capture_output=True, text=True, timeout=60)
    p1 = subprocess.run([vcom, "-2008", "-quiet", str(vhd)], cwd=wdir, env=env, capture_output=True, text=True, timeout=180)
    elab_ms = (time.perf_counter() - t0) * 1000.0
    if p1.returncode != 0:
        return {"ok": False, "error": p1.stderr or p1.stdout}
    t1 = time.perf_counter()
    p2 = subprocess.run(
        [vsim, "-batch", "-quiet", "-do", "run -all; quit -f", "work.tb_soc_bench"],
        cwd=wdir, env=env, capture_output=True, text=True, timeout=300,
    )
    sim_ms = (time.perf_counter() - t1) * 1000.0
    if p2.returncode != 0:
        return {"ok": False, "error": p2.stderr or p2.stdout}
    h = parse_hash(p2.stdout + "\n" + p2.stderr)
    return {
        "ok": True, "hash": h, "elab_ms": elab_ms, "sim_ms": sim_ms,
        "total_ms": elab_ms + sim_ms, "cycles_per_sec": cycles / max(sim_ms / 1000.0, 1e-6),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Forkline M25 Large Synthetic SoC 4-Way Benchmark")
    ap.add_argument("--lanes", type=int, default=64, help="Number of SoC processing lanes (default: 64 -> 10k+ signals)")
    ap.add_argument("--cycles", type=int, default=2000, help="Clock cycles to simulate (default: 2000)")
    ap.add_argument("--forkline", default="target/release/forkline.exe" if os.name == "nt" else "target/release/forkline")
    ap.add_argument("--no-questa", action="store_true")
    ap.add_argument("--no-nvc", action="store_true")
    ap.add_argument("--no-ghdl", action="store_true")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()

    fl = str(Path(args.forkline).resolve()) if Path(args.forkline).is_file() else shutil.which("forkline")
    if not fl:
        print("error: forkline binary not found (build with cargo build --release -p forkline-cli)", file=sys.stderr)
        return 1

    questa = None if args.no_questa else find_tool(
        os.environ.get("QUESTA_BIN"), ["vsim", "vsim.exe"],
        ["altera_lite/questa_fse/win64/vsim.exe", "intelFPGA_lite/questa_fse/win64/vsim.exe", "altera_lite/questa_fse/linux_x86_64/vsim"],
        ["*/questa*/win64/vsim.exe", "*/questa*/linux_x86_64/vsim"],
    )
    nvc = None if args.no_nvc else find_tool(
        os.environ.get("NVC_BIN"), ["nvc", "nvc.exe"],
        ["oss-cad-suite/bin/nvc", "oss-cad-suite/bin/nvc.exe"],
        [],
    )
    ghdl = None if args.no_ghdl else find_tool(
        os.environ.get("GHDL_BIN"), ["ghdl", "ghdl.exe"],
        ["oss-cad-suite/bin/ghdl", "oss-cad-suite/bin/ghdl.exe"],
        [],
    )
    lic = find_questa_license()

    src = generate_soc_vhdl(args.lanes, args.cycles)
    with tempfile.TemporaryDirectory(prefix="forkline_soc_bench_") as td:
        work = Path(td)
        vhd = work / "soc_bench.vhd"
        vhd.write_text(src, encoding="utf-8")

        results: dict[str, dict] = {}
        results["forkline"] = run_forkline(fl, vhd, args.cycles)
        if questa:
            results["questa"] = run_questa(questa, vhd, args.cycles, work, lic)
        if nvc:
            results["nvc"] = run_nvc(nvc, vhd, args.cycles, work)
        if ghdl:
            results["ghdl"] = run_ghdl(ghdl, vhd, args.cycles, work)

    hashes = {k: v.get("hash") for k, v in results.items() if v.get("ok")}
    unique_hashes = set(hashes.values())
    all_ok = all(v.get("ok") for v in results.values()) and len(unique_hashes) == 1 and None not in unique_hashes

    if args.json:
        print(json.dumps({"lanes": args.lanes, "cycles": args.cycles, "all_ok": all_ok, "results": results}, indent=2))
    else:
        fl_res = results["forkline"]
        vm = fl_res.get("vm_stats", {})
        print(f"=== Forkline M25 Large Synthetic SoC Benchmark ({args.lanes} lanes, {args.cycles} cycles) ===")
        print(
            f"  Design : {fl_res.get('signals', '?')} signals, {fl_res.get('instances', '?')} instances, "
            f"state={fl_res.get('state_bytes', 0):,} B, cow_regs={fl_res.get('cow_reg_bytes', 0):,} B"
        )
        print(
            f"  VM     : fast_path={vm.get('fast_path_pct', 0.0):.1f}% "
            f"(vm={vm.get('compiled_vm', 0)}, collapsed_ports={vm.get('collapsed_ports', 0)}, "
            f"fallback={vm.get('fallback_eval', 0)}, total={vm.get('total_procs', 0)}) "
            f"reasons={vm.get('fallback_reasons', [])}"
        )
        print(f"\n  {'Simulator':<12} {'Elab (ms)':>10} {'Sim (ms)':>10} {'Total (ms)':>11} {'Cyc/sec':>10} {'SOC_HASH':>12} {'Status':>8}")
        print("  " + "-" * 78)
        for name, r in results.items():
            if r.get("ok"):
                print(
                    f"  {name:<12} {r['elab_ms']:>10.1f} {r['sim_ms']:>10.1f} {r['total_ms']:>11.1f} "
                    f"{r['cycles_per_sec']:>10.1f} {str(r.get('hash')):>12} {'OK':>8}"
                )
            else:
                print(f"  {name:<12} {'FAIL':>10}  error={str(r.get('error', ''))[:60]}")
        print(f"\n  4-Way Hash Parity: {'PASS (' + next(iter(unique_hashes)) + ')' if all_ok else 'FAIL ' + str(hashes)}")

    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
