# Clean-Room VHDL-2008 Conformance & Verification Corpus (`corpus/`)

100% clean-room authored RTL and self-checking testbenches covering every Forkline subsystem,
verified locally via `scripts/verify_local.ps1` (Windows) or `scripts/verify_local.sh` (Linux/macOS)
against Forkline and optional locally installed external oracles (GHDL differential oracle, Z3 formal
BMC & reachability, and `fst2vcd` waveform tooling).

| Block | Focus | External Oracles |
|---|---|---|
| `01_alu_pkg_chain` | 4-deep reverse-ordered package chain, colliding symbols, `clog2`, parameterized ALU | GHDL 0-diff |
| `02_tristate_i2c_bus` | IEEE 1164 9-state multi-driver resolution (`Z`/`H`/`L`/`X`), inertial vs transport delays | GHDL 0-diff |
| `03_uart_tx_rx` | Dual FSMs, records, `if-generate`, statement/branch/FSM/toggle coverage | GHDL 0-diff + FST |
| `04_async_fifo_bram` | Dual-clock Gray-code async FIFO with >256 B BRAM (`Arc` CoW slab) | GHDL 0-diff |
| `05_parity_pipe_fi` | Parity-protected pipeline for deterministic `fault`, `diff`, and `slice` | Golden fault count |
| `06_psl_arbiter` | Round-robin arbiter with `-- psl always/next/never/cover` (+ `G_BUG` falsification) | Z3 UNSAT / SAT |
| `07_formal_cov_hole` | Guarded FSM with reachable `ST_UNLOCKED` and unreachable `ST_DEAD` | Z3 + `forkline close` |
| `08_vhdl2008_tb_features` | Protected types, `access` heap, `textio`, `alias`, `block`, `case-generate`, `fixed_pkg`, `math_real` | GHDL 0-diff |
| `09_tbf_abi_harness` | Native `tbf_abi_v1` (0x1FF) capabilities | Forkline self-check |
| `10_cocotb_spi_dut` | SPI controller DUT tested via standalone VHDL TB and Python VPI (`test_spi_vpi.py`) | Python VPI + CoW |
| `11_soundness_regressions` | M27 soundness regressions: `bit` clock edges, const-vs-runtime `mod` & >4096-iter loop, multi-block clocked formal DUT | Forkline + Z3 |

## Quick Commands

```powershell
# Run all 10 clean-room testbenches in parallel
forkline test corpus

# Fault campaign + causal diff/slice on block 05
forkline fault --top tb_cr05_parity_pipe_fi --scope .tb_cr05_parity_pipe_fi.u_dut --at 35ns --stop 120ns --detect FAULT_DETECTED --out OUT_MISMATCH corpus/05_parity_pipe_fi
forkline diff --top tb_cr05_parity_pipe_fi --inject .tb_cr05_parity_pipe_fi.u_dut.r_stage1 --bit 0 --at 35ns --stop 120ns --json corpus/05_parity_pipe_fi

# Formal reachability & coverage closure on block 07
forkline formal --top cr07_formal_lock --cycles 6 --target r_state=ST_UNLOCKED --solve z3 corpus/07_formal_cov_hole
```
