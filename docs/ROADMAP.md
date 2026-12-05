# Forkline Roadmap (M10–M26)

## Strategic Principles

1. **Deterministic verification foundation**: Optimize for deterministic, auditable, trustworthy simulation and verification. (This is an architectural goal, not a claim of ISO 26262 or DO-254 certification.)
2. **Pragmatic Zero-Dep Policy**: Core crates (`forkline-base` through `forkline-cli`, `forkline-mcp`, `forkline-formal`, `forkline-cocotb`) stay pure `std` Rust by default. External dependencies are introduced only when evolution strictly demands them, isolated behind opt-in feature flags or local verification tools.
3. **Dual Testbench Architecture**:
   - **Full `cocotb` GPI compatibility** (`SIM=forkline`, async `@cocotb.test()`, `RisingEdge`, `Clock`, `Timer`, etc.).
   - **First-class custom TB interface** (`tbf_abi_v1`/`v2`, native Rust/C-ABI/Python direct control with CoW snapshots, fault injection, causal slicing, xguard, and MCP time-travel).
4. **Clean-Room In-Repo Corpus**: Maintain a self-contained clean-room VHDL-2008 RTL + TB + PSL + fault/formal verification suite under `corpus/`, verified locally via `scripts/verify_local.ps1` / `scripts/verify_local.sh` (with optional local GHDL, Z3, and `fst2vcd` oracles — no GitHub Actions CI for now).

---

## Related tools

Forkline can be used as a local engine for VHDL testbenches (`tbf_abi_v1`) and for MCP-based debug tools. Some MCP commands are also exposed under `probe_*` aliases in the daemon. This repository is the simulator only.

---

## Milestones

### M10 — Safety-Grade Hardening, Security & Clean-Room Corpus
- **`fl-m10-sec`**: Allowlist `solver` in `forkline-formal` & MCP `forkline_formal_smt2` with subprocess timeout + output cap; fix `tool_tbf_xguard` case folding; wire opt-in live coverage into `forkline_load` / `forkline_cov_report`.
- **`fl-m10-vm9`**: Preserve full IEEE 1164 9-state semantics (`U/X/0/1/Z/W/L/H/-`) when running bytecode VM (fallback to 9-state evaluator when non-`0/1` states are present); fix deposit `WriteKind::Deposit` tagging in provenance.
- **`fl-m10-ffi`**: Panic-safe `extern "C"` boundaries (`catch_unwind` + lock-poison recovery) in `forkline-cocotb`; bound `str_arena`/`vec_arena` memory growth; remove shadowed `python/forkline_cocotb.py`.
- **`fl-m10-scope`**: Scope `forkline-elab` package tables by `(Lib, Pkg, Sym)` instead of bare `Symbol`; replace 2-pass package analysis in `forkline-sema` with topological dependency sorting.
- **`fl-m10-corpus`**: Author 10 clean-room VHDL-2008 verification blocks in `corpus/` covering packages, multi-driver 9-state buses, UART/FSM coverage, async FIFO BRAM CoW, parity fault injection + causal slice/diff, PSL arbiter, formal coverage holes, VHDL-2008 TB constructs, `tbf_abi_v1`, and Python/cocotb SPI DUT.
- **`fl-m10-oracles`**: Provide local verification scripts (`scripts/verify_local.ps1` and `scripts/verify_local.sh`) running workspace/corpus tests, Python VPI E2E, and optional local GHDL differential checks, Z3 formal proof/witness checks, and `fst2vcd` FST validation on `corpus/` (all verification run locally, without GitHub Actions CI).
- **`fl-m10-split`**: Modularize largest monolithic files, add `forkline-hir` unit tests, and update `README.md` to match current capabilities.

### M11 — Dual Testbench Platform (True `cocotb` GPI + Custom TB SDK) *(Completed)*
- True async `cocotb` 2.x GPI backend (`python/forkline_cocotb/simulator_backend.py`) + `ForklineCocotbRunner` packaged with `pyproject.toml` (`@cocotb.test()`, `Clock`, `RisingEdge`, `FallingEdge`, `Timer`, `ReadOnly`, `ReadWrite`, `NextTimeStep`, `First`, `Force`, `Release`, `Deposit`, `cocotb.start_soon`, plus Forkline CoW `snapshot()`/`restore()` directly inside tests).
- Upgraded `forkline-cocotb` C-ABI (`forkline_vpi_load_opts` with dirs/libs/generics/live coverage, >64-bit `vpiVectorVal`, `forkline_vpi_step_slot`, `forkline_vpi_settle_deltas`, `forkline_vpi_inject_bit_flip`, `forkline_vpi_xguard_json`, `forkline_vpi_cov_json`, `vpi_chk_error`, and IEEE force/release driven-value restoration).
- First-class Custom TB SDKs: high-speed zero-event-loop Python SDK (`python/forkline_tb` with `Session`, `Signal`, `with sim.branch():`, `inject_bit_flip`, `xguard`, `coverage`) + compiled native Rust harness (`forkline_sim::ForklineTb`).
- Real-world `fpga-library` & `probe` compatibility closures: statement-level VHDL-2008 PSL (`default clock is ...; cover { ... }; assert always ...;` — 350/350 `fpga-library/lib` files parse clean), IEEE 1164 `to_x01`/`to_x01z`/`to_ux01`/`to_bit`/`to_bitvector` builtins (`tb_io_sync` PASS), and bit-string default param normalization for nested `wait` procedures (`tb_tbf_timer` 5/5 PASS).
- Streaming multi-block chunked FST writer (`FstWriter::create_filtered`, bounded RAM, real UTC timestamps, `--wave-scope`) + zero-dep `forkline.toml` project manifest (`--manifest` / auto-discovery).

### M12 — Safety-Grade Verification Closure (Fault v2, Formal v2 & Auditability) *(Completed)*
- Fault Engine v2: `SEU`, `MBU`, `SET` (timed force+auto-release), `StuckAt0`, `StuckAt1`, Enum FSM injection, structural Cone-of-Influence (`--coi-prune`) pruning, causal fault clustering, bit-for-bit cross-thread determinism (`-j 1 == -j N`), and FIPS 180-4 SHA-256 manifests exported as JSON (`--manifest-out`), CSV (`--csv`), and self-contained HTML (`--html`).
- Formal v2: Multi-clock domain filtering (`--clock`) with foreign-domain clock-enable modeling, strict unsupported-construct diagnostics (`--strict`), standard BTOR2 export (`--btor2`) for unbounded k-induction / IC3-PDR (`pono`/`avr`/`bitwuzla`), closed-loop 9-state simulation witness replay + toggle-hole discovery in `forkline close`, and runnable VHDL + `cocotb` + `forkline_tb` witness regression emitters.
- Verification artifacts: pure-`std` FIPS 180-4 SHA-256 (`forkline-base`), LCOV (`.info`) & Cobertura XML (`--lcov`/`--cobertura`) exports, SHA-256 source-bound coverage exclusion waivers (`--waivers`, rejecting stale hashes), and automated Tool Verification Report generator (`forkline tvr`).

### M13 — Scale, Incremental Disk Cache, Tier-2 AOT C99 & Autonomous MCP v3 *(Completed)*
- Content-addressed incremental disk cache (`crates/forkline-cli/src/cache.rs`, `.forkline/cache/<ver>_v1_<sha256>.json`, atomic writes, `forkline parse --cache` / `--no-cache`, and `forkline cache [status|clean]`).
- Zero-dependency Tier-2 AOT C99 codegen backend (`crates/forkline-sim/src/aot.rs`, `forkline aot --top <DUT> -o <out.c>`) lowering VM-compiled RTL processes into self-contained portable C99 with signal metadata macros, initial snapshot sync, delta/cycle stepping, and differential parity testing.
- Autonomous MCP v3 tools (`crates/forkline-mcp/src/tools/v3.rs`): `forkline_fault_campaign`, `forkline_close_holes`, `forkline_wave_sparkline` (CoW-isolated LLM-friendly ASCII sparklines + transitions), and `forkline_formal_btor2`.
- Local release packaging scripts (`scripts/package_local.ps1` and `scripts/package_local.sh`) assembling release CLI + VPI shared library + dual-TB Python SDK + Tool Verification Report (`tvr.json`/`tvr.html`) + `SHA256SUMS.txt` under `dist/`.

### M14 — Native Safety & Lab Workflows (`cdc`, `chaos`, `mine`, `hw-replay`) *(Completed)*
- Static Clock-Domain-Crossing & async-reset analyzer (`crates/forkline-elab/src/cdc.rs`, `forkline cdc`, MCP `forkline_cdc`/`probe_cdc`): classifies `ok_sync`, `ok_gray`, `ok_qualified`, `ok_memory`, and detects `unsynchronized`, `multibit`, `glitch_sync`, `reconvergence`, `glitch_reset`, and opt-in `async_input` with glob waivers.
- Native CoW Power-Up Chaos, X-Prop & BRAM RDW Engine (`crates/forkline-sim/src/chaos.rs`, `forkline chaos`, MCP `forkline_chaos`/`probe_chaos`/`probe_xprop`): paired `0x55`/`0xAA` or `0x00`/`0xFF` seeding of unreset registers & RAMs, same-clock BRAM Read-During-Write collision perturbation (`--rdw`), automatic valid/handshake qualification (`--qual`), and CoW single-target culprit isolation.
- Native Invariant Miner & Synthesizable VHDL-2008 Flight-Recorder Monitor Emitter (`crates/forkline-sim/src/mine.rs`, `forkline mine`, MCP `forkline_mine`/`probe_mine`): mines `onehot`, `onehot0`, `mutex`, `gray`, `range`, `implies`, `implies_next`, `reqack`, and `fsm` invariants, ranks by CoW mutant kills (`--rank-mutants`), and emits synthesizable VHDL-2008 monitors (`--emit-hw-monitor`).
- Native Hardware Waveform Replay Engine (`crates/forkline-sim/src/hw_replay.rs`, `forkline hw-replay`, MCP `forkline_hw_replay`/`probe_hw_replay`): pure-`std` VCD, CSV (SignalTap/ILA/Saleae), and `probe-capture-1` JSON parsers, direct in-memory DUT replay pinpointing first HW-vs-RTL mismatch, and portable VHDL-2008 self-checking TB export (`--emit-tb`).

### M15–M19 — Frontend/VM Performance, Strict Soundness, Differential Oracles & TVR v2 *(Completed)*
- **M15**: Parallel frontend & bytecode VM throughput optimization (9x faster elaboration, 2.8x faster simulation).
- **M16**: Fail-loud runtime traps, strict formal completeness guard (`strict=true` default, zero false-UNSAT on partial models), and 22/22 `tbf_abi_v1` verification closure.
- **M17**: Dual-execution lockstep validator (`FORKLINE_VERIFY_VM=1`, `EvalCtx == Bytecode VM`), 3-way VHDLSmith differential generator, and randomized Tier-2 AOT C99 equivalence gate.
- **M18**: IEEE 1076-2008 language conformance expansion, syntax/elaboration fuzzing, and bounded DoS watchdogs.
- **M19**: Tool Verification Report (TVR) v2 (live binary & corpus FIPS 180-4 SHA-256, reproducibility gate, and `Bytecode == EvalCtx` coverage parity gate).

### M20–M25 — LRM Conformance Closure, 4-Way Questa/NVC/GHDL + VCD Oracle, Miri FFI & 9-Gate TVR v3 *(Completed)*
- **M20**: Strict IEEE 1076 static semantic analysis (`check`, duplicate/width/type/case/sensitivity/port-direction checks) and multi-simulator negative oracle.
- **M21**: IEEE 1076 §14.7 runtime subtype range, array index/slice bounds, vector length, and 32-bit signed `integer` overflow traps across both `EvalCtx` and Bytecode VM.
- **M22**: 4-way cross-simulator differential oracle (`scripts/diff_oracle.py`: Forkline vs Questa 2025.2 vs NVC vs GHDL), picosecond-normalized VCD trace comparator, 5-profile VHDLSmith v2 (>64-bit vectors, 9-state resolved buses, inertial/reject-inertial/transport delays, hierarchy/records/2D arrays), and delta-debugging shrinker.
- **M23**: Out-of-tree LRM conformance closure (`std.textio`, attributes, records, configurations, protected types).
- **M24**: Closed-loop formal witness replay (`--verify-witness` under `VERIFY_VM=1`), dual-solver `z3 == cvc5` agreement, Clang UBSan-clean AOT C99 emission, and Miri `-Zmiri-strict-provenance` FFI verification.
- **M25**: VM fast-path diagnostics (`--vm-stats`, >=95% synthesizable DUT fast-path gate), 10k-signal hierarchical SoC scale benchmark (`scripts/bench_soc.py`), and a 9-gate Tool Verification Report, TVR v3 (`forkline tvr`).

### M26 — Security Hardening, FFI/MCP Confinement & Audit Closure *(Completed)*
- **VPI FFI (`forkline-cocotb`)**: Explicit `pub unsafe extern "C" fn` pointer contracts, 16-slot error ring preserving C-string lifetimes across calls, strict `VPI_VECTOR_VAL` layout/width validation, arbitrary-width (>64-bit) `VPI_HEX_STR_VAL` / `VPI_OCT_STR_VAL` R/W with X/Z metavalues, generation-tagged handle slot recycling + reload invalidation across single-session loads, and fail-closed `2,000,000`-iteration scheduler cap.
- **MCP Daemon (`forkline-mcp`)**: Hardened `PathJail` (blocking Windows drive-relative `C:foo`, NTFS ADS `file:stream`, and verbatim `..` escapes), strict `session_id` & confined spill/VCD paths, 4 MiB stdio JSON-RPC line cap with recovery, non-mutating in-memory state save/restore on `vcd`/`when`/`changes`, linear-time glob matcher, SHA-256 source-content cache keys, and bounded session/checkpoint/branch capacities.
- **CLI, Python SDKs & Scripts**: Femtosecond-accurate `parse_time_fs`, strict `--solve` validation, Git-SHA-keyed `.forkline/cache` with atomic PID+seq temp files, honest 8/9 skip reporting & `--require-solvers` in `forkline tvr` with HTML escaping, >31-bit & dynamic-buffer fixes in `python/forkline_cocotb`, full `.sh`/`.ps1` verification parity (`clippy -D warnings`, `FORKLINE_VERIFY_VM=1`, `FORKLINE_SOLVER_DIR`), expanded VHDLSmith/negative oracle cases, and repository hygiene (`LICENSE`, `.gitignore`).

### M27 — Soundness Closure & Regression Suite *(Completed)*
- **Formal Soundness (`forkline-formal`)**: Multi-block same-edge clocked process lowering, strict rejection of mixed/falling edges and arbitrary `clk'event` conjuncts, bit-level definite-assignment checks for stateful process variables & unlowerable initializers, sound `seu@c` k-induction and bound checks, BTOR2 `--clock`/init/fault guards, shared foreign clock enables across miter copies, and PSL warning propagation + `cycles=0` guard.
- **Simulator Kernel (`forkline-sim`)**: Type-aware `bit`/`boolean` `rising_edge`/`falling_edge` across `state`/`kernel`/`bytecode`, shared `port_assign_fanout` under provenance, VM 9-state bail-out with `--cov` & persistent locals, >64-bit & empty-vector divide-by-zero parity, multi-driver resolution under `force`/`release`, monotonic simulation time, permissive delta-limit warning/cleanup, and local `protected` variable deallocation.
- **Frontend, Verification Engines & Integration**: LRM-accurate `mod`, 1M-step const-eval fuel (`E_CONST_FUEL`), `case`/`exit`/`next`, `integer(real)` rounding, §12.4 `use` homograph hiding, strict overload disambiguation, non-associative `=`/shift/`**` & `E_UNSUPPORTED_DIRECTIVE`; golden-run fault baseline validation, non-vacuous `cert` denominators, worker panic propagation, `EquivalentBounded` in mutation score, `fix` hang rejection, structural CDC Gray-code checks; `build.rs` ref+dirty tracking, `forkline cache gc`, MCP `catch_unwind` + `as_u64()` + fuzz caps, VPI `in_flight_cbs` cancellation safety, strict `parse_time_ns`, and clean-room `corpus/11_soundness_regressions`.
