# Forkline

Forkline is an independent, from-scratch VHDL-2008 simulator written in Rust.
The core engine has no crates.io dependencies. It is not a fork of NVC or GHDL.

## Build

You need Rust 1.94 or later (the workspace uses edition 2024).

```sh
cargo build --release -p forkline-cli
./target/release/forkline --help
cargo test --workspace
```

`scripts/verify_local.sh` (and `scripts/verify_local.ps1` on Windows) run a
broader local check, including the in-tree corpus. Optional tools such as GHDL,
Z3, and `fst2vcd` are used only when they are already on `PATH`; they are not
required to build or to run the in-repo tests.

Example simulation of a corpus testbench:

```sh
./target/release/forkline sim --top tb_cr03_uart_tx_rx --stop 600ns corpus/03_uart_tx_rx
```

The CLI also offers `parse`, `check`, `elab`, `test`, `formal`, and other
commands. Run `forkline --help` for the current list.

## Status

This tree is a cleaned snapshot of development commit `9328e67`
(5 December 2026, gate passed 18:06 Europe/Stockholm). The front-end, elaborator, and simulator cover a
substantial subset of VHDL-2008. Some areas — including PSL, VHPI, VHDL-2019,
and parts of the standard packages — are still incomplete, and a number of
tests in the external suites still fail. See [CONFORMANCE.md](CONFORMANCE.md).

In-tree capabilities include:

- A lossless VHDL-2008 parser, semantic analysis, and elaborator
- A 9-state IEEE 1164 simulation kernel, with a bytecode VM and an optional
  C99 AOT backend
- Built-in `std` / `ieee` packages implemented in Rust (the IEEE VHDL
  package sources are not shipped here)
- Waveform output (FST and VCD). GTKWave `fst2vcd` checking is optional in
  the local verify script and is not re-checked on every snapshot
- A small formal BMC/witness path (needs an external solver such as Z3),
  coverage, fault injection, and an MCP debug daemon
- A VPI library and optional Python runners for cocotb 2.x and a custom
  testbench SDK
- An 11-block clean-room corpus under `corpus/`, plus several hundred
  in-repo Rust tests (823 at this snapshot)

## Conformance

Forkline is an independent, from-scratch VHDL-2008 simulator written in Rust. It is not a fork of NVC or GHDL, and it is not affiliated with, endorsed by, or derived from those projects (or from Siemens Questa, or from IEEE).

In addition to its own clean-room corpus and in-repo Rust tests, Forkline is checked against the public test suites of the NVC and GHDL open-source VHDL simulators, and against the VESTS suite as shipped with GHDL. Those suites are cloned at test time and are not distributed in this repository.

As of commit `9328e67` (5 December 2026, gate passed 18:06 Europe/Stockholm):

- NVC `test/regress`: **850 / 1231** strict passes (core **733 / 982**). “Strict” means exit status plus, where present, gold-output messages in order. Core excludes PSL, VHPI, VHDL-2019, coverage, waveform, and other non-language harness flags. A looser “functional” figure of 860 / 1231 (core 742 / 982) also counts ten expected-error tests whose gold wording still differs.
- GHDL `testsuite/gna`: **612 / 1178**, scoring success/failure against the suite plan (not gold text).
- VESTS (from GHDL, excluding VHDL-AMS): **2969 / 3648**, same success/failure scoring.

These figures are measurements of Forkline on those suites, not a claim that Forkline is IEEE 1076 certified, or that it already matches NVC or GHDL on the whole language.

See [CONFORMANCE.md](CONFORMANCE.md) for how a pass is counted and how to
fetch the suites yourself.

## Documentation

- [CHANGELOG.md](CHANGELOG.md) — public-snapshot checkpoints and suite counts
- [CONFORMANCE.md](CONFORMANCE.md) — external suite setup and scoring
- [docs/ROADMAP.md](docs/ROADMAP.md) — completed engineering milestones
- [CONTRIBUTING.md](CONTRIBUTING.md) — build notes and project conventions
- [NOTICE](NOTICE) — copyright and third-party name attribution

## License

Copyright 2026 Douglas Colling.

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE)), or
- MIT license ([LICENSE-MIT](LICENSE-MIT)),

at your option. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
