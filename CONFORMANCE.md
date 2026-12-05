# External conformance suites

Forkline is an independent, from-scratch VHDL-2008 simulator written in Rust. It is not a fork of NVC or GHDL, and it is not affiliated with, endorsed by, or derived from those projects (or from Siemens Questa, or from IEEE).

In addition to its own clean-room corpus and in-repo Rust tests, Forkline is checked against the public test suites of the NVC and GHDL open-source VHDL simulators, and against the VESTS suite as shipped with GHDL. Those suites are cloned at test time and are not distributed in this repository.

As of commit `9328e67` (5 December 2026, gate passed 18:06 Europe/Stockholm):

- NVC `test/regress`: **850 / 1231** strict passes (core **733 / 982**). “Strict” means exit status plus, where present, gold-output messages in order. Core excludes PSL, VHPI, VHDL-2019, coverage, waveform, and other non-language harness flags. A looser “functional” figure of 860 / 1231 (core 742 / 982) also counts ten expected-error tests whose gold wording still differs.
- GHDL `testsuite/gna`: **612 / 1178**, scoring success/failure against the suite plan (not gold text).
- VESTS (from GHDL, excluding VHDL-AMS): **2969 / 3648**, same success/failure scoring.

These figures are measurements of Forkline on those suites, not a claim that Forkline is IEEE 1076 certified, or that it already matches NVC or GHDL on the whole language.

## How a pass is counted

**NVC `test/regress` (strict, the number quoted above):**

- A positive test passes only if Forkline exits 0 and, when a gold file
  exists, every gold message appears in order in the output
  (whitespace-normalised).
- A test flagged `fail` passes only if Forkline exits non-zero, plus the
  same gold check when a gold file exists.
- “Exit-only” (ignore gold) is a looser internal metric and must not be
  quoted as the official count.
- **Core 982** is a language-focused filter of the 1231 `.vhd` entries in
  NVC’s `testlist.txt`. It drops `2019`, `vhpi`, `verilog`, `mixed`, `psl`,
  `cover`, `wave`, `gtkw`, `tcl`, `plugin`, `shell`, `dump-arrays`, `seed`,
  `shuffle`, `per-file`, `export`, and `covdb`. PSL, VHPI, and VHDL-2019 are
  therefore not in the core denominator.

**GHDL `testsuite/gna` and VESTS (as shipped in GHDL):**

- A test passes when Forkline’s success or failure matches the suite
  script’s expectation (`run_ok`, `compile_ok`, `ana_fail`, `run_fail`).
  This is not a gold-output compare.
- Tests the harness cannot plan (shell logic, synthesis, multi-library,
  VHPI conditionals, and similar) are skipped and are not in the 1178 /
  3648 denominators.

These suites are not IEEE certification, and the numbers are not a claim
of full language parity with NVC or GHDL.

## Fetch the suites at test time

The suites are **not** included in this repository and must not be
vendored or git-submoduled here. Clone them yourself when you want to
reproduce a measurement.

### NVC `test/regress`

```sh
git clone https://github.com/nickg/nvc.git
cargo build --release -p forkline-cli
python3 scripts/nvc_regress.py \
  --forkline target/release/forkline \
  --regress nvc/test/regress \
  --out nvc_results.csv \
  --mode normal
```

`scripts/nvc_regress.py` is original Forkline runner code. It reads
`testlist.txt` from a local NVC checkout and applies the strict pass
rule described above. Use `--mode normal` for the official count.
`--jobs` and `--timeout` are optional.

NVC is licensed under the GPL-3.0. Keep the clone outside this
repository.

### GHDL `gna` and VESTS

```sh
git clone https://github.com/ghdl/ghdl.git
```

GHDL’s testsuite (including VESTS, under `testsuite/vests`, excluding
VHDL-AMS) lives in that clone. GHDL is licensed under the GPL-2.0 or
later; VESTS as shipped with GHDL is under the GPL-2.0 or later.

The numbers quoted above were measured with a separate private harness
that clones those trees at test time and scores success or failure
against the suite plan. That harness is not distributed here. You can
still run individual tests with `forkline check` / `forkline sim`, or
adapt `scripts/nvc_regress.py` as a starting point for a local runner.
A public GHDL/VESTS runner may be added later.

Do not copy suite source files into this repository.
