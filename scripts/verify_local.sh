#!/usr/bin/env bash
# Local verification suite for Forkline (Linux / macOS parity with verify_local.ps1).
# Runs clippy (-D warnings), zero-warning Rust tests, release CLI+VPI build, parallel
# clean-room corpus (FORKLINE_VERIFY_VM=1), TVR v3, Python Dual-TB E2E, and optional
# local external oracles (4-way diff_oracle.py + VCD, Z3/cvc5 --verify-witness, fst2vcd).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

export RUSTFLAGS="-D warnings"

SKIP_RELEASE=0
if [[ "${1:-}" == "--skip-release" ]]; then
  SKIP_RELEASE=1
fi

if [[ -n "${FORKLINE_SOLVER_DIR:-}" ]]; then
  export PATH="${FORKLINE_SOLVER_DIR}:$PATH"
fi

echo "=== [1/6] Workspace Clippy Lint Gate (-D warnings) ==="
cargo clippy --workspace --all-targets --quiet -- -D warnings

echo "=== [2/6] Workspace & Clean-Room Corpus Tests (RUSTFLAGS=-D warnings) ==="
cargo test --workspace --quiet

if [[ "$SKIP_RELEASE" -eq 0 ]]; then
  echo "=== [3/6] Release Build (forkline CLI + forkline_vpi) ==="
  cargo build --release -p forkline-cli -p forkline-cocotb --quiet
fi

if [[ -x "target/release/forkline" ]]; then
  FORKLINE_BIN="./target/release/forkline"
else
  FORKLINE_BIN="./target/debug/forkline"
fi

echo "=== [4/6] Parallel Clean-Room Corpus (FORKLINE_VERIFY_VM=1) & TVR v3 ==="
FORKLINE_VERIFY_VM=1 "$FORKLINE_BIN" test -j 4 --stop 1ms corpus
"$FORKLINE_BIN" tvr --corpus corpus

PY_CMD=""
if command -v python3 >/dev/null 2>&1; then
  PY_CMD="python3"
elif command -v python >/dev/null 2>&1; then
  PY_CMD="python"
fi

echo "=== [5/6] Python Dual-TB E2E (VPI + Custom TB SDK + Real Async cocotb) ==="
if [[ -n "$PY_CMD" ]]; then
  "$PY_CMD" corpus/10_cocotb_spi_dut/test_spi_vpi.py
  "$PY_CMD" corpus/10_cocotb_spi_dut/test_spi_custom_tb.py
  if "$PY_CMD" -c "import cocotb" >/dev/null 2>&1; then
    "$PY_CMD" corpus/10_cocotb_spi_dut/test_spi_cocotb.py
  else
    echo "  [SKIP] cocotb Python package not installed locally"
  fi
else
  echo "  [SKIP] python3 not found"
fi

echo "=== [6/6] Optional Local External Oracles (4-Way Diff + VCD / Z3+cvc5 / fst2vcd) ==="
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

if [[ -n "$PY_CMD" && -f "scripts/diff_oracle.py" ]]; then
  "$PY_CMD" -u scripts/diff_oracle.py --forkline "$FORKLINE_BIN" --corpus --negative --smith 15 --vcd --jobs 4
elif command -v ghdl >/dev/null 2>&1; then
  (
    cd "$TMP_DIR"
    for entry in \
      "01_alu_pkg_chain/tb_cr01_alu_pkg_chain.vhd:tb_cr01_alu_pkg_chain" \
      "02_tristate_i2c_bus/tb_cr02_tristate_i2c_bus.vhd:tb_cr02_tristate_i2c_bus" \
      "03_uart_tx_rx/tb_cr03_uart_tx_rx.vhd:tb_cr03_uart_tx_rx" \
      "04_async_fifo_bram/tb_cr04_async_fifo_bram.vhd:tb_cr04_async_fifo_bram" \
      "05_parity_pipe_fi/tb_cr05_parity_pipe_fi.vhd:tb_cr05_parity_pipe_fi" \
      "06_psl_arbiter/tb_cr06_psl_arbiter.vhd:tb_cr06_psl_arbiter" \
      "07_formal_cov_hole/tb_cr07_formal_cov_hole.vhd:tb_cr07_formal_cov_hole" \
      "10_cocotb_spi_dut/tb_cr10_spi_ctrl.vhd:tb_cr10_spi_ctrl"
    do
      file="${entry%%:*}"
      top="${entry##*:}"
      rm -f work-obj08.cf
      ghdl -a --std=08 "$REPO_ROOT/corpus/$file"
      ghdl -e --std=08 "$top"
      ghdl -r --std=08 "$top" --stop-time=1ms --assert-level=error
    done
  )
  echo "  [PASS] GHDL differential oracle (8/8 clean-room benches)"
else
  echo "  [SKIP] ghdl not installed locally"
fi

AVAIL_SOLVERS=()
for s in z3 cvc5; do
  if command -v "$s" >/dev/null 2>&1; then
    AVAIL_SOLVERS+=("$s")
  fi
done

if [[ "${#AVAIL_SOLVERS[@]}" -gt 0 && -n "$PY_CMD" ]]; then
  "$PY_CMD" - "$FORKLINE_BIN" "${AVAIL_SOLVERS[@]}" <<'PY'
import json, subprocess, sys

fl = sys.argv[1]
solvers = sys.argv[2:]
verdicts = {}

def run_json(args):
    return json.loads(subprocess.check_output([fl] + args, text=True))

for s in solvers:
    r_ok = run_json(["formal", "--top", "cr06_psl_arbiter", "--cycles", "5", "--psl", "--solve", s, "--verify-witness", "--json", "corpus/06_psl_arbiter"])
    assert r_ok.get("solver_status") == "unsat", (s, r_ok)
    r_bug = run_json(["formal", "--top", "cr06_psl_arbiter", "-gG_BUG=true", "--cycles", "4", "--psl", "--solve", s, "--verify-witness", "--json", "corpus/06_psl_arbiter"])
    assert r_bug.get("solver_status") == "sat" and r_bug.get("witness_verified") is True, (s, r_bug)
    r_reach = run_json(["formal", "--top", "cr07_formal_lock", "--cycles", "6", "--target", "r_state=ST_UNLOCKED", "--solve", s, "--verify-witness", "--json", "corpus/07_formal_cov_hole"])
    assert r_reach.get("solver_status") == "sat" and r_reach.get("witness_verified") is True, (s, r_reach)
    r_dead = run_json(["formal", "--top", "cr07_formal_lock", "--cycles", "6", "--target", "r_state=ST_DEAD", "--solve", s, "--verify-witness", "--json", "corpus/07_formal_cov_hole"])
    assert r_dead.get("solver_status") == "unsat", (s, r_dead)
    verdicts[s] = f"{r_ok['solver_status']}/{r_bug['solver_status']}/{r_reach['solver_status']}/{r_dead['solver_status']}"

assert len(set(verdicts.values())) == 1, f"Dual-solver disagreement: {verdicts}"
print(f"  [PASS] Formal SMT oracle + closed-loop --verify-witness ({' == '.join(solvers)}: 4/4 proofs & replayed witnesses)")
PY
else
  echo "  [SKIP] neither z3 nor cvc5 installed locally"
fi

if command -v fst2vcd >/dev/null 2>&1; then
  TMP_FST="$TMP_DIR/cr03.fst"
  TMP_VCD="$TMP_DIR/cr03.vcd"
  "$FORKLINE_BIN" sim --top tb_cr03_uart_tx_rx --stop 600ns --wave "$TMP_FST" corpus/03_uart_tx_rx >/dev/null
  fst2vcd "$TMP_FST" -o "$TMP_VCD"
  test -s "$TMP_VCD"
  grep -q 'r_tx_st' "$TMP_VCD"
  rm -f "$TMP_FST" "$TMP_VCD"
  echo "  [PASS] fst2vcd waveform oracle"
else
  echo "  [SKIP] fst2vcd not installed locally"
fi

echo "ALL LOCAL CHECKS PASSED."
