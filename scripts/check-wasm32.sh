#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if ! rustup target list --installed | grep -q wasm32-unknown-unknown; then
  echo "error: rustup target wasm32-unknown-unknown is not installed" >&2
  exit 2
fi

cargo build --release --target wasm32-unknown-unknown -p forkline-sim -p forkline-elab

SMOKE_DIR="${CARGO_TARGET_DIR:-target}/wasm-smoke"
CARGO_TARGET_DIR="$SMOKE_DIR" cargo build --release --target wasm32-unknown-unknown \
  --manifest-path tools/wasm-smoke/Cargo.toml

WASM="${SMOKE_DIR}/wasm32-unknown-unknown/release/forkline_wasm_smoke.wasm"
if command -v node >/dev/null 2>&1; then
  node tools/wasm-smoke/run.mjs "$WASM"
else
  echo "node not found: build-only"
fi

echo "check-wasm32: OK"
