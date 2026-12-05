#!/usr/bin/env bash
# Box lint gate: clippy over every crate and target with warnings denied.
# Usage: scripts/check-lints.sh   (exit 0 = clean)
set -euo pipefail
cd "$(dirname "$0")/.."
cargo clippy --workspace --all-targets -- -D warnings
echo "check-lints: clippy clean"
