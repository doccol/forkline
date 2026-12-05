#!/usr/bin/env bash
# Local release packager for Forkline (Linux / macOS — zero GitHub Actions CI required).
# Builds release `forkline` + `libforkline_vpi.{so,dylib}`, bundles the dual-TB Python SDK,
# generates an auditable Tool Verification Report (`tvr.json` + `tvr.html`), and writes
# `SHA256SUMS.txt` + `.tar.gz` under `dist/`.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

export RUSTFLAGS="-D warnings"

VERSION="$(sed -n 's/^version = "\([^"]*\)"/\1/p' Cargo.toml | head -n 1)"
VERSION="${VERSION:-0.1.0}"
OS="$(uname -s | tr '[:upper:]' '[:lower:]')"
ARCH="$(uname -m)"

SKIP_BUILD=0
if [[ "${1:-}" == "--skip-build" ]]; then
  SKIP_BUILD=1
fi

if [[ "$SKIP_BUILD" -eq 0 ]]; then
  echo "=== [1/4] Release Build (forkline CLI + forkline_vpi) ==="
  cargo build --release -p forkline-cli -p forkline-cocotb --quiet
fi

if [[ "$OS" == "darwin" ]]; then
  VPI_LIB="libforkline_vpi.dylib"
else
  VPI_LIB="libforkline_vpi.so"
fi

BUNDLE_NAME="forkline-${VERSION}-${OS}-${ARCH}"
DIST_DIR="$REPO_ROOT/dist"
BUNDLE_DIR="$DIST_DIR/$BUNDLE_NAME"

echo "=== [2/4] Assembling Bundle ($BUNDLE_DIR) ==="
rm -rf "$BUNDLE_DIR"
mkdir -p "$BUNDLE_DIR/bin" "$BUNDLE_DIR/lib" "$BUNDLE_DIR/docs"

cp "target/release/forkline" "$BUNDLE_DIR/bin/forkline"
cp "target/release/$VPI_LIB" "$BUNDLE_DIR/lib/$VPI_LIB"
cp "pyproject.toml" "$BUNDLE_DIR/pyproject.toml"
if [[ -f "LICENSE" ]]; then
  cp "LICENSE" "$BUNDLE_DIR/LICENSE"
fi
cp "README.md" "$BUNDLE_DIR/README.md"
cp "docs/ROADMAP.md" "$BUNDLE_DIR/docs/ROADMAP.md"
cp -R "python" "$BUNDLE_DIR/python"
find "$BUNDLE_DIR/python" -type d -name "__pycache__" -exec rm -rf {} + 2>/dev/null || true

echo "=== [3/4] Generating Qualification TVR Inside Bundle ==="
"$BUNDLE_DIR/bin/forkline" tvr --corpus corpus --out "$BUNDLE_DIR/tvr.json" --html "$BUNDLE_DIR/tvr.html"

echo "=== [4/4] Computing SHA256SUMS.txt & Archive ==="
if command -v sha256sum >/dev/null 2>&1; then
  HASH_CMD="sha256sum"
else
  HASH_CMD="shasum -a 256"
fi

(
  cd "$BUNDLE_DIR"
  find . -type f ! -name "SHA256SUMS.txt" | sed 's|^\./||' | LC_ALL=C sort | while read -r f; do
    $HASH_CMD "$f"
  done > SHA256SUMS.txt
)

TAR_PATH="$DIST_DIR/${BUNDLE_NAME}.tar.gz"
rm -f "$TAR_PATH"
tar -czf "$TAR_PATH" -C "$DIST_DIR" "$BUNDLE_NAME"

echo ""
echo "Packaged: $TAR_PATH"
$HASH_CMD "$TAR_PATH"
