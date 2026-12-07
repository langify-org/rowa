#!/usr/bin/env bash
# bootstrap/bump_seed.sh — Deterministic 3-stage WASI 0.3 self-host promoter on standalone `wasmtime`:
#   bootstrap/rowac.wasm (seed) -> stage1.wasm -> stage2.wasm -> stage3.wasm
# Asserts `stage2.wasm == stage3.wasm` (SHA-256 fixed point) and updates `bootstrap/rowac.wasm`!

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
ROWAC_BIN="$REPO_ROOT/bin/rowac"
SEED_PATH="$SCRIPT_DIR/rowac.wasm"
SHA_PATH="$SCRIPT_DIR/SEED_SHA256"
ENTRY_SRC="$REPO_ROOT/selfhost/main.rowa"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/rowa-bump-XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

wasm-tools validate --features all "$SEED_PATH"

S1="$TMP_DIR/stage1.wasm"
S2="$TMP_DIR/stage2.wasm"
S3="$TMP_DIR/stage3.wasm"

T1="$(date +%s%3N)"
"$ROWAC_BIN" --wasm "$SEED_PATH" build "$ENTRY_SRC" -o "$S1" >/dev/null
wasm-tools validate --features all "$S1"
DT1=$(( $(date +%s%3N) - T1 ))

T2="$(date +%s%3N)"
"$ROWAC_BIN" --wasm "$S1" build "$ENTRY_SRC" -o "$S2" >/dev/null
wasm-tools validate --features all "$S2"
DT2=$(( $(date +%s%3N) - T2 ))

T3="$(date +%s%3N)"
"$ROWAC_BIN" --wasm "$S2" build "$ENTRY_SRC" -o "$S3" >/dev/null
wasm-tools validate --features all "$S3"
DT3=$(( $(date +%s%3N) - T3 ))

if ! cmp -s "$S2" "$S3"; then
  echo "✗ Fixed-point failure: stage2.wasm != stage3.wasm" >&2
  exit 1
fi

SHA2="$(sha256sum "$S2" | cut -d' ' -f1)"
SHA3="$(sha256sum "$S3" | cut -d' ' -f1)"
SZ1="$(stat -c%s "$S1")"
SZ2="$(stat -c%s "$S2")"
SZ3="$(stat -c%s "$S3")"

cp "$S2" "$SEED_PATH"
printf '%s  rowac.wasm (%s bytes)\n' "$SHA2" "$SZ2" > "$SHA_PATH"

echo "✓ stage1: ${SZ1} B (${DT1} ms)"
echo "✓ stage2: ${SZ2} B (${DT2} ms)  sha256=${SHA2}"
echo "✓ stage3: ${SZ3} B (${DT3} ms)  sha256=${SHA3}"
echo "✓ Fixed point verified (stage2 == stage3) -> updated bootstrap/rowac.wasm"
