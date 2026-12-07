#!/usr/bin/env bash
# selfhost/bootstrap_verify.sh — Automated Stage 1 -> Stage 2 -> Stage 3 Bootstrap Fixed-Point & E2E Verifier!
# Runs 100% natively on standalone `wasmtime` (`-S p3=y`) + `wasm-tools validate --features all` (zero JS runtime).

set -euo pipefail

if [[ $# -lt 2 ]]; then
  echo "Usage: ./selfhost/bootstrap_verify.sh <stage1.wasm> <workdir>" >&2
  exit 1
fi

STAGE1="$1"
WORKDIR="$2"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
ROWAC_BIN="$REPO_ROOT/bin/rowac"

wasm-tools validate --features all "$STAGE1"

STAGE2="$WORKDIR/stage2.wasm"
STAGE3="$WORKDIR/stage3.wasm"

T1="$(date +%s%3N)"
"$ROWAC_BIN" --wasm "$STAGE1" build "$REPO_ROOT/selfhost/main.rowa" -o "$STAGE2" >/dev/null
wasm-tools validate --features all "$STAGE2"
DT2=$(( $(date +%s%3N) - T1 ))

T2="$(date +%s%3N)"
"$ROWAC_BIN" --wasm "$STAGE2" build "$REPO_ROOT/selfhost/main.rowa" -o "$STAGE3" >/dev/null
wasm-tools validate --features all "$STAGE3"
DT3=$(( $(date +%s%3N) - T2 ))

H1="$(sha256sum "$STAGE1" | cut -d' ' -f1)"
H2="$(sha256sum "$STAGE2" | cut -d' ' -f1)"
H3="$(sha256sum "$STAGE3" | cut -d' ' -f1)"
SZ1="$(stat -c%s "$STAGE1")"
SZ2="$(stat -c%s "$STAGE2")"
SZ3="$(stat -c%s "$STAGE3")"

echo "  stage1.wasm: ${SZ1} B  sha256=${H1}"
echo "  stage2.wasm: ${SZ2} B  sha256=${H2} (${DT2} ms)"
echo "  stage3.wasm: ${SZ3} B  sha256=${H3} (${DT3} ms)"

if ! cmp -s "$STAGE2" "$STAGE3"; then
  echo "✗ Bootstrap fixed-point mismatch: stage2.wasm != stage3.wasm" >&2
  exit 1
fi
echo "✓ Bootstrap fixed point verified: stage2.wasm == stage3.wasm (100% bit-for-bit identical!)"

# Execute E2E programs compiled by `stage2.wasm` on standalone `wasmtime`!
OUT_SC="$("$ROWAC_BIN" --wasm "$STAGE2" run "$REPO_ROOT/examples/showcase.rowa")"
grep -q 'demoRecords() => Hello, Alice! / Hello, Bob! / p=10' <<<"$OUT_SC"
grep -q 'demoEffectsOk() => DONE: Write rowa in Lean 4' <<<"$OUT_SC"
grep -q 'demoEffectsAbort() => ABORTED => forbidden: guest' <<<"$OUT_SC"
grep -q 'demoClosuresAndRec() => 140' <<<"$OUT_SC"
echo "✓ Stage 2 compiled & executed examples/showcase.rowa on standalone Wasmtime"

OUT_EC="$("$ROWAC_BIN" --wasm "$STAGE2" run "$REPO_ROOT/tests/edge_cases.rowa")"
grep -q 'testHigherOrderEffect() => 45' <<<"$OUT_EC"
grep -q 'testMiddlewareForwarding() => 73' <<<"$OUT_EC"
grep -q 'testPolyAbort() => answer=42|E:bad int|E:bad str' <<<"$OUT_EC"
grep -q 'testOpenVariant() => 38' <<<"$OUT_EC"
echo "✓ Stage 2 compiled & executed tests/edge_cases.rowa on standalone Wasmtime"

WEBAPP_WASM="$WORKDIR/webapp_sh.wasm"
"$ROWAC_BIN" --wasm "$STAGE2" build "$REPO_ROOT/examples/webapp/app.rowa" -o "$WEBAPP_WASM" >/dev/null
wasm-tools validate --features all "$WEBAPP_WASM"
OUT_WEB="$("$ROWAC_BIN" --wasm "$STAGE2" run "$REPO_ROOT/examples/webapp/app_test.rowa")"
grep -q 'renderLive() => <ul><li>\[WASM\]</li><li>\[LEAN\]</li><li>\[ROWA\] ★</li></ul>' <<<"$OUT_WEB"
grep -q 'testOfflineMock() => mock:/items/alpha, mock:/items/beta' <<<"$OUT_WEB"
echo "✓ Stage 2 compiled & validated WIT Component examples/webapp/app.rowa + mock E2E"
