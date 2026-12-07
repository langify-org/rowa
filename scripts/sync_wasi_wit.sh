#!/usr/bin/env bash
# scripts/sync_wasi_wit.sh — Vendor exact WASI 0.3 (@0.3.0) WIT definitions matching our Nix-pinned Wasmtime!
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT_DIR="$REPO_ROOT/wit/deps"

if [ -z "${WASM_TIME_SRC:-}" ]; then
  WASM_TIME_SRC="$(nix build --no-link --print-out-paths --impure --expr "(builtins.getFlake (toString $REPO_ROOT)).inputs.nixpkgs.legacyPackages.$(uname -m)-$(uname -s | tr '[:upper:]' '[:lower:]').wasmtime.src")"
fi

mkdir -p "$OUT_DIR"
cp -f "$WASM_TIME_SRC/crates/wasi/src/p3/wit/deps/"*.wit "$OUT_DIR/"
cp -f "$WASM_TIME_SRC/crates/wasi-http/src/p3/wit/deps/http.wit" "$OUT_DIR/"
chmod 644 "$OUT_DIR/"*.wit

echo "✓ Synced WASI 0.3 WIT definitions into $OUT_DIR:"
ls -1 "$OUT_DIR"
