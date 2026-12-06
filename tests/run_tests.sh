#!/usr/bin/env bash
set -euo pipefail

ROWA="./bin/rowac"

echo "=== 0. Verify Zero 'sorry' in Mechanized Lean 4 Proof (Rowa/Soundness.lean) ==="
if grep -n '\bsorry\b' Rowa/Soundness.lean; then
  echo "FAIL: found sorry in Rowa/Soundness.lean"; exit 1
fi
echo "✓ Zero 'sorry' in Rowa/Soundness.lean"

echo "=== 1. Showcase E2E ==="
OUT1="$($ROWA run examples/showcase.rowa)"
echo "$OUT1"
grep -q 'demoRecords() => Hello, Alice! / Hello, Bob! / p=10' <<<"$OUT1"
grep -q 'demoEffectsOk() => DONE: Write rowa in Lean 4' <<<"$OUT1"
grep -q 'demoEffectsAbort() => ABORTED => forbidden: guest' <<<"$OUT1"
grep -q 'demoClosuresAndRec() => 140' <<<"$OUT1"

echo "=== 2. Edge Cases E2E ==="
OUT2="$($ROWA run tests/edge_cases.rowa)"
echo "$OUT2"
grep -q 'testHigherOrderEffect() => 45' <<<"$OUT2"
grep -q 'testMiddlewareForwarding() => 73' <<<"$OUT2"
grep -q 'testPolyAbort() => answer=42|E:bad int|E:bad str' <<<"$OUT2"
grep -q 'testOpenVariant() => 38' <<<"$OUT2"

echo "=== 2b. Rich Patterns (Nested, OR, Literal & Record Destructuring) E2E ==="
OUT2B="$($ROWA run tests/rich_patterns.rowa)"
echo "$OUT2B"
grep -q 'testDestructuring() => user:alice#3|user:bob#7|x=10|35' <<<"$OUT2B"
grep -q 'testNestedAndOrPatterns() => 27|30|special-leaf|pair-1-2or3|left-leaf:9' <<<"$OUT2B"
grep -q 'testHandlerNestedMatch() => 125' <<<"$OUT2B"

echo "=== 2c. Official std/ Library (AVL Map/Set, Result, String, Array, Bytes) E2E ==="
OUT2C="$($ROWA run tests/std_lib.rowa)"
echo "$OUT2C"
grep -q 'testAvlMapsAndSets() => 198|19900|apple,banana,pear|10:20,20:40,30:60,40:80,50:100' <<<"$OUT2C"
grep -q 'testStringsArraysAndResult() => alpha/beta/gamma|42:-1|Hi! Wasm' <<<"$OUT2C"

echo "=== 3. Multi-Module + WasmGC Array + Async JSPI Host Effect E2E ==="
$ROWA check examples/webapp/app.rowa
OUT3="$($ROWA run examples/webapp/app.rowa --host examples/webapp/host.mjs)"
echo "$OUT3"
grep -q 'renderLive() => <ul><li>\[WASM\]</li><li>\[LEAN\]</li><li>\[ROWA\] ★</li></ul>' <<<"$OUT3"
grep -q 'testOfflineMock() => mock:/items/alpha, mock:/items/beta' <<<"$OUT3"

echo "=== 4. Negative Type, Effect & Module Soundness Checks ==="
TMPDIR_TEST="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_TEST"' EXIT

# 4a. Missing record field
cat > "$TMPDIR_TEST/bad_rec.rowa" <<'EOF'
fn greet(u) { u.name }
pub fn main() -> String { greet({ age: 20 }) }
EOF
if $ROWA check "$TMPDIR_TEST/bad_rec.rowa" 2>"$TMPDIR_TEST/err1.txt"; then exit 1; fi
grep -q "bad_rec.rowa:2:27: type error: missing record field 'name'" "$TMPDIR_TEST/err1.txt"
grep -q "\^\^\^\^\^\^\^\^\^\^\^\^\^\^\^\^\^\^" "$TMPDIR_TEST/err1.txt"
echo "✓ Caught missing record field with span caret: $(cat "$TMPDIR_TEST/err1.txt")"

# 4b. Non-exhaustive variant match
cat > "$TMPDIR_TEST/bad_var.rowa" <<'EOF'
fn make(b) { if b { Ok(1) } else { Err("no") } }
pub fn main() -> Int { match make(true) { Ok(x) => x } }
EOF
if $ROWA check "$TMPDIR_TEST/bad_var.rowa" 2>"$TMPDIR_TEST/err2.txt"; then exit 1; fi
grep -q "missing variant case 'Err'" "$TMPDIR_TEST/err2.txt"
echo "✓ Caught non-exhaustive match: $(cat "$TMPDIR_TEST/err2.txt")"

# 4c. Unhandled internal effect on exported pub fn
cat > "$TMPDIR_TEST/bad_eff.rowa" <<'EOF'
effect Db { fn get(id: Int) -> Int }
pub fn main() -> Int { Db.get(1) }
EOF
if $ROWA build "$TMPDIR_TEST/bad_eff.rowa" 2>"$TMPDIR_TEST/err3.txt"; then exit 1; fi
grep -q "unhandled effect(s): Db" "$TMPDIR_TEST/err3.txt"
echo "✓ Caught unhandled internal effect leak: $(cat "$TMPDIR_TEST/err3.txt")"

# 4d. Array invariance (prevents TypeScript's covariant array hole!)
cat > "$TMPDIR_TEST/bad_arr_cov.rowa" <<'EOF'
fn readNames(xs: Array<{ name: String }>) -> String { xs[0].name }
pub fn main() -> String { readNames([{ name: "Alice", age: 20 }]) }
EOF
if $ROWA check "$TMPDIR_TEST/bad_arr_cov.rowa" 2>"$TMPDIR_TEST/err4.txt"; then exit 1; fi
grep -q "record field 'age'" "$TMPDIR_TEST/err4.txt"
echo "✓ Caught covariant array unsoundness: $(cat "$TMPDIR_TEST/err4.txt")"

# 4e. Forbidden `extern fn` (forces all host FFI through tracked `extern effect`)
cat > "$TMPDIR_TEST/bad_extern_fn.rowa" <<'EOF'
extern fn sneakFetch(url: String) -> String
pub fn main() -> String { "x" }
EOF
if $ROWA check "$TMPDIR_TEST/bad_extern_fn.rowa" 2>"$TMPDIR_TEST/err5.txt"; then exit 1; fi
grep -q "'extern fn' is forbidden" "$TMPDIR_TEST/err5.txt"
echo "✓ Caught forbidden 'extern fn': $(cat "$TMPDIR_TEST/err5.txt")"

# 4f. FFI type firewall on `extern effect` (blocks raw WasmGC structs crossing JS boundary)
cat > "$TMPDIR_TEST/bad_ffi_ty.rowa" <<'EOF'
extern effect BadHost {
  fn leak(rec: { x: Int }) -> Int
}
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_ffi_ty.rowa" 2>"$TMPDIR_TEST/err6.txt"; then exit 1; fi
grep -q "not FFI-safe" "$TMPDIR_TEST/err6.txt"
echo "✓ Caught non-FFI-safe extern effect type: $(cat "$TMPDIR_TEST/err6.txt")"

# 4g. Branded opaque `Extern<Tag>` mismatch (`Extern<DomNode>` != `Extern<DbConn>`)
cat > "$TMPDIR_TEST/bad_extern_brand.rowa" <<'EOF'
extern effect Host {
  fn openDb() -> Extern<DbConn>
  fn mountDom(el: Extern<DomNode>) -> Unit
}
pub fn main() -> Unit {
  Host.mountDom(Host.openDb())
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_extern_brand.rowa" 2>"$TMPDIR_TEST/err7.txt"; then exit 1; fi
grep -q "opaque Extern<DbConn> cannot unify with Extern<DomNode>" "$TMPDIR_TEST/err7.txt"
echo "✓ Caught opaque Extern<Tag> brand mismatch: $(cat "$TMPDIR_TEST/err7.txt")"

# 4h. `pub effect` missing explicit closed types
cat > "$TMPDIR_TEST/bad_pub_eff.rowa" <<'EOF'
pub effect Leaky { fn op(x) }
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_pub_eff.rowa" 2>"$TMPDIR_TEST/err8.txt"; then exit 1; fi
grep -q "must specify an explicit type" "$TMPDIR_TEST/err8.txt"
echo "✓ Caught unannotated 'pub effect': $(cat "$TMPDIR_TEST/err8.txt")"

# 4i. Circular `import` DAG check
cat > "$TMPDIR_TEST/cyc_a.rowa" <<'EOF'
import "./cyc_b.rowa"
pub fn a() -> Int { 1 }
EOF
cat > "$TMPDIR_TEST/cyc_b.rowa" <<'EOF'
import "./cyc_a.rowa"
pub fn b() -> Int { 2 }
EOF
if $ROWA check "$TMPDIR_TEST/cyc_a.rowa" 2>"$TMPDIR_TEST/err9.txt"; then exit 1; fi
grep -q "circular import detected" "$TMPDIR_TEST/err9.txt"
echo "✓ Caught circular module import: $(cat "$TMPDIR_TEST/err9.txt")"

# 4j. Private function encapsulation across modules
cat > "$TMPDIR_TEST/priv_leak.rowa" <<EOF
import "$(pwd)/examples/webapp/array_lib.rowa"
pub fn main() -> Int { mapLoop([], fn(x) => x, 0, []) }
EOF
if $ROWA check "$TMPDIR_TEST/priv_leak.rowa" 2>"$TMPDIR_TEST/err10.txt"; then exit 1; fi
grep -q "unbound variable 'mapLoop'" "$TMPDIR_TEST/err10.txt"
echo "✓ Caught private module symbol access: $(cat "$TMPDIR_TEST/err10.txt")"

# 4k. Mismatched bound variables in OR-pattern
cat > "$TMPDIR_TEST/bad_or_pat.rowa" <<'EOF'
fn bad(x) -> Int { match x { A(a) | B(b) => 1 } }
pub fn main() -> Int { bad(A(1)) }
EOF
if $ROWA check "$TMPDIR_TEST/bad_or_pat.rowa" 2>"$TMPDIR_TEST/err11.txt"; then exit 1; fi
grep -q "OR-pattern" "$TMPDIR_TEST/err11.txt"
echo "✓ Caught mismatched OR-pattern bindings: $(cat "$TMPDIR_TEST/err11.txt")"

# 4l. Non-exhaustive nested boolean inside enum constructor
cat > "$TMPDIR_TEST/bad_nested_exh.rowa" <<'EOF'
enum Box<a> { MkBox(a), EmptyBox }
pub fn main() -> Int {
  match MkBox(true) {
    MkBox(true) => 1,
    EmptyBox    => 0
  }
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_nested_exh.rowa" 2>"$TMPDIR_TEST/err12.txt"; then exit 1; fi
grep -q "missing enum case 'Box.MkBox'" "$TMPDIR_TEST/err12.txt"
echo "✓ Caught nested non-exhaustive match: $(cat "$TMPDIR_TEST/err12.txt")"

echo "=== 5. Self-Hosting Bootstrap Fixed Point (Seed -> Stage 1 -> Stage 2 -> Stage 3) ==="
$ROWA build selfhost/main.rowa -o "$TMPDIR_TEST/stage1.wasm"
node selfhost/bootstrap_verify.mjs "$TMPDIR_TEST/stage1.wasm" "$TMPDIR_TEST"

# Verify self-hosted compiler rejects unsound programs identically
if node selfhost/rowac.mjs --wasm "$TMPDIR_TEST/stage2.wasm" check "$TMPDIR_TEST/bad_arr_cov.rowa" 2>"$TMPDIR_TEST/sh_err1.txt"; then exit 1; fi
grep -q "record field 'age'" "$TMPDIR_TEST/sh_err1.txt"
echo "✓ Self-hosted compiler caught covariant array unsoundness: $(cat "$TMPDIR_TEST/sh_err1.txt")"

if node selfhost/rowac.mjs --wasm "$TMPDIR_TEST/stage2.wasm" check "$TMPDIR_TEST/bad_ffi_ty.rowa" 2>"$TMPDIR_TEST/sh_err2.txt"; then exit 1; fi
grep -q "not FFI-safe" "$TMPDIR_TEST/sh_err2.txt"
echo "✓ Self-hosted compiler caught non-FFI-safe extern effect: $(cat "$TMPDIR_TEST/sh_err2.txt")"

echo "=== ALL SOUNDNESS, SELF-HOSTING BOOTSTRAP & E2E TESTS PASSED ==="
