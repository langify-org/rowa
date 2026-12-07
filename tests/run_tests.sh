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
grep -q 'testTuplesAndPatternGuards() => rowa:99:ok#42|origin,diag:7,big:12,neg-x,other:25' <<<"$OUT2B"

echo "=== 2c. Official std/ Library (AVL Map/Set, Result, String, Array, Bytes) E2E ==="
OUT2C="$($ROWA run tests/std_lib.rowa)"
echo "$OUT2C"
grep -q 'testAvlMapsAndSets() => 198|19900|apple,banana,pear|10:20,20:40,30:60,40:80,50:100' <<<"$OUT2C"
grep -q 'testStringsArraysAndResult() => alpha/beta/gamma|42:-1|Hi! Wasm' <<<"$OUT2C"

echo "=== 2d. Scoped-Effect let mut & while / break / continue E2E ==="
OUT2D="$($ROWA run tests/local_mut_loops.rowa)"
echo "$OUT2D"
grep -q 'testWhileBreakContinue() => 49:15|332' <<<"$OUT2D"
grep -q 'testScopedMutInClosures() => 45#9|105:10,25' <<<"$OUT2D"
grep -q 'testRunStRegions() => 35:230' <<<"$OUT2D"

echo "=== 2e. Rust-Style Traits, Impls, Dot Method Chains & Unified Map/Set E2E ==="
OUT2E="$($ROWA run tests/traits_and_methods.rowa)"
echo "$OUT2E"
grep -q 'testMethodChainsAndTraits() => HIGH#2/HIGH#4/HIGH#9|315|\[L(1), L(5), H(2), H(4), H(9)\]|SomeVal(\[1, 2\])~OkVal(true)|H(9)|rowa=42' <<<"$OUT2E"
grep -q 'testUnifiedMapAndSet() => Map{L(2): "readme", H(1): "lint", H(3): "deploy"}|read:missing|Set{"gc", "rowa", "wasm"}|Set{10, 20, 30}' <<<"$OUT2E"

echo "=== 2f. 64-Bit Primitives (Int64 & IEEE-754 Float) E2E ==="
OUT2F="$($ROWA run tests/primitives_num.rowa)"
echo "$OUT2F"
grep -q 'testInt64OpsAndTraits() => 9246913578000|-9223372036854775808|1099511628031|9246913579000|\[-9223372036854775808, 42, 9223372036854775807\]' <<<"$OUT2F"
grep -q 'testFloatOpsAndTraits() => 5.0|19.625|10.25|-3:3|20.0|\[-1.25, 0.0, 0.0025, 3.5, 42.0\]|true,Infinity' <<<"$OUT2F"
grep -q 'testDirectInt64() => 7000000000042L' <<<"$OUT2F"
grep -q 'testDirectFloat() => 6.25' <<<"$OUT2F"

echo "=== 2g. Official std/json RFC 8259 Parser & Serializer E2E ==="
OUT2G="$($ROWA run tests/json_test.rowa)"
echo "$OUT2G"
grep -q 'testJsonParseQueryAndRoundtrip() => rowa#3|3.1425|true,true|effects|18|true' <<<"$OUT2G"
grep -q 'testParameterizedFailEffect() => SomeVal(42)|NoneVal|OkVal("localhost:8080")|ErrVal(BadPort(99999))|ErrVal(MissingHost)' <<<"$OUT2G"
grep -q 'testJsonStrictErrors() => \["ERR", "ERR", "ERR", "ERR", "ERR"\]' <<<"$OUT2G"

echo "=== 2h. General Non-Tail-Resumptive & Multi-Shot Deep Effect Handlers E2E ==="
OUT2H="$($ROWA run tests/deep_effects.rowa)"
echo "$OUT2H"
grep -q 'testGeneratorLoop() => \[10, 30, 50\]' <<<"$OUT2H"
grep -q 'testNonTailWrap() => 709' <<<"$OUT2H"
grep -q 'testPythagoreanMultiShot() => true' <<<"$OUT2H"
grep -q 'testNestedDeepAndFail() => \[11, 12, 21, 22\] | ErrVal("boom")' <<<"$OUT2H"
grep -q 'testFirstClassCont() => 92' <<<"$OUT2H"
grep -q 'testWasmtimeDeepEffects() => 42' <<<"$OUT2H"

echo "=== 2i. Pure Rowa WIT Frontend & WASI 0.3 World/Interface/Resource E2E ==="
OUT2I="$($ROWA run tests/wit_frontend.rowa)"
echo "$OUT2I"
grep -q 'testWitDisjointErrorEnums() => fs:no-entry|cli:io,fs:io|cli:pipe' <<<"$OUT2I"
grep -q 'testWitHttpAndClocksMock() => https-post:57' <<<"$OUT2I"
grep -q 'testWitResourceAndAsyncMock() => create(main-bucket);get(alpha);put(alpha:rowac-p3=42);drop|OkVal(42)' <<<"$OUT2I"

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
grep -q "opaque Extern<DomNode> cannot unify with Extern<DbConn>" "$TMPDIR_TEST/err7.txt"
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
import { b } from "./cyc_b.rowa"
pub fn a() -> Int { b() }
EOF
cat > "$TMPDIR_TEST/cyc_b.rowa" <<'EOF'
import { a } from "./cyc_a.rowa"
pub fn b() -> Int { a() }
EOF
if $ROWA check "$TMPDIR_TEST/cyc_a.rowa" 2>"$TMPDIR_TEST/err9.txt"; then exit 1; fi
grep -q "circular import detected" "$TMPDIR_TEST/err9.txt"
echo "✓ Caught circular module import: $(cat "$TMPDIR_TEST/err9.txt")"

# 4j. Private function encapsulation across modules
cat > "$TMPDIR_TEST/priv_leak.rowa" <<EOF
import { arrayMap } from "$(pwd)/examples/webapp/array_lib.rowa"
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

# 4m. Escaping `let mut` closure rejected by scoped-effect skolem check!
cat > "$TMPDIR_TEST/bad_mut_escape.rowa" <<'EOF'
fn makeCounter() {
  let mut n = 0
  fn() => { n = n + 1; n }
}
pub fn main() -> Int { makeCounter()() }
EOF
if $ROWA check "$TMPDIR_TEST/bad_mut_escape.rowa" 2>"$TMPDIR_TEST/err13.txt"; then exit 1; fi
grep -q "local mutable variable 'n' cannot escape its lexical scope" "$TMPDIR_TEST/err13.txt"
echo "✓ Caught escaping 'let mut' closure: $(cat "$TMPDIR_TEST/err13.txt")"

# 4n. Leaking `let mut` closure via outer `Ref` rejected!
cat > "$TMPDIR_TEST/bad_mut_ref_leak.rowa" <<'EOF'
pub fn main() -> Int {
  runSt(fn() => {
    let slot = refNew(fn() => 0)
    let _ = {
      let mut secret = 10
      refSet(slot, fn() => { secret = secret + 1; secret })
    }
    refGet(slot)()
  })
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_mut_ref_leak.rowa" 2>"$TMPDIR_TEST/err14.txt"; then exit 1; fi
grep -q "local mutable variable 'secret' cannot escape its lexical scope" "$TMPDIR_TEST/err14.txt"
echo "✓ Caught 'let mut' leak via outer Ref: $(cat "$TMPDIR_TEST/err14.txt")"

# 4o. Passing `let mut` mutating closure to `/ {}` pure consumer rejected!
cat > "$TMPDIR_TEST/bad_mut_pure_cb.rowa" <<'EOF'
fn demandPure(f: () -> Int / {}) -> Int { f() }
pub fn main() -> Int {
  let mut x = 0
  demandPure(fn() => { x = x + 1; x })
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_mut_pure_cb.rowa" 2>"$TMPDIR_TEST/err15.txt"; then exit 1; fi
grep -q "Local(x)" "$TMPDIR_TEST/err15.txt"
echo "✓ Caught stateful closure passed to pure '/ {}' callback: $(cat "$TMPDIR_TEST/err15.txt")"

# 4p. `break` across closure boundary inside `while` rejected!
cat > "$TMPDIR_TEST/bad_break_lam.rowa" <<'EOF'
pub fn main() -> Unit {
  while true {
    let _ = fn() => { break }
    break
  }
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_break_lam.rowa" 2>"$TMPDIR_TEST/err16.txt"; then exit 1; fi
grep -q "'break' can only be used inside a 'while' loop" "$TMPDIR_TEST/err16.txt"
echo "✓ Caught 'break' across lambda boundary: $(cat "$TMPDIR_TEST/err16.txt")"

# 4q. Missing trait implementation rejected with call-site span caret!
cat > "$TMPDIR_TEST/bad_missing_trait.rowa" <<'EOF'
import { Show } from "std/traits"
enum Opaque { MkOpaque }
pub fn main() -> String { MkOpaque.show() }
EOF
if $ROWA check "$TMPDIR_TEST/bad_missing_trait.rowa" 2>"$TMPDIR_TEST/err17.txt"; then exit 1; fi
grep -q "type 'Opaque' does not implement trait 'Show'" "$TMPDIR_TEST/err17.txt"
echo "✓ Caught missing trait implementation: $(cat "$TMPDIR_TEST/err17.txt")"

# 4r. Duplicate conflicting trait impl rejected by coherence check!
cat > "$TMPDIR_TEST/bad_dup_impl.rowa" <<'EOF'
import { Show } from "std/traits"
enum Color { Red }
impl Show for Color { fn show(self) -> String { "r1" } }
impl Show for Color { fn show(self) -> String { "r2" } }
pub fn main() -> String { Red.show() }
EOF
if $ROWA check "$TMPDIR_TEST/bad_dup_impl.rowa" 2>"$TMPDIR_TEST/err18.txt"; then exit 1; fi
grep -q "duplicate impl of trait 'Show' for type 'Color'" "$TMPDIR_TEST/err18.txt"
echo "✓ Caught duplicate conflicting trait impl: $(cat "$TMPDIR_TEST/err18.txt")"

# 4s. Undeclared trait bound inside generic `impl` rejected!
cat > "$TMPDIR_TEST/bad_impl_bound.rowa" <<'EOF'
import { Show } from "std/traits"
enum Wrap<a> { MkWrap(a) }
impl<a> Show for Wrap<a> {
  fn show(self) -> String {
    match self { MkWrap(x) => x.show() }
  }
}
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_impl_bound.rowa" 2>"$TMPDIR_TEST/err19.txt"; then exit 1; fi
grep -q "impl of 'Show' for 'Wrap' requires bound 'Show' in impl header" "$TMPDIR_TEST/err19.txt"
echo "✓ Caught missing bound on generic impl header: $(cat "$TMPDIR_TEST/err19.txt")"

# 4t. Unhandled heap `St` effect on exported `pub fn` without `runSt` rejected!
cat > "$TMPDIR_TEST/bad_unhandled_st.rowa" <<'EOF'
pub fn main() -> Int {
  let r = refNew(41)
  refSet(r, refGet(r) + 1)
  refGet(r)
}
EOF
if $ROWA build "$TMPDIR_TEST/bad_unhandled_st.rowa" 2>"$TMPDIR_TEST/err20.txt"; then exit 1; fi
grep -q "unhandled state effect 'St'" "$TMPDIR_TEST/err20.txt"
echo "✓ Caught unhandled 'St' state effect on pub fn: $(cat "$TMPDIR_TEST/err20.txt")"

# 4u. Escaping `Ref<h, T>` out of `runSt` rejected by Rank-2 region skolem check!
cat > "$TMPDIR_TEST/bad_ref_escape.rowa" <<'EOF'
pub fn main() -> Int {
  let leaked = runSt(fn() => refNew(42))
  runSt(fn() => refGet(leaked))
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_ref_escape.rowa" 2>"$TMPDIR_TEST/err21.txt"; then exit 1; fi
grep -q "stateful 'Ref' or 'St' closure cannot escape 'runSt' scope" "$TMPDIR_TEST/err21.txt"
echo "✓ Caught escaping Ref<h, T> from runSt: $(cat "$TMPDIR_TEST/err21.txt")"

# 4v. Escaping stateful closure capturing `Ref<h, T>` out of `runSt` rejected!
cat > "$TMPDIR_TEST/bad_st_clos_escape.rowa" <<'EOF'
pub fn main() -> Int {
  let bump = runSt(fn() => {
    let r = refNew(0)
    fn() => { refSet(r, refGet(r) + 1); refGet(r) }
  })
  runSt(fn() => bump())
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_st_clos_escape.rowa" 2>"$TMPDIR_TEST/err22.txt"; then exit 1; fi
grep -q "stateful 'Ref' or 'St' closure cannot escape 'runSt' scope" "$TMPDIR_TEST/err22.txt"
echo "✓ Caught escaping St<h> closure from runSt: $(cat "$TMPDIR_TEST/err22.txt")"

# 4w. Implicit `Int` vs `Int64` mixing rejected without explicit conversion!
cat > "$TMPDIR_TEST/bad_int_int64_mix.rowa" <<'EOF'
pub fn main() -> Int64 { 10L + 5 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_int_int64_mix.rowa" 2>"$TMPDIR_TEST/err23.txt"; then exit 1; fi
grep -q "cannot unify Int with Int64" "$TMPDIR_TEST/err23.txt"
echo "✓ Caught implicit Int/Int64 mixing: $(cat "$TMPDIR_TEST/err23.txt")"

# 4x. Bitwise/integer modulo operator on `Float` rejected!
cat > "$TMPDIR_TEST/bad_float_mod.rowa" <<'EOF'
pub fn main() -> Float { 3.5 % 1.2 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_float_mod.rowa" 2>"$TMPDIR_TEST/err24.txt"; then exit 1; fi
grep -q "integer/bitwise operator is not supported on Float" "$TMPDIR_TEST/err24.txt"
echo "✓ Caught invalid modulo on Float: $(cat "$TMPDIR_TEST/err24.txt")"

# 4y. Parameterized effect type mismatch (`Fail<Int>` vs `Fail<String>`) rejected!
cat > "$TMPDIR_TEST/bad_fail_ty_mismatch.rowa" <<'EOF'
import { Fail } from "std/option"
import { Result, tryResult } from "std/result"
pub fn main() -> Result<Int, String> {
  tryResult(fn() => {
    let _ = Fail.fail("boom")
    Fail.fail(404)
  })
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_fail_ty_mismatch.rowa" 2>"$TMPDIR_TEST/err25.txt"; then exit 1; fi
grep -q "cannot unify String with Int" "$TMPDIR_TEST/err25.txt"
echo "✓ Caught parameterized Fail<e> type mismatch: $(cat "$TMPDIR_TEST/err25.txt")"

# 4z. Guarded match arm without unguarded catch-all rejected by Maranget exhaustiveness!
cat > "$TMPDIR_TEST/bad_guard_exh.rowa" <<'EOF'
pub fn main() -> Int {
  let x = true
  match x {
    true if 1 > 2 => 10,
    false         => 0
  }
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_guard_exh.rowa" 2>"$TMPDIR_TEST/err26.txt"; then exit 1; fi
grep -q "missing boolean case 'true'" "$TMPDIR_TEST/err26.txt"
echo "✓ Caught non-exhaustive guarded match: $(cat "$TMPDIR_TEST/err26.txt")"

# 4za. Operation-polymorphic type variable inside constructed type rejected (must parameterize effect)!
cat > "$TMPDIR_TEST/bad_op_poly.rowa" <<'EOF'
effect BadChoose {
  fn pick(xs: Array<a>) -> a
}
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_op_poly.rowa" 2>"$TMPDIR_TEST/err27.txt"; then exit 1; fi
grep -q "parameterize 'effect BadChoose<...>'" "$TMPDIR_TEST/err27.txt"
echo "✓ Caught non-bare operation-polymorphic type variable: $(cat "$TMPDIR_TEST/err27.txt")"

# 4zb. First-class reified continuation preserves outer effect row (cannot masquerade as pure '/ {}')!
cat > "$TMPDIR_TEST/bad_reify_eff.rowa" <<'EOF'
effect Log { fn emit(x: Int) -> Unit }
effect Pause { fn pause() -> Int }
fn demandPure(f: (Int) -> Int / {}) -> Int { f(1) }
pub fn main() -> Int {
  let _ = handle {
    let k = handle {
      let v = Pause.pause()
      Log.emit(v)
      fn(_) => v
    } with {
      Pause.pause() => fn(x) => resume(x)(0)
    }
    demandPure(k)
  } with {
    Log.emit(_) => resume(())
  }
  0
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_reify_eff.rowa" 2>"$TMPDIR_TEST/err28.txt"; then exit 1; fi
grep -q "unexpected effect 'Log'" "$TMPDIR_TEST/err28.txt"
echo "✓ Caught reified continuation hiding outer effect row: $(cat "$TMPDIR_TEST/err28.txt")"

# 4zc. Wildcard / namespace imports forbidden (Law 5 of PHILOSOPHY.md)!
cat > "$TMPDIR_TEST/bad_wildcard_import.rowa" <<'EOF'
import "std/option"
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_wildcard_import.rowa" 2>"$TMPDIR_TEST/err29.txt"; then exit 1; fi
grep -q "wildcard and namespace imports are forbidden" "$TMPDIR_TEST/err29.txt"
echo "✓ Caught forbidden wildcard import: $(cat "$TMPDIR_TEST/err29.txt")"

# 4zd. Component world missing required exported interface `pub impl` rejected (Law 6 of PHILOSOPHY.md)!
cat > "$TMPDIR_TEST/bad_world_missing_impl.rowa" <<EOF
world "$(pwd)/tests/wit_demo.wit"
pub fn helper() -> Int { 1 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_world_missing_impl.rowa" 2>"$TMPDIR_TEST/err30.txt"; then exit 1; fi
grep -q "requires 'pub impl Worker'" "$TMPDIR_TEST/err30.txt"
echo "✓ Caught component world missing exported interface impl: $(cat "$TMPDIR_TEST/err30.txt")"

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

echo "=== 6. Standalone Non-JS Native Wasmtime Execution (Zero V8 / Zero JS Runtime!) ==="
if command -v wasmtime >/dev/null 2>&1; then
  $ROWA build examples/showcase.rowa -o "$TMPDIR_TEST/wt_showcase.wasm"
  $ROWA build tests/edge_cases.rowa -o "$TMPDIR_TEST/wt_edge.wasm"
  $ROWA build tests/primitives_num.rowa -o "$TMPDIR_TEST/wt_num.wasm"
  $ROWA build tests/json_test.rowa -o "$TMPDIR_TEST/wt_json.wasm"
  $ROWA build tests/deep_effects.rowa -o "$TMPDIR_TEST/wt_deep.wasm"

  WT_FLAGS="-W gc=y,function-references=y,tail-call=y,exceptions=y"
  WT1="$(wasmtime run $WT_FLAGS --invoke demoClosuresAndRec "$TMPDIR_TEST/wt_showcase.wasm" 2>/dev/null)"
  WT2="$(wasmtime run $WT_FLAGS --invoke testHigherOrderEffect "$TMPDIR_TEST/wt_edge.wasm" 2>/dev/null)"
  WT3="$(wasmtime run $WT_FLAGS --invoke testDirectInt64 "$TMPDIR_TEST/wt_num.wasm" 2>/dev/null)"
  WT4="$(wasmtime run $WT_FLAGS --invoke testDirectFloat "$TMPDIR_TEST/wt_num.wasm" 2>/dev/null)"
  WT5="$(wasmtime run $WT_FLAGS --invoke testWasmtimeNativeChecksum "$TMPDIR_TEST/wt_json.wasm" 2>/dev/null)"
  WT6="$(wasmtime run $WT_FLAGS --invoke testWasmtimeDeepEffects "$TMPDIR_TEST/wt_deep.wasm" 2>/dev/null)"

  [ "$WT1" = "140" ] || { echo "FAIL: wasmtime demoClosuresAndRec => $WT1"; exit 1; }
  [ "$WT2" = "45" ] || { echo "FAIL: wasmtime testHigherOrderEffect => $WT2"; exit 1; }
  [ "$WT3" = "7000000000042" ] || { echo "FAIL: wasmtime testDirectInt64 => $WT3"; exit 1; }
  [ "$WT4" = "6.25" ] || { echo "FAIL: wasmtime testDirectFloat => $WT4"; exit 1; }
  [ "$WT5" = "164" ] || { echo "FAIL: wasmtime testWasmtimeNativeChecksum => $WT5"; exit 1; }
  [ "$WT6" = "42" ] || { echo "FAIL: wasmtime testWasmtimeDeepEffects => $WT6"; exit 1; }
  echo "✓ Wasmtime ($(wasmtime --version)) executed Rowa Pure Core Wasm 3.0 binaries natively: $WT1 | $WT2 | $WT3 | $WT4 | $WT5 | $WT6"

  echo "=== 6b. WASI 0.3 ('@0.3.0') Component Model + Async Canonical ABI Native Execution ==="
  $ROWA build tests/wasi_p3_cli.rowa -o "$TMPDIR_TEST/wasi_p3_cli.wasm"
  wasm-tools validate --features all "$TMPDIR_TEST/wasi_p3_cli.wasm"
  WT_P3="$(wasmtime run -S p3=y -W component-model-async=y,gc=y,function-references=y,tail-call=y,exceptions=y --dir=. --dir="$TMPDIR_TEST" --env ROWA_P3_TAG=pure-wit "$TMPDIR_TEST/wasi_p3_cli.wasm" alpha "$TMPDIR_TEST/p3_fs.txt")"
  echo "$WT_P3"
  grep -q 'FS=wasi03-fs:alpha:42' <<<"$WT_P3"
  grep -q 'TAG=pure-wit|SUM=42|CLOCK=monotonic|RND=ok' <<<"$WT_P3"
  echo "✓ Wasmtime P3 executed Rowa WASI 0.3 Component (Stream, Future, Async Clocks, Async FS, CLI) natively!"
else
  echo "SKIP: wasmtime not in PATH (run inside 'nix develop')"
fi

echo "=== 7. Built-in './bin/rowac test' Test Runner E2E ==="
TEST_OUT="$($ROWA test tests)"
echo "$TEST_OUT"
grep -q "0 failed across 9 file(s)" <<<"$TEST_OUT"

cat > "$TMPDIR_TEST/failing_spec.rowa" <<'EOF'
pub fn testPass() -> Bool { 2 + 2 == 4 }
pub fn testBroken() -> Bool { 1 == 2 }
EOF
if $ROWA test "$TMPDIR_TEST/failing_spec.rowa" >"$TMPDIR_TEST/fail_test.txt" 2>&1; then exit 1; fi
grep -q "testBroken — returned false" "$TMPDIR_TEST/fail_test.txt"
grep -q "1 passed, 1 failed" "$TMPDIR_TEST/fail_test.txt"
echo "✓ './bin/rowac test' accurately detected failing Bool assertion"

echo "=== 8. Self-Hosted Language Server ('./bin/rowac lsp') Stdio JSON-RPC 2.0 E2E ==="
node tests/lsp_e2e.mjs

echo "=== ALL SOUNDNESS, SELF-HOSTING BOOTSTRAP, WASMTIME, LSP & E2E TESTS PASSED ==="
