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

echo "=== 1b. Effect Patterns & Model Checker E2E ==="
OUT1B="$($ROWA run examples/effect_patterns.rowa)"
echo "$OUT1B"
grep -q 'demoOpenErrorUnion() => 404 #0 / 400 age / 403' <<<"$OUT1B"
grep -q 'demoModelChecker() => 6 schedules, finals=\[2, 1, 1, 1, 1, 2\], lost-update in 4' <<<"$OUT1B"
grep -q 'demoFaultWorlds() => 9 worlds, half-applied=2' <<<"$OUT1B"
grep -q 'demoCacheAndReplay() => <a><b><a><a> hits=2 | same=true' <<<"$OUT1B"
grep -q 'demoDryRunAndCompose() => + db-v2, + cache, - #7 | 200:hi shin@/x \[tagged\] | 401' <<<"$OUT1B"
grep -q 'demoBayes() => 3807' <<<"$OUT1B"

echo "=== 2. Edge Cases E2E ==="
OUT2="$($ROWA run tests/unit/edge_cases.rowa)"
echo "$OUT2"
grep -q 'testHigherOrderEffect() => 45' <<<"$OUT2"
grep -q 'testMiddlewareForwarding() => 73' <<<"$OUT2"
grep -q 'testPolyAbort() => answer=42|E:bad int|E:bad str' <<<"$OUT2"
grep -q 'testOpenVariant() => 38' <<<"$OUT2"

echo "=== 2b. Rich Patterns (Nested, OR, Literal & Record Destructuring) E2E ==="
OUT2B="$($ROWA run tests/unit/rich_patterns.rowa)"
echo "$OUT2B"
grep -q 'testDestructuring() => user:alice#3|user:bob#7|x=10|35' <<<"$OUT2B"
grep -q 'testNestedAndOrPatterns() => 27|30|special-leaf|pair-1-2or3|left-leaf:9' <<<"$OUT2B"
grep -q 'testHandlerNestedMatch() => 125' <<<"$OUT2B"
grep -q 'testTuplesAndPatternGuards() => rowa:99:ok#42|origin,diag:7,big:12,neg-x,other:25' <<<"$OUT2B"

echo "=== 2c. Official std/ Library (AVL Map/Set, Result, String, Array, Bytes) E2E ==="
OUT2C="$($ROWA run tests/unit/std_lib.rowa)"
echo "$OUT2C"
grep -q 'testAvlMapsAndSets() => 198|19900|apple,banana,pear|10:20,20:40,30:60,40:80,50:100' <<<"$OUT2C"
grep -q 'testStringsArraysAndResult() => alpha/beta/gamma|42:-1|Hi! Wasm' <<<"$OUT2C"

echo "=== 2d. Scoped-Effect let mut, Coinductive Loop Combinators & Template Strings E2E ==="
OUT2D="$($ROWA run tests/unit/local_mut_loops.rowa)"
echo "$OUT2D"
grep -q 'testLoopCombinatorsAndBreak() => 49:15|332' <<<"$OUT2D"
grep -q 'testScopedMutInClosures() => 45#9|105:10,25' <<<"$OUT2D"
grep -q 'testRunStRegions() => 35:230' <<<"$OUT2D"
grep -q 'testBreakEffectAndTemplates() => v=5,hit=1:-7,r=14..16,inner=\[Ok("ok")\]' <<<"$OUT2D"
grep -q 'testUserDefinedCombinatorInlining() => 45:15|127:12|55:15' <<<"$OUT2D"

echo "=== 2e. Rust-Style Traits, Impls, Dot Method Chains & Unified Map/Set E2E ==="
OUT2E="$($ROWA run tests/unit/traits_and_methods.rowa)"
echo "$OUT2E"
grep -q 'testMethodChainsAndTraits() => HIGH#2/HIGH#4/HIGH#9|315|\[L(1), L(5), H(2), H(4), H(9)\]|Some(\[1, 2\])~Ok(true)|H(9)|rowa=42' <<<"$OUT2E"
grep -q 'testUnifiedMapAndSet() => Map{L(2): "readme", H(1): "lint", H(3): "deploy"}|read:missing|Set{"gc", "rowa", "wasm"}|Set{10, 20, 30}' <<<"$OUT2E"
grep -q 'testOperatorEqAndOrd() => true' <<<"$OUT2E"
grep -q 'testStructuralRowTraitsBool() => true' <<<"$OUT2E"

echo "=== 2f. 64-Bit Primitives (Int64 & IEEE-754 Float) E2E ==="
OUT2F="$($ROWA run tests/unit/primitives_num.rowa)"
echo "$OUT2F"
grep -q 'testInt64OpsAndTraits() => 9246913578000|-9223372036854775808|1099511628031|9246913579000|\[-9223372036854775808, 42, 9223372036854775807\]' <<<"$OUT2F"
grep -q 'testFloatOpsAndTraits() => 5.0|19.625|10.25|-3:3|20.0|\[-1.25, 0.0, 0.0025, 3.5, 42.0\]|true,Infinity' <<<"$OUT2F"
grep -q 'testDirectInt64() => 7000000000042L' <<<"$OUT2F"
grep -q 'testDirectFloat() => 6.25' <<<"$OUT2F"
grep -q 'testMinIntFormattingBool() => true' <<<"$OUT2F"

echo "=== 2g. Official std/json RFC 8259 Parser & Serializer E2E ==="
OUT2G="$($ROWA run tests/unit/json.rowa)"
echo "$OUT2G"
grep -q 'testJsonParseQueryAndRoundtrip() => rowa#3|3.1425|true,true|effects|18|true' <<<"$OUT2G"
grep -q 'testParameterizedFailEffect() => Some(42)|None|Ok("localhost:8080")|Err(BadPort(99999))|Err(MissingHost)' <<<"$OUT2G"
grep -q 'testJsonStrictErrors() => \["ERR", "ERR", "ERR", "ERR", "ERR"\]' <<<"$OUT2G"

echo "=== 2h. General Non-Tail-Resumptive & Multi-Shot Deep Effect Handlers E2E ==="
OUT2H="$($ROWA run tests/unit/deep_effects.rowa)"
echo "$OUT2H"
grep -q 'testGeneratorLoop() => \[10, 30, 50\]' <<<"$OUT2H"
grep -q 'testNonTailWrap() => 709' <<<"$OUT2H"
grep -q 'testPythagoreanMultiShot() => true' <<<"$OUT2H"
grep -q 'testNestedDeepAndFail() => \[11, 12, 21, 22\] | Err("boom")' <<<"$OUT2H"
grep -q 'testFirstClassCont() => 92' <<<"$OUT2H"
grep -q 'testWasmtimeDeepEffects() => 42' <<<"$OUT2H"
grep -q 'testScopedMutMultiShotBool() => true' <<<"$OUT2H"

echo "=== 2i. Pure Rowa WIT Frontend & WASI 0.3 World/Interface/Resource E2E ==="
OUT2I="$($ROWA run tests/unit/wit_frontend.rowa)"
echo "$OUT2I"
grep -q 'testWitDisjointErrorEnums() => fs:no-entry|cli:io,fs:io|cli:pipe' <<<"$OUT2I"
grep -q 'testWitHttpAndClocksMock() => https-post:57' <<<"$OUT2I"
grep -q 'testWitResourceAndAsyncMock() => create(main-bucket);get(alpha);put(alpha:rowac-p3=42);drop|Ok(42)' <<<"$OUT2I"

echo "=== 2j. Function-Color-Free Structured Concurrency (asyncScope, Task<h, a>, std/async) E2E ==="
OUT2J="$($ROWA run tests/unit/async_concur.rowa)"
echo "$OUT2J"
grep -q 'testStructuredScopeAndCombinators() => 144|123|rowa=42|42|\[1, 4, 9, 16\]|a,b,c|77|L:99' <<<"$OUT2J"
grep -q 'testMockedWasiClockInParMap() => \[10, 35, 40\]|done:10;done:25;done:5' <<<"$OUT2J"
grep -q 'testAsyncConcurBool() => true' <<<"$OUT2J"

echo "=== 2k. Pure Zero-Host WASI 0.3 HTTP Router & std/http Mock E2E ==="
OUT2K="$($ROWA run tests/unit/http.rowa)"
echo "$OUT2K"
grep -q 'testHttpHelpersAndRouterMock() => /api/items?limit=10&sort=asc|POST|200:ok:rowa-wasi03|{"service":"rowa-http","wasi":"0.3.0","query":"mode=fast","tag":"edge-1","ok":true}|{"method":"POST","len":8,"echo":"hello-p3"}|{"cubes":\[8,27,64\]}|404' <<<"$OUT2K"
grep -q 'testHttpRouterBool() => true' <<<"$OUT2K"

echo "=== 3. Multi-Module WIT Component + Resource Handle + Async Mock E2E ==="
TMP_WEBAPP_WASM="$(mktemp "${TMPDIR:-/tmp}/rowa-webapp-XXXXXX.wasm")"
$ROWA build examples/webapp/app.rowa -o "$TMP_WEBAPP_WASM"
wasm-tools validate --features all "$TMP_WEBAPP_WASM"
rm -f "$TMP_WEBAPP_WASM"
OUT3="$($ROWA run examples/webapp/app_test.rowa)"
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

# 4e. Forbidden `extern fn` (Law 2 of PHILOSOPHY.md)
cat > "$TMPDIR_TEST/bad_extern_fn.rowa" <<'EOF'
extern fn sneakFetch(url: String) -> String
pub fn main() -> String { "x" }
EOF
if $ROWA check "$TMPDIR_TEST/bad_extern_fn.rowa" 2>"$TMPDIR_TEST/err5.txt"; then exit 1; fi
grep -q "'extern fn' is forbidden" "$TMPDIR_TEST/err5.txt"
echo "✓ Caught forbidden 'extern fn': $(cat "$TMPDIR_TEST/err5.txt")"

# 4f. Abolished `extern effect` (Law 2 of PHILOSOPHY.md — all host boundaries must use WIT)
cat > "$TMPDIR_TEST/bad_extern_eff.rowa" <<'EOF'
extern effect BadHost {
  fn leak(x: Int) -> Int
}
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_extern_eff.rowa" 2>"$TMPDIR_TEST/err6.txt"; then exit 1; fi
grep -q "'extern effect' has been abolished" "$TMPDIR_TEST/err6.txt"
echo "✓ Caught abolished 'extern effect': $(cat "$TMPDIR_TEST/err6.txt")"

# 4g. Abolished `Extern<Tag>` & WIT world capability firewall (Laws 2 & 6 of PHILOSOPHY.md)
cat > "$TMPDIR_TEST/bad_extern_ty.rowa" <<'EOF'
pub fn bad(x: Extern<DomNode>) -> Unit { () }
EOF
if $ROWA check "$TMPDIR_TEST/bad_extern_ty.rowa" 2>"$TMPDIR_TEST/err7.txt"; then exit 1; fi
grep -q "'Extern<Tag>' has been abolished" "$TMPDIR_TEST/err7.txt"
echo "✓ Caught abolished 'Extern<Tag>': $(cat "$TMPDIR_TEST/err7.txt")"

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

# 4p. `breakWith` across `spawn` fiber boundary rejected by static `SpawnSafe` linearity check!
cat > "$TMPDIR_TEST/bad_break_spawn.rowa" <<'EOF'
import { withBreak, breakWith } from "std"
pub fn main() -> Int {
  withBreak(fn() => {
    asyncScope(fn(s) => {
      let t = s.spawn(fn() => breakWith(42))
      t.await()
    })
  })
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_break_spawn.rowa" 2>"$TMPDIR_TEST/err16.txt"; then exit 1; fi
grep -q "Break" "$TMPDIR_TEST/err16.txt"
echo "✓ Caught 'breakWith' across 'spawn' fiber boundary: $(cat "$TMPDIR_TEST/err16.txt")"

# 4p2. Module-wide wildcard `import { .. }` rejected (constructor bulk import must be scoped to an enum)!
cat > "$TMPDIR_TEST/bad_wildcard_imp.rowa" <<'EOF'
import { .. } from "std"
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_wildcard_imp.rowa" 2>"$TMPDIR_TEST/err16b.txt"; then exit 1; fi
grep -q "scope constructor imports to an enum" "$TMPDIR_TEST/err16b.txt"
echo "✓ Caught module-wide wildcard import: $(cat "$TMPDIR_TEST/err16b.txt")"

# 4p3. Template string `${expr}` on type without `Display` rejected with trait diagnostic!
cat > "$TMPDIR_TEST/bad_tmpl_display.rowa" <<'EOF'
enum Secret { MkSecret }
pub fn main() -> String { `secret=${MkSecret}` }
EOF
if $ROWA check "$TMPDIR_TEST/bad_tmpl_display.rowa" 2>"$TMPDIR_TEST/err16c.txt"; then exit 1; fi
grep -q "type 'Secret' does not implement trait 'Display'" "$TMPDIR_TEST/err16c.txt"
echo "✓ Caught missing 'Display' on template interpolation: $(cat "$TMPDIR_TEST/err16c.txt")"

# 4p4. Legacy `while` loop syntax rejected (no `while` keyword in Rowa)!
cat > "$TMPDIR_TEST/bad_while_loop.rowa" <<'EOF'
pub fn main() -> () { while true { () } }
EOF
if $ROWA check "$TMPDIR_TEST/bad_while_loop.rowa" 2>"$TMPDIR_TEST/err16d.txt"; then exit 1; fi
grep -q "unbound variable 'while'" "$TMPDIR_TEST/err16d.txt"
echo "✓ Caught legacy 'while' loop syntax: $(cat "$TMPDIR_TEST/err16d.txt")"

# 4q. Missing trait implementation rejected with call-site span caret!
cat > "$TMPDIR_TEST/bad_missing_trait.rowa" <<'EOF'
import { Debug } from "std"
enum Opaque { MkOpaque }
pub fn main() -> String { MkOpaque.debug() }
EOF
if $ROWA check "$TMPDIR_TEST/bad_missing_trait.rowa" 2>"$TMPDIR_TEST/err17.txt"; then exit 1; fi
grep -q "type 'Opaque' does not implement trait 'Debug'" "$TMPDIR_TEST/err17.txt"
echo "✓ Caught missing trait implementation: $(cat "$TMPDIR_TEST/err17.txt")"

# 4r. Duplicate conflicting trait impl rejected by coherence check!
cat > "$TMPDIR_TEST/bad_dup_impl.rowa" <<'EOF'
import { Debug } from "std"
enum Color { Red }
impl Debug for Color { fn debug(self) -> String { "r1" } }
impl Debug for Color { fn debug(self) -> String { "r2" } }
pub fn main() -> String { Red.debug() }
EOF
if $ROWA check "$TMPDIR_TEST/bad_dup_impl.rowa" 2>"$TMPDIR_TEST/err18.txt"; then exit 1; fi
grep -q "duplicate impl of trait 'Debug' for type 'Color'" "$TMPDIR_TEST/err18.txt"
echo "✓ Caught duplicate conflicting trait impl: $(cat "$TMPDIR_TEST/err18.txt")"

# 4s. Undeclared trait bound inside generic `impl` rejected!
cat > "$TMPDIR_TEST/bad_impl_bound.rowa" <<'EOF'
import { Debug } from "std"
enum Wrap<a> { MkWrap(a) }
impl<a> Debug for Wrap<a> {
  fn debug(self) -> String {
    match self { MkWrap(x) => x.debug() }
  }
}
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_impl_bound.rowa" 2>"$TMPDIR_TEST/err19.txt"; then exit 1; fi
grep -q "impl of 'Debug' for 'Wrap' requires bound 'Debug' in impl header" "$TMPDIR_TEST/err19.txt"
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
import { Fail, Result, tryResult } from "std"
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
import "std"
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_wildcard_import.rowa" 2>"$TMPDIR_TEST/err29.txt"; then exit 1; fi
grep -q "wildcard and namespace imports are forbidden" "$TMPDIR_TEST/err29.txt"
echo "✓ Caught forbidden wildcard import: $(cat "$TMPDIR_TEST/err29.txt")"

# 4zd. Component world missing required exported interface `pub impl` rejected (Law 6 of PHILOSOPHY.md)!
cat > "$TMPDIR_TEST/bad_world_missing_impl.rowa" <<EOF
world "$(pwd)/tests/unit/wit_demo.wit"
pub fn helper() -> Int { 1 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_world_missing_impl.rowa" 2>"$TMPDIR_TEST/err30.txt"; then exit 1; fi
grep -q "requires 'pub impl Worker'" "$TMPDIR_TEST/err30.txt"
echo "✓ Caught component world missing exported interface impl: $(cat "$TMPDIR_TEST/err30.txt")"

# 4ze. Explicit `fn` effect row annotations (`/ {}`, `/ { Log }`, `/ { NoSuchEff }`) strictly verified!
cat > "$TMPDIR_TEST/bad_fn_pure_eff.rowa" <<'EOF'
effect Audit { fn emit(msg: String) -> Unit }
fn pureHelper() -> Int / {} {
  Audit.emit("sneak")
  42
}
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_fn_pure_eff.rowa" 2>"$TMPDIR_TEST/err31.txt"; then exit 1; fi
grep -q "unexpected effect 'Audit'" "$TMPDIR_TEST/err31.txt"
echo "✓ Caught unlisted effect inside '/ {}' fn: $(cat "$TMPDIR_TEST/err31.txt")"

cat > "$TMPDIR_TEST/bad_fn_partial_eff.rowa" <<'EOF'
effect Log { fn info(msg: String) -> Unit }
effect Db { fn query() -> Int }
fn onlyLog() -> Int / { Log } {
  Log.info("start")
  Db.query()
}
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_fn_partial_eff.rowa" 2>"$TMPDIR_TEST/err32.txt"; then exit 1; fi
grep -q "unexpected effect 'Db'" "$TMPDIR_TEST/err32.txt"
echo "✓ Caught unlisted effect inside '/ { Log }' fn: $(cat "$TMPDIR_TEST/err32.txt")"

cat > "$TMPDIR_TEST/bad_fn_unknown_eff.rowa" <<'EOF'
fn bogus() -> Int / { NoSuchEff } { 1 }
pub fn main() -> Int { bogus() }
EOF
if $ROWA check "$TMPDIR_TEST/bad_fn_unknown_eff.rowa" 2>"$TMPDIR_TEST/err33.txt"; then exit 1; fi
grep -q "unknown effect 'NoSuchEff'" "$TMPDIR_TEST/err33.txt"
echo "✓ Caught unknown effect in fn annotation: $(cat "$TMPDIR_TEST/err33.txt")"

# 4zf. Escaping region-scoped `Task<h, a>` or `AsyncScope<h>` out of `asyncScope` rejected!
cat > "$TMPDIR_TEST/bad_task_escape.rowa" <<'EOF'
pub fn main() -> Int {
  let leaked = asyncScope(fn(s) => s.spawn(fn() => 42))
  asyncScope(fn(_) => leaked.await())
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_task_escape.rowa" 2>"$TMPDIR_TEST/err34.txt"; then exit 1; fi
grep -q "region-scoped 'Task' or 'AsyncScope' cannot escape 'asyncScope'" "$TMPDIR_TEST/err34.txt"
echo "✓ Caught escaping Task<h, a> from asyncScope: $(cat "$TMPDIR_TEST/err34.txt")"

cat > "$TMPDIR_TEST/bad_unhandled_async_scope.rowa" <<'EOF'
pub fn leakScope(s: AsyncScope<h>) -> Int {
  let t = s.spawn(fn() => 1)
  t.await()
}
EOF
if $ROWA build "$TMPDIR_TEST/bad_unhandled_async_scope.rowa" 2>"$TMPDIR_TEST/err35.txt"; then exit 1; fi
grep -q "unhandled concurrency scope effect 'AsyncScope'" "$TMPDIR_TEST/err35.txt"
echo "✓ Caught unhandled 'AsyncScope' on exported pub fn: $(cat "$TMPDIR_TEST/err35.txt")"

# 4zg. Non-tail-resumptive / multi-shot / aborting handlers crossing `spawn` fiber boundary rejected!
cat > "$TMPDIR_TEST/bad_spawn_multishot.rowa" <<'EOF'
effect Amb { fn flip() -> Bool }
pub fn bad() -> Array<Int> {
  handle {
    asyncScope(fn(s) => {
      let t = s.spawn(fn() => if Amb.flip() { [1] } else { [2] })
      t.await()
    })
  } with {
    Amb.flip() => resume(true).concat(resume(false))
  }
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_spawn_multishot.rowa" 2>"$TMPDIR_TEST/err36.txt"; then exit 1; fi
grep -q "non-tail-resumptive or multi-shot handler for 'Amb' cannot intercept operations across 'spawn' fiber boundary" "$TMPDIR_TEST/err36.txt"
echo "✓ Caught multi-shot handler crossing spawn boundary: $(cat "$TMPDIR_TEST/err36.txt")"

cat > "$TMPDIR_TEST/bad_spawn_abort.rowa" <<'EOF'
import { Fail, tryResult, Result, parMap } from "std"
pub fn bad() -> Result<Array<Int>, String> {
  tryResult(fn() => parMap([1, 2], fn(x) => if x == 2 { Fail.fail("boom") } else { x }))
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_spawn_abort.rowa" 2>"$TMPDIR_TEST/err37.txt"; then exit 1; fi
grep -q "non-tail-resumptive or multi-shot handler for 'Fail' cannot intercept operations across 'spawn' fiber boundary" "$TMPDIR_TEST/err37.txt"
echo "✓ Caught aborting tryResult/Fail crossing parMap spawn boundary: $(cat "$TMPDIR_TEST/err37.txt")"

cat > "$TMPDIR_TEST/bad_spawn_delegated.rowa" <<'EOF'
effect Clock { fn tick() -> Int }
effect Amb { fn flip() -> Bool }
pub fn bad() -> Array<Int> {
  handle {
    handle {
      asyncScope(fn(s) => {
        let t = s.spawn(fn() => [Clock.tick()])
        t.await()
      })
    } with {
      Clock.tick() => {
        let b = Amb.flip()
        resume(if b { 10 } else { 20 })
      }
    }
  } with {
    Amb.flip() => resume(true).concat(resume(false))
  }
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_spawn_delegated.rowa" 2>"$TMPDIR_TEST/err38.txt"; then exit 1; fi
grep -q "non-tail-resumptive or multi-shot handler for 'Amb' cannot intercept operations across 'spawn' fiber boundary" "$TMPDIR_TEST/err38.txt"
echo "✓ Caught delegated multi-shot effect smuggled through tail-resumptive handler across spawn: $(cat "$TMPDIR_TEST/err38.txt")"

# 4zh. Multi-file `pub import { ... } from "..."` re-exports (Enum(..), trait, effect, fn, static/instance methods) & `<dir>/mod.rowa` resolution!
mkdir -p "$TMPDIR_TEST/pkg"
cat > "$TMPDIR_TEST/pkg/types.rowa" <<'EOF'
pub enum Token {
  Num(Int),
  Word(String)
}

pub impl Token {
  pub fn num(n: Int) -> Token { Num(n) }
  pub fn label(self) -> String {
    match self {
      Num(n) => `num:${n}`,
      Word(s) => `word:${s}`
    }
  }
}

pub trait Describable<a> {
  fn describe(self) -> String
}

pub impl Describable for Token {
  fn describe(self) -> String { `<${self.label()}>` }
}

pub trait HiddenTrait<a> {
  fn secretTag(self) -> String
}

pub effect Counter {
  fn nextId() -> Int
}

pub fn hiddenFn() -> Int { 999 }
EOF

cat > "$TMPDIR_TEST/pkg/ops.rowa" <<'EOF'
import { Token(..) } from "./types.rowa"

pub fn makeTagged(s: String) -> Token {
  Word(`tag-${s}`)
}
EOF

cat > "$TMPDIR_TEST/pkg/mod.rowa" <<'EOF'
pub import { Token(..), Describable, Counter } from "./types.rowa"
import { HiddenTrait, hiddenFn } from "./types.rowa"
pub import { makeTagged } from "./ops.rowa"

pub fn runPkg(n: Int) -> String / { Counter } {
  let id = Counter.nextId()
  let t = Token.num(n + id)
  `${t.label()}/${t.describe()}`
}
EOF

cat > "$TMPDIR_TEST/pkg_main.rowa" <<'EOF'
import { Token(..), Describable, Counter, makeTagged, runPkg } from "./pkg"

fn showItem<a: Describable>(x: a) -> String { x.describe() }

pub fn testPkgReexports() -> String / {} {
  let a = Num(41)
  let b = Token.num(7)
  let c = makeTagged("rowa")
  let pkgOut = handle {
    runPkg(3)
  } with {
    Counter.nextId() => resume(10)
  }
  `${a.label()}|${showItem(b)}|${c.describe()}|${pkgOut}`
}
EOF

OUT_PKG="$($ROWA run "$TMPDIR_TEST/pkg_main.rowa")"
echo "$OUT_PKG"
grep -q 'testPkgReexports() => num:41|<num:7>|<word:tag-rowa>|num:13/<num:13>' <<<"$OUT_PKG"
echo "✓ Multi-file pub import re-exports + <dir>/mod.rowa entrypoint passed!"

cat > "$TMPDIR_TEST/bad_reexport_fn.rowa" <<'EOF'
import { hiddenFn } from "./pkg"
pub fn main() -> Int { hiddenFn() }
EOF
if $ROWA check "$TMPDIR_TEST/bad_reexport_fn.rowa" 2>"$TMPDIR_TEST/err39.txt"; then exit 1; fi
grep -q "does not export 'hiddenFn'" "$TMPDIR_TEST/err39.txt"
echo "✓ Non-pub-reexported fn blocked across <dir>/mod.rowa: $(cat "$TMPDIR_TEST/err39.txt")"

cat > "$TMPDIR_TEST/bad_reexport_trait.rowa" <<'EOF'
import { HiddenTrait } from "./pkg"
pub fn main() -> Int { 0 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_reexport_trait.rowa" 2>"$TMPDIR_TEST/err40.txt"; then exit 1; fi
grep -q "does not export 'HiddenTrait'" "$TMPDIR_TEST/err40.txt"
echo "✓ Non-pub-reexported trait blocked across <dir>/mod.rowa: $(cat "$TMPDIR_TEST/err40.txt")"

# 4zi. Reject rigid type variable concretization
cat > "$TMPDIR_TEST/bad_rigid_tyvar.rowa" <<'EOF'
pub fn bad(x: a) -> a { 1 }
EOF
if $ROWA check "$TMPDIR_TEST/bad_rigid_tyvar.rowa" 2>"$TMPDIR_TEST/err41.txt"; then exit 1; fi
grep -q "cannot unify rigid type variable 'a' with 'Int'" "$TMPDIR_TEST/err41.txt"
echo "✓ Caught rigid type variable concretization: $(cat "$TMPDIR_TEST/err41.txt")"

# 4zj. Reject rigid effect row widening
cat > "$TMPDIR_TEST/bad_rigid_row.rowa" <<'EOF'
effect Alpha { fn a() -> Int }
pub fn sneaky(g: () -> Int / { e }) -> Int / { e } { let _ = Alpha.a(); g() }
EOF
if $ROWA check "$TMPDIR_TEST/bad_rigid_row.rowa" 2>"$TMPDIR_TEST/err42.txt"; then exit 1; fi
grep -q "rigid row variable 'e'" "$TMPDIR_TEST/err42.txt"
echo "✓ Caught rigid effect row widening: $(cat "$TMPDIR_TEST/err42.txt")"

# 4zk. Reject raw compiler intrinsic outside std/
cat > "$TMPDIR_TEST/bad_raw_intrinsic.rowa" <<'EOF'
pub fn bad() -> Int { arrLen([1, 2]) }
EOF
if $ROWA check "$TMPDIR_TEST/bad_raw_intrinsic.rowa" 2>"$TMPDIR_TEST/err43.txt"; then exit 1; fi
grep -q "unbound variable 'arrLen'" "$TMPDIR_TEST/err43.txt"
echo "✓ Caught raw compiler intrinsic outside std/: $(cat "$TMPDIR_TEST/err43.txt")"

# 4zl. Cross-module + rowac run private effect annotation & unmangled diagnostic check
cat > "$TMPDIR_TEST/run_priv_eff.rowa" <<'EOF'
effect Secret { fn ask() -> Int }
fn helper() -> Int / { Secret } { Secret.ask() + 1 }
pub fn ok() -> Int / {} {
  handle { helper() } with { Secret.ask() => resume(41) }
}
EOF
OUT_PRIV_EFF="$($ROWA run "$TMPDIR_TEST/run_priv_eff.rowa")"
echo "$OUT_PRIV_EFF"
grep -q 'ok() => 42' <<<"$OUT_PRIV_EFF"
echo "✓ 'rowac run' handled private effect annotation cleanly!"

cat > "$TMPDIR_TEST/diag_helper.rowa" <<'EOF'
pub fn helperOk() -> Int { 1 }
fn privBad() -> Int { "not-int" }
EOF
cat > "$TMPDIR_TEST/diag_main.rowa" <<'EOF'
import { helperOk } from "./diag_helper.rowa"
pub fn main() -> Int { helperOk() }
EOF
if $ROWA check "$TMPDIR_TEST/diag_main.rowa" 2>"$TMPDIR_TEST/err44.txt"; then exit 1; fi
[ -s "$TMPDIR_TEST/err44.txt" ]
if grep -qE '__m[0-9]+_' "$TMPDIR_TEST/err44.txt"; then
  echo "FAIL: mangled symbol leaked in diagnostic: $(cat "$TMPDIR_TEST/err44.txt")" >&2
  exit 1
fi
echo "✓ Cross-module diagnostic contains unmangled symbol names: $(cat "$TMPDIR_TEST/err44.txt")"

# 4zm. Enforce local immutable 'let x: Ty = ...' annotations & reject trait auto-derive on open rigid rows
cat > "$TMPDIR_TEST/bad_let_ann.rowa" <<'EOF'
pub fn bad() -> String {
  let x: Int = "not-an-int"
  "ok"
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_let_ann.rowa" 2>"$TMPDIR_TEST/err45.txt"; then exit 1; fi
grep -q "cannot unify String with Int" "$TMPDIR_TEST/err45.txt"
echo "✓ Caught mismatched immutable let type annotation: $(cat "$TMPDIR_TEST/err45.txt")"

cat > "$TMPDIR_TEST/bad_open_row_trait.rowa" <<'EOF'
import { Debug } from "std"
pub fn bad(r: { x: Int | row }) -> String {
  Debug.debug(r)
}
EOF
if $ROWA check "$TMPDIR_TEST/bad_open_row_trait.rowa" 2>"$TMPDIR_TEST/err46.txt"; then exit 1; fi
grep -q "open row type" "$TMPDIR_TEST/err46.txt"
echo "✓ Caught trait auto-derive on open rigid row: $(cat "$TMPDIR_TEST/err46.txt")"

echo "=== 5. Self-Hosting Bootstrap Fixed Point (Seed -> Stage 1 -> Stage 2 -> Stage 3) ==="
$ROWA build src/cli.rowa -o "$TMPDIR_TEST/stage1.wasm"
./bootstrap/verify.sh "$TMPDIR_TEST/stage1.wasm" "$TMPDIR_TEST"

# Verify self-hosted compiler rejects unsound programs identically
if $ROWA --wasm "$TMPDIR_TEST/stage2.wasm" check "$TMPDIR_TEST/bad_arr_cov.rowa" 2>"$TMPDIR_TEST/sh_err1.txt"; then exit 1; fi
grep -q "record field 'age'" "$TMPDIR_TEST/sh_err1.txt"
echo "✓ Self-hosted compiler caught covariant array unsoundness: $(cat "$TMPDIR_TEST/sh_err1.txt")"

if $ROWA --wasm "$TMPDIR_TEST/stage2.wasm" check "$TMPDIR_TEST/bad_extern_eff.rowa" 2>"$TMPDIR_TEST/sh_err2.txt"; then exit 1; fi
grep -q "'extern effect' has been abolished" "$TMPDIR_TEST/sh_err2.txt"
echo "✓ Self-hosted compiler caught abolished 'extern effect': $(cat "$TMPDIR_TEST/sh_err2.txt")"

echo "=== 6. Standalone Non-JS Native Wasmtime Execution (Zero V8 / Zero JS Runtime!) ==="
if command -v wasmtime >/dev/null 2>&1; then
  $ROWA build examples/showcase.rowa -o "$TMPDIR_TEST/wt_showcase.wasm"
  $ROWA build tests/unit/edge_cases.rowa -o "$TMPDIR_TEST/wt_edge.wasm"
  $ROWA build tests/unit/primitives_num.rowa -o "$TMPDIR_TEST/wt_num.wasm"
  $ROWA build tests/unit/json.rowa -o "$TMPDIR_TEST/wt_json.wasm"
  $ROWA build tests/unit/deep_effects.rowa -o "$TMPDIR_TEST/wt_deep.wasm"
  $ROWA build tests/unit/async_concur.rowa -o "$TMPDIR_TEST/wt_concur.wasm"

  WT_FLAGS="-W gc=y,function-references=y,tail-call=y,exceptions=y"
  WT1="$(wasmtime run $WT_FLAGS --invoke demoClosuresAndRec "$TMPDIR_TEST/wt_showcase.wasm" 2>/dev/null)"
  WT2="$(wasmtime run $WT_FLAGS --invoke testHigherOrderEffect "$TMPDIR_TEST/wt_edge.wasm" 2>/dev/null)"
  WT3="$(wasmtime run $WT_FLAGS --invoke testDirectInt64 "$TMPDIR_TEST/wt_num.wasm" 2>/dev/null)"
  WT4="$(wasmtime run $WT_FLAGS --invoke testDirectFloat "$TMPDIR_TEST/wt_num.wasm" 2>/dev/null)"
  WT5="$(wasmtime run $WT_FLAGS --invoke testWasmtimeNativeChecksum "$TMPDIR_TEST/wt_json.wasm" 2>/dev/null)"
  WT6="$(wasmtime run $WT_FLAGS --invoke testWasmtimeDeepEffects "$TMPDIR_TEST/wt_deep.wasm" 2>/dev/null)"
  WT7="$(wasmtime run $WT_FLAGS --invoke testAsyncConcurBool "$TMPDIR_TEST/wt_concur.wasm" 2>/dev/null)"

  [ "$WT1" = "140" ] || { echo "FAIL: wasmtime demoClosuresAndRec => $WT1"; exit 1; }
  [ "$WT2" = "45" ] || { echo "FAIL: wasmtime testHigherOrderEffect => $WT2"; exit 1; }
  [ "$WT3" = "7000000000042" ] || { echo "FAIL: wasmtime testDirectInt64 => $WT3"; exit 1; }
  [ "$WT4" = "6.25" ] || { echo "FAIL: wasmtime testDirectFloat => $WT4"; exit 1; }
  [ "$WT5" = "164" ] || { echo "FAIL: wasmtime testWasmtimeNativeChecksum => $WT5"; exit 1; }
  [ "$WT6" = "42" ] || { echo "FAIL: wasmtime testWasmtimeDeepEffects => $WT6"; exit 1; }
  [ "$WT7" = "1" ] || { echo "FAIL: wasmtime testAsyncConcurBool => $WT7"; exit 1; }
  echo "✓ Wasmtime ($(wasmtime --version)) executed Rowa Pure Core Wasm 3.0 binaries natively: $WT1 | $WT2 | $WT3 | $WT4 | $WT5 | $WT6 | $WT7"

  echo "=== 6b. WASI 0.3 ('@0.3.0') Component Model + Async Canonical ABI Native Execution ==="
  $ROWA build tests/e2e/wasi_p3_cli.rowa -o "$TMPDIR_TEST/wasi_p3_cli.wasm"
  wasm-tools validate --features all "$TMPDIR_TEST/wasi_p3_cli.wasm"
  WT_P3="$(wasmtime run -S p3=y -W component-model-async=y,gc=y,function-references=y,tail-call=y,exceptions=y --dir=. --dir="$TMPDIR_TEST" --env ROWA_P3_TAG=pure-wit "$TMPDIR_TEST/wasi_p3_cli.wasm" alpha "$TMPDIR_TEST/p3_fs.txt")"
  echo "$WT_P3"
  grep -q 'FS=wasi03-fs:alpha:42' <<<"$WT_P3"
  grep -q 'TAG=pure-wit|SUM=42|CLOCK=monotonic|RND=ok|RNDBYTES=8' <<<"$WT_P3"
  echo "✓ Wasmtime P3 executed Rowa WASI 0.3 Component (Stream, Future, Async Clocks, Async FS, CLI) natively!"

  echo "=== 6c. WASI 0.3 Parallel Fibers (asyncScope, parMap) & Subtask Cancellation (race) E2E ==="
  $ROWA build tests/e2e/wasi_p3_concur.rowa -o "$TMPDIR_TEST/wasi_p3_concur.wasm"
  wasm-tools validate --features all "$TMPDIR_TEST/wasi_p3_concur.wasm"
  WT_CONC="$(wasmtime run -S p3=y -W component-model-async=y,component-model-more-async-builtins=y,gc=y,function-references=y,tail-call=y,exceptions=y "$TMPDIR_TEST/wasi_p3_concur.wasm")"
  echo "$WT_CONC"
  grep -q 'PURE=42|SQS=\[4, 9, 25, 49\]|PAR_OK=true' <<<"$WT_CONC"
  grep -q 'OOO=ABC:true' <<<"$WT_CONC"
  grep -q 'RACE=fast-left,R:fast-right|NURSERY=42|CANCEL_OK=true' <<<"$WT_CONC"
  echo "✓ Wasmtime P3 multiplexed concurrent Rowa fibers & cancelled losing 10s subtasks in <100ms!"

  echo "=== 6d. Live WASI 0.3 HTTP Service ('wasi:http/service@0.3.0') on 'wasmtime serve -S p3=y' ==="
  $ROWA build examples/http_service/server.rowa -o "$TMPDIR_TEST/http_service.wasm"
  wasm-tools validate --features all "$TMPDIR_TEST/http_service.wasm"
  SRV_LOG="$TMPDIR_TEST/wt_serve.log"
  wasmtime serve -S p3=y -W component-model-async=y,component-model-more-async-builtins=y,gc=y,function-references=y,tail-call=y,exceptions=y --addr 127.0.0.1:0 "$TMPDIR_TEST/http_service.wasm" >"$SRV_LOG" 2>&1 &
  SRV_PID=$!
  PORT=""
  for _ in $(seq 1 80); do
    if grep -q "Serving HTTP on http://127.0.0.1:" "$SRV_LOG" 2>/dev/null; then
      PORT="$(sed -n 's/.*http:\/\/127\.0\.0\.1:\([0-9][0-9]*\).*/\1/p' "$SRV_LOG" | head -n 1)"
      break
    fi
    sleep 0.05
  done
  if [[ -z "$PORT" ]]; then
    cat "$SRV_LOG" >&2
    kill "$SRV_PID" 2>/dev/null || true
    echo "FAIL: wasmtime serve did not start" >&2
    exit 1
  fi
  http_raw_req() {
    local payload="$1"
    exec 3<>"/dev/tcp/127.0.0.1/$PORT"
    printf "%b" "$payload" >&3
    timeout 5 cat <&3
    exec 3<&-
  }
  H_HEALTH="$(http_raw_req "GET /health HTTP/1.1\r\nHost: 127.0.0.1:$PORT\r\nConnection: close\r\n\r\n")"
  H_JSON="$(http_raw_req "GET /json?mode=live HTTP/1.1\r\nHost: 127.0.0.1:$PORT\r\nX-Rowa-Tag: wasmtime-p3\r\nConnection: close\r\n\r\n")"
  H_ECHO="$(http_raw_req "POST /echo HTTP/1.1\r\nHost: 127.0.0.1:$PORT\r\nContent-Length: 11\r\nConnection: close\r\n\r\nrowa+wasi03")"
  H_PAR="$(http_raw_req "GET /parallel HTTP/1.1\r\nHost: 127.0.0.1:$PORT\r\nConnection: close\r\n\r\n")"
  H_404="$(http_raw_req "GET /nope HTTP/1.1\r\nHost: 127.0.0.1:$PORT\r\nConnection: close\r\n\r\n")"
  kill "$SRV_PID" 2>/dev/null || true
  wait "$SRV_PID" 2>/dev/null || true

  grep -q "200 OK" <<<"$H_HEALTH" && grep -q "ok:rowa-wasi03" <<<"$H_HEALTH"
  grep -q '"service":"rowa-http","wasi":"0.3.0","query":"mode=live","tag":"wasmtime-p3","ok":true' <<<"$H_JSON"
  grep -q '"method":"POST","len":11,"echo":"rowa+wasi03"' <<<"$H_ECHO"
  grep -q '"cubes":\[8,27,64\]' <<<"$H_PAR"
  grep -q "404 Not Found" <<<"$H_404" && grep -q "not found: GET /nope" <<<"$H_404"
  echo "✓ Wasmtime serve P3 handled live HTTP/1.1 GET, POST body stream, headers, parallel fibers & 404!"

  echo "=== 6e. Pure Rowa Component Composition ('rowac compose') + WASI 0.3 HTTP Middleware E2E ==="
  $ROWA build examples/http_service/middleware.rowa -o "$TMPDIR_TEST/http_middleware.wasm"
  wasm-tools validate --features all "$TMPDIR_TEST/http_middleware.wasm"
  $ROWA compose "$TMPDIR_TEST/http_middleware.wasm" "$TMPDIR_TEST/http_service.wasm" -o "$TMPDIR_TEST/http_composed.wasm"
  wasm-tools validate --features all "$TMPDIR_TEST/http_composed.wasm"
  MW_LOG="$TMPDIR_TEST/wt_serve_mw.log"
  wasmtime serve -S p3=y -W component-model-async=y,component-model-more-async-builtins=y,gc=y,function-references=y,tail-call=y,exceptions=y --addr 127.0.0.1:0 "$TMPDIR_TEST/http_composed.wasm" >"$MW_LOG" 2>&1 &
  MW_PID=$!
  PORT=""
  for _ in $(seq 1 80); do
    if grep -q "Serving HTTP on http://127.0.0.1:" "$MW_LOG" 2>/dev/null; then
      PORT="$(sed -n 's/.*http:\/\/127\.0\.0\.1:\([0-9][0-9]*\).*/\1/p' "$MW_LOG" | head -n 1)"
      break
    fi
    sleep 0.05
  done
  if [[ -z "$PORT" ]]; then
    cat "$MW_LOG" >&2
    kill "$MW_PID" 2>/dev/null || true
    echo "FAIL: composed wasmtime serve did not start" >&2
    exit 1
  fi
  MW_OK="$(http_raw_req "GET /health HTTP/1.1\r\nHost: 127.0.0.1:$PORT\r\nConnection: close\r\n\r\n")"
  MW_FORBID="$(http_raw_req "GET /forbidden HTTP/1.1\r\nHost: 127.0.0.1:$PORT\r\nConnection: close\r\n\r\n")"
  MW_ADMIN_DENY="$(http_raw_req "GET /admin/panel HTTP/1.1\r\nHost: 127.0.0.1:$PORT\r\nConnection: close\r\n\r\n")"
  MW_PAR="$(http_raw_req "GET /parallel HTTP/1.1\r\nHost: 127.0.0.1:$PORT\r\nConnection: close\r\n\r\n")"
  kill "$MW_PID" 2>/dev/null || true
  wait "$MW_PID" 2>/dev/null || true

  grep -q "200 OK" <<<"$MW_OK" && grep -qi "x-rowa-middleware: active" <<<"$MW_OK" && grep -q "ok:rowa-wasi03" <<<"$MW_OK"
  grep -q "403 Forbidden" <<<"$MW_FORBID" && grep -q '"error":"forbidden"' <<<"$MW_FORBID"
  grep -q "403 Forbidden" <<<"$MW_ADMIN_DENY"
  grep -q "200 OK" <<<"$MW_PAR" && grep -qi "x-rowa-middleware: active" <<<"$MW_PAR" && grep -q '"cubes":\[8,27,64\]' <<<"$MW_PAR"
  echo "✓ Pure Rowa 'rowac compose' linked middleware.wasm + server.wasm and served live 403 + header-augmented responses!"
else
  echo "SKIP: wasmtime not in PATH (run inside 'nix develop')"
fi

echo "=== 7. Built-in './bin/rowac test' Test Runner E2E ==="
TEST_OUT="$($ROWA test tests)"
echo "$TEST_OUT"
grep -q "55 passed, 0 failed across 12 file(s)" <<<"$TEST_OUT"

cat > "$TMPDIR_TEST/failing_spec.rowa" <<'EOF'
pub fn testPass() -> Bool { 2 + 2 == 4 }
pub fn testBroken() -> Bool { 1 == 2 }
EOF
if $ROWA test "$TMPDIR_TEST/failing_spec.rowa" >"$TMPDIR_TEST/fail_test.txt" 2>&1; then exit 1; fi
grep -q "testBroken — returned false" "$TMPDIR_TEST/fail_test.txt"
grep -q "1 passed, 1 failed" "$TMPDIR_TEST/fail_test.txt"
echo "✓ './bin/rowac test' accurately detected failing Bool assertion"

echo "=== 8. Self-Hosted Language Server ('./bin/rowac lsp') Stdio JSON-RPC 2.0 E2E ==="
./tests/e2e/lsp.sh

echo "=== 9. Comment-Preserving Formatter ('./bin/rowac fmt [--check]') E2E ==="
cat > "$TMPDIR_TEST/messy_fmt.rowa" <<'EOF'
// Header comment preserved
import {Eq,Opt,None,  Some} from "std"


/* Multi-line block comment
 * second line preserved
 */
pub fn fmtSample<a:Eq>(xs:Array<Opt<a>>,n:Int)->Int / {} {
if (n<0) {
-1 // trailing comment preserved
} else {
let inc = fn(x)=>x+1
let rec={...{count:0},count:inc(n)}
rec.count + xs.len()
}
}
EOF
if $ROWA fmt --check "$TMPDIR_TEST/messy_fmt.rowa" 2>/dev/null; then
  echo "FAIL: 'rowac fmt --check' accepted unformatted file" >&2
  exit 1
fi
$ROWA fmt "$TMPDIR_TEST/messy_fmt.rowa"
$ROWA fmt --check "$TMPDIR_TEST/messy_fmt.rowa"
grep -q "// Header comment preserved" "$TMPDIR_TEST/messy_fmt.rowa"
grep -q "// trailing comment preserved" "$TMPDIR_TEST/messy_fmt.rowa"
grep -q " \* second line preserved" "$TMPDIR_TEST/messy_fmt.rowa"
grep -q "pub fn fmtSample<a: Eq>(xs: Array<Opt<a>>, n: Int) -> Int / {} {" "$TMPDIR_TEST/messy_fmt.rowa"
$ROWA check "$TMPDIR_TEST/messy_fmt.rowa" >/dev/null
$ROWA fmt --check src std examples tests
echo "✓ './bin/rowac fmt' formatted code idempotently, preserved all comments, passed re-typecheck & verified all 53 repo files!"

echo "=== ALL SOUNDNESS, SELF-HOSTING BOOTSTRAP, WASMTIME, COMPOSE, LSP, FMT & E2E TESTS PASSED ==="
