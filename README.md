# rowa

**rowa** (**Row** + **Wa**sm) is a minimal, type-theoretically sound, **self-hosting** programming language that compiles directly to standalone **Pure Core WebAssembly 3.0** (`WasmGC` + `Exception Handling` + `Tail Calls`) with zero JS-specific Wasm extensions (`wasm:js-string` free) and clean capability-based host FFI (`extern effect`, compatible with WASI 0.3 / V8 JSPI).

## Core Design Thesis

Instead of piling on ad-hoc features, **rowa** unifies three orthogonal axes under a single type-theoretic primitive — **Scoped Row Polymorphism** (`Rowa/Infer.lean`, `selfhost/infer.rowa`):

| Axis | Surface Construct | Underlying Row | Pure Core Wasm 3.0 Representation |
|---|---|---|---|
| **Product (AND)** | Structural records `{ name: "Alice", age: 20 }`, tuples `(a, b)`, `u.name`, `t.0` | `{ name: String, age: Int \| r }` | Canonical WasmGC `struct` |
| **Sum (OR)** | Open structural variants `Ok(x)`, `Err(msg)` + recursive nominal `enum` ADTs | `[ Err(String) \| Ok(a) \| r ]` | WasmGC open `sub (struct i32)` + `sub final` constructors inside a unified `rec` group |
| **Computation (DO)** | Parameterized & deep/multi-shot algebraic effects `Fail<e>`, `Yield<a>`, `Choose<a>`, `handle ... with` | `/ { Fail<String>, Yield<Int> \| e }` | Zero-cost evidence structs + Wasm `try_table` fast-path + selective CPS & Danvy-Filinski prompt cells |

## Architecture & Self-Hosting Fixed Point

1. **Zero JS-Specific Builtin Dependencies**: Strings (`String`) and binary buffers (`Bytes`) are represented natively in Pure Core WebAssembly 3.0 as WasmGC UTF-8 byte arrays `(array (mut i8))` initialized via passive Data segments (`array.new_data`) and bulk `array.copy`, instantiating with plain `new WebAssembly.Module(wasmBytes)` (zero flags).
2. **Recursive `enum` ADTs, Tarjan SCC Mutual Recursion & Tail Calls**: Arbitrary mutually recursive algebraic data types and top-level function groups, compiled with Wasm 3.0 `return_call` / `return_call_ref` tail-call elimination.
3. **Effect-Tracked Host FFI (`extern effect` + `Extern<Tag>`)**: `extern fn` is forbidden by design. All host capabilities (`Fs`, `Cli`, `Http`, `Dom`, `Console`) cross explicit `extern effect` boundaries restricted to FFI-safe primitives (`Int`, `Int64`, `Float`, `Bool`, `String`, `Bytes`, `Unit`) and nominal opaque `Extern<Tag>` handles (`externref`).
4. **Effect-Sound Mutability (`let mut` + Region-Scoped `Ref<h, T>` / `runSt`)**: Two complementary, 100% effect-tracked mutability tiers inspired by Koka & Haskell's `ST s`:
   - `let mut` & `while` / `break` / `continue` loops compile uncaptured variables directly to Wasm locals and thread a scoped `Local(x)$h` effect across non-escaping inner closures.
   - Heap `Ref<h, T>` (`refNew`, `refGet`, `refSet`) performs a region-indexed `St<h>` effect discharged cleanly to `/ {}` via Rank-2 `runSt(fn() => ...)` with skolem escape verification (rejecting leaked `Ref`s, stateful closures, and unhandled `St` on exported `pub fn`s).
5. **64-Bit Primitives (`Int64`, IEEE-754 `Float`)**: Native unboxed Wasm `i64` (`42L`) and `f64` (`3.14`, `2.5e-3`) primitives with exact 128-bit compile-time decimal-to-IEEE-754 encoding, conversions, Rank-2 polymorphic handler boxing, and `Eq` / `Ord` / `Show` implementations.
6. **Rust-Style `trait` / `impl` & Dot Method Chaining**: Single-parameter `trait` declarations (`Eq`, `Ord`, `Show`), constrained generic `impl<a: Show> Show for Array<a>`, inherent `impl` blocks, and `.method(...)` dot chaining (`items.filter(...).sort().map(...)`) that coexists cleanly with row-polymorphic records and compiles via zero-cost monomorphized static dispatch (zero runtime dictionary allocation).
7. **Rich Pattern Matching, Tuples, Pattern Guards & Caret Diagnostics**: Arbitrary nested patterns, OR-patterns (`p1 | p2`), `if` pattern guards (`Pat if cond => ...` with sound exhaustiveness over unguarded arms), tuple sugar (`(a, b)` -> `{ _0: a, _1: b }`, `.0` / `.1`), literal patterns, and structural record destructuring (`{ x, y: subPat }`) across `match`, `let`, `fn`, and lambdas.
8. **Parameterized, Non-Tail-Resumptive & Multi-Shot Deep Effect Handlers**:
   - Parameterized effects (`effect Fail<e> { fn fail(err: e) -> a }`) unify `Opt<a>` (`tryOpt` over `Fail<Unit>`) and `Result<a, e>` (`tryResult` over `Fail<e>`) at scope boundaries without special-case `?` syntax.
   - Selective CPS + Danvy-Filinski prompt-cell lowering supports generators (`Yield<a>`), multi-shot nondeterminism (`Choose<a>`), and first-class reified continuations (`resume`) in Pure Core Wasm 3.0 while keeping 0-overhead direct execution for all tail-resumptive and aborting handlers.
9. **Self-Hosted Language Server (`./bin/rowac lsp`, `selfhost/lsp.rowa`)**: Full LSP 3.17 JSON-RPC 2.0 engine written in 100% Rowa using `std/json` and an algebraic `Fs` overlay handler for unsaved editor buffers — providing live caret-range diagnostics (`publishDiagnostics`), inferred type + effect-row hover (`textDocument/hover`), cross-module go-to-definition (`textDocument/definition`), and document symbols (`textDocument/documentSymbol`).
10. **Official `std/` Standard Library (`import "std/..."`)**: Batteries-included standard library written in 100% pure Rowa (`std/traits`, `std/option`, `std/result`, `std/cmp`, `std/array`, `std/string`, `std/bytes`, RFC 8259 `std/json`, and deterministic $O(\log N)$ persistent AVL `Map<k, v>` & `Set<k>`), dogfooded inside the compiler and LSP server.
11. **Verified Non-JS Standalone Wasm Execution (Wasmtime)**: Pure Core WebAssembly 3.0 binaries produced by `rowac` execute natively on standalone Rust/Cranelift **Wasmtime** (`wasmtime run -W gc=y,function-references=y,tail-call=y,exceptions=y`) with zero JavaScript or V8 dependency.
12. **Mechanized Lean 4 Soundness Proof (`Rowa/Soundness.lean`)**: Zero-`sorry` Lean 4 proof of **Preservation**, **Progress with Exact Row-Effect Tracking**, and **Multi-Step Pure Effect Safety** (`effect_soundness`).
13. **Zig-Style Pure-Rowa Self-Hosting Fixed Point (`bootstrap/rowac.wasm` + `selfhost/*.rowa`)**:
    - The compiler and language server are developed directly in Rowa (`selfhost/*.rowa`) and built via a checked-in Pure Core Wasm 3.0 seed (`bootstrap/rowac.wasm`).
    - `bootstrap/rowac.wasm` compiles `selfhost/main.rowa` → `stage1.wasm` → `stage2.wasm` → `stage3.wasm`.
    - **`stage2.wasm == stage3.wasm`** (exact SHA-256 bit-for-bit match across 17 Rowa modules!).

## Quick Start

```bash
nix develop

# Use the standalone Pure Core Wasm 3.0 compiler directly (zero Lean build required!)
./bin/rowac check examples/showcase.rowa
./bin/rowac build examples/showcase.rowa -o build/showcase.wasm
./bin/rowac run examples/webapp/app.rowa --host examples/webapp/host.mjs renderLive
./bin/rowac test tests
./bin/rowac lsp

# Execute Pure Core Wasm 3.0 binaries natively on Wasmtime (zero JS runtime!)
wasmtime run -W gc=y,function-references=y,tail-call=y,exceptions=y --invoke demoClosuresAndRec build/showcase.wasm

# After editing `selfhost/*.rowa` or `std/*.rowa`, verify Stage 1 -> 2 -> 3 fixed point & promote seed
node bootstrap/bump_seed.mjs

# Run full E2E, rich-pattern, std/, negative soundness & self-hosting bootstrap suite
./tests/run_tests.sh

# (Optional) Verify mechanized Lean 4 soundness proof (`Rowa/Soundness.lean`)
lake build Rowa.Soundness
```

## Project Structure

### Self-Hosted Compiler & CLI (`selfhost/`, `bin/`, `bootstrap/` — Active Compiler in 100% Rowa)
- `bin/rowac` — Standalone Pure Core Wasm 3.0 CLI (`check`, `build`, `run --host`, `test`, `lsp`) powered by `bootstrap/rowac.wasm`
- `bootstrap/rowac.wasm` & `bootstrap/bump_seed.mjs` — Checked-in Wasm seed & 3-stage fixed-point promoter (`stage2 == stage3`)
- `selfhost/std.rowa` — Compiler `Span` caret diagnostic renderer, `Diag` effect & tiny local scope helpers
- `selfhost/syntax.rowa` — Surface AST (`Pattern`, `Expr` with `ESpan`, `TyExpr`, `EnumDecl`, `EffectDecl`, `Program`)
- `selfhost/parser.rowa` — Span-tracking lexer, tuple/pattern desugaring & recursive-descent parser over `Parse` & `Diag` effects
- `selfhost/infer.rowa` — O(1) union-find Scoped Row Polymorphism inferencer, Maranget exhaustiveness checker & Tarjan SCC generalizer
- `selfhost/loader.rowa` — `"std/..."` + relative module resolver, private symbol hygiene & DAG loader over `extern effect Fs`
- `selfhost/wasm.rowa` — Pure Core WebAssembly 3.0 (`WasmGC` + `Exception Handling` + `Tail Calls`) binary encoder
- `selfhost/codegen.rowa` — WasmGC monomorphizer, selective CPS + Danvy-Filinski deep/multi-shot handler compiler & tail-call codegen
- `selfhost/lsp.rowa` — Self-hosted LSP 3.17 server (`publishDiagnostics`, `hover`, `definition`, `documentSymbol`) over algebraic `Fs` overlay
- `selfhost/main.rowa` — Self-hosted compiler & LSP entrypoint (`compileFile`, `lspProcessMessage`, `main`)

### Official Standard Library (`std/` — 100% Pure Rowa)
- `std/traits.rowa` — Core `Eq<a>`, `Ord<a>`, `Show<a>` traits & primitive implementations
- `std/option.rowa` — `Opt<a>` (`NoneVal`, `SomeVal(a)`), `.map()` / `.andThen()` / `.unwrapOr()` & trait impls
- `std/result.rowa` — `Result<a, e>` (`OkVal(a)`, `ErrVal(e)`), `.map()` / `.andThen()` & trait impls
- `std/cmp.rowa` — Lexicographical `cmpInt`, `cmpStr`, `minInt`, `maxInt`, `minOrd`, `maxOrd`
- `std/array.rowa` — `Array<a>` combinators & dot methods (`.map()`, `.filter()`, `.each()`, `.sort()`, `.contains()`, ...)
- `std/string.rowa` — Pure UTF-8 `String` utilities & dot methods (`.trim()`, `.split()`, `.startsWith()`, `.slice()`, ...)
- `std/bytes.rowa` — Binary `Bytes` helpers & $O(1)$-concat `ByteSeq` builder tree
- `std/map.rowa` — Deterministic $O(\log N)$ persistent AVL `Map<k, v>` (over `k: Ord`), `StrMap<v>` & `IntMap<v>`
- `std/set.rowa` — Deterministic $O(\log N)$ persistent AVL `Set<k>` (over `k: Ord`), `StrSet` & `IntSet`
- `std/json.rowa` — RFC 8259 JSON parser, serializer, pretty-printer & fluent query methods (`jsonParse`, `.get()`, `.stringify()`)

### Formal Soundness Proof & Original Stage 0 Seed (`Rowa/` — Lean 4)
- `Rowa/Soundness.lean` — Mechanized `sorry`-free Lean 4 proof of Progress, Preservation & Pure Effect Safety (`effect_soundness`)
- `Rowa/*.lean` — Historical Stage 0 bootstrap compiler in Lean 4
