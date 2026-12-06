# rowa

**rowa** (**Row** + **Wa**sm) is a minimal, type-theoretically sound, **self-hosting** programming language that compiles directly to standalone **Pure Core WebAssembly 3.0** (`WasmGC` + `Exception Handling` + `Tail Calls`) with zero JS-specific Wasm extensions (`wasm:js-string` free) and clean capability-based host FFI (`extern effect`, compatible with WASI 0.3 / V8 JSPI).

## Core Design Thesis

Instead of piling on ad-hoc features, **rowa** unifies three orthogonal axes under a single type-theoretic primitive — **Scoped Row Polymorphism** (`Rowa/Infer.lean`, `selfhost/infer.rowa`):

| Axis | Surface Construct | Underlying Row | Pure Core Wasm 3.0 Representation |
|---|---|---|---|
| **Product (AND)** | Structural records `{ name: "Alice", age: 20 }`, `{ ...u, age: 21 }`, `u.name` | `{ name: String, age: Int \| r }` | Canonical WasmGC `struct` |
| **Sum (OR)** | Open structural variants `Ok(x)`, `Err(msg)` + recursive nominal `enum` ADTs | `[ Err(String) \| Ok(a) \| r ]` | WasmGC open `sub (struct i32)` + `sub final` constructors inside a unified `rec` group |
| **Computation (DO)** | Direct-style algebraic effects `Store.load(id)`, `handle ... with` | `/ { Auth, Store \| e }` | Evidence-passing WasmGC closure structs + Wasm `try_table` / `throw` |

## Architecture & Self-Hosting Fixed Point

1. **Zero JS-Specific Builtin Dependencies**: Strings (`String`) and binary buffers (`Bytes`) are represented natively in Pure Core WebAssembly 3.0 as WasmGC UTF-8 byte arrays `(array (mut i8))` initialized via passive Data segments (`array.new_data`) and bulk `array.copy`, instantiating with plain `new WebAssembly.Module(wasmBytes)` (zero flags).
2. **Recursive `enum` ADTs, Tarjan SCC Mutual Recursion & Tail Calls**: Arbitrary mutually recursive algebraic data types and top-level function groups, compiled with Wasm 3.0 `return_call` / `return_call_ref` tail-call elimination.
3. **Effect-Tracked Host FFI (`extern effect` + `Extern<Tag>`)**: `extern fn` is forbidden by design. All host capabilities (`Fs`, `Cli`, `Http`, `Dom`, `Console`) cross explicit `extern effect` boundaries restricted to FFI-safe primitives (`Int`, `Bool`, `String`, `Bytes`, `Unit`) and nominal opaque `Extern<Tag>` handles (`externref`).
4. **Rich Pattern Matching & Caret Diagnostics**: Arbitrary nested patterns, OR-patterns (`p1 | p2`), literal patterns (`Int`, `-Int`, `Bool`, `String`, `()`), and structural record destructuring (`{ x, y: subPat }`) across `match`, `let`, `fn`, and lambdas — backed by Maranget's exhaustiveness matrix algorithm and multi-line `file:line:col` + `^^^` caret diagnostics.
5. **Official `std/` Standard Library (`import "std/..."`)**: Batteries-included standard library written in 100% pure Rowa (`std/option`, `std/result`, `std/cmp`, `std/array`, `std/string`, `std/bytes`, and deterministic $O(\log N)$ persistent AVL `std/map` & `std/set`), dogfooded inside the compiler itself.
6. **Mechanized Lean 4 Soundness Proof (`Rowa/Soundness.lean`)**: Zero-`sorry` Lean 4 proof of **Preservation**, **Progress with Exact Row-Effect Tracking**, and **Multi-Step Pure Effect Safety** (`effect_soundness`).
7. **Zig-Style Pure-Rowa Self-Hosting Fixed Point (`bootstrap/rowac.wasm` + `selfhost/*.rowa`)**:
   - The compiler is developed directly in Rowa (`selfhost/*.rowa`) and built via a checked-in Pure Core Wasm 3.0 seed (`bootstrap/rowac.wasm`).
   - `bootstrap/rowac.wasm` compiles `selfhost/main.rowa` → `stage1.wasm` → `stage2.wasm` → `stage3.wasm`.
   - **`stage2.wasm == stage3.wasm`** (exact SHA-256 bit-for-bit match across 14 Rowa modules in ~1.0s!).

## Quick Start

```bash
nix develop

# Use the standalone Pure Core Wasm 3.0 compiler directly (zero Lean build required!)
./bin/rowac check examples/showcase.rowa
./bin/rowac build examples/showcase.rowa -o build/showcase.wasm
./bin/rowac run examples/webapp/app.rowa --host examples/webapp/host.mjs --fn renderLive

# After editing `selfhost/*.rowa` or `std/*.rowa`, verify Stage 1 -> 2 -> 3 fixed point & promote seed
node bootstrap/bump_seed.mjs

# Run full E2E, rich-pattern, std/, negative soundness & self-hosting bootstrap suite
./tests/run_tests.sh

# (Optional) Verify mechanized Lean 4 soundness proof (`Rowa/Soundness.lean`)
lake build Rowa.Soundness
```

## Project Structure

### Self-Hosted Compiler & CLI (`selfhost/`, `bin/`, `bootstrap/` — Active Compiler in 100% Rowa)
- `bin/rowac` — Standalone Pure Core Wasm 3.0 CLI (`check`, `build`, `run --host`) powered by `bootstrap/rowac.wasm`
- `bootstrap/rowac.wasm` & `bootstrap/bump_seed.mjs` — Checked-in Wasm seed & 3-stage fixed-point promoter (`stage2 == stage3`)
- `selfhost/std.rowa` — Compiler `Span` caret diagnostic renderer, `Diag` effect & tiny local scope helpers
- `selfhost/syntax.rowa` — Surface AST (`Pattern`, `Expr` with `ESpan`, `TyExpr`, `EnumDecl`, `EffectDecl`, `Program`)
- `selfhost/parser.rowa` — Span-tracking lexer, pattern-desugaring & recursive-descent parser over `Parse` & `Diag` effects
- `selfhost/infer.rowa` — O(1) union-find Scoped Row Polymorphism inferencer, Maranget exhaustiveness checker & Tarjan SCC generalizer
- `selfhost/loader.rowa` — `"std/..."` + relative module resolver, private symbol hygiene & DAG loader over `extern effect Fs`
- `selfhost/wasm.rowa` — Pure Core WebAssembly 3.0 (`WasmGC` + `Exception Handling` + `Tail Calls`) binary encoder
- `selfhost/codegen.rowa` — WasmGC monomorphizer, non-duplicating block pattern compiler, unified `rec` group layout & tail-call codegen
- `selfhost/main.rowa` — Self-hosted compiler entrypoint (`compileFile`, `compileFileWithStd`, `main`)

### Official Standard Library (`std/` — 100% Pure Rowa)
- `std/option.rowa` — `Opt<a>` (`NoneVal`, `SomeVal(a)`) & combinators
- `std/result.rowa` — `Res<a, e>` (`OkVal(a)`, `ErrVal(e)`) & combinators
- `std/cmp.rowa` — Lexicographical `cmpInt`, `cmpBool`, `cmpStr`, `minInt`, `maxInt`, `clampInt`
- `std/array.rowa` — Functional `Array<a>` combinators (`arrMap`, `arrFilter`, `arrFold`, `arrSlice`, `arrZip`, ...)
- `std/string.rowa` — Pure UTF-8 `String` utilities (`strSplit`, `strJoin`, `strTrim`, `parseIntOpt`, ...)
- `std/bytes.rowa` — Binary `Bytes` helpers & $O(1)$-concat `ByteSeq` builder tree
- `std/map.rowa` — Deterministic $O(\log N)$ persistent AVL `StrMap<v>` & `IntMap<v>`
- `std/set.rowa` — Deterministic $O(\log N)$ persistent AVL `StrSet` & `IntSet`

### Formal Soundness Proof & Original Stage 0 Seed (`Rowa/` — Lean 4)
- `Rowa/Soundness.lean` — Mechanized `sorry`-free Lean 4 proof of Progress, Preservation & Pure Effect Safety (`effect_soundness`)
- `Rowa/*.lean` — Historical Stage 0 bootstrap compiler in Lean 4
