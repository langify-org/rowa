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
4. **Mechanized Lean 4 Soundness Proof (`Rowa/Soundness.lean`)**: Zero-`sorry` Lean 4 proof of **Preservation**, **Progress with Exact Row-Effect Tracking**, and **Multi-Step Pure Effect Safety** (`effect_soundness`).
5. **100% Bit-for-Bit Self-Hosting Fixed Point (`selfhost/*.rowa`)**:
   - Stage 0 (`Rowa/*.lean` in Lean 4) compiles `selfhost/main.rowa` → `stage1.wasm`
   - `stage1.wasm` compiles `selfhost/main.rowa` → `stage2.wasm`
   - `stage2.wasm` compiles `selfhost/main.rowa` → `stage3.wasm`
   - **`stage1.wasm == stage2.wasm == stage3.wasm`** (exact SHA-256 bit-for-bit match in ~0.9s!).

## Quick Start

```bash
nix develop

# Build Stage 0 compiler & verify Lean 4 soundness proofs
lake build

# Run full E2E, negative soundness & Stage 1 -> 2 -> 3 self-hosting bootstrap suite
./tests/run_tests.sh

# Build standalone self-hosted Pure Core Wasm 3.0 compiler (`rowac.wasm`) and invoke it
./.lake/build/bin/rowa build selfhost/main.rowa -o build/rowac.wasm
node selfhost/rowac.mjs --wasm build/rowac.wasm check selfhost/main.rowa
```

## Project Structure

### Stage 0 Compiler & Formal Proof (Lean 4)
- `Rowa/Syntax.lean` — Surface AST (`Expr`, `TyExpr`, `EnumDecl`, `EffectDecl`, `Program`)
- `Rowa/Parser.lean` — Lexer & recursive-descent parser
- `Rowa/Infer.lean` — Unified HM + Scoped Row Polymorphism + Tarjan SCC type & effect checker
- `Rowa/Loader.lean` — Topological DAG module loader & private symbol hygiene
- `Rowa/Wasm.lean` — Pure Core WebAssembly 3.0 (`WasmGC` + `Exception Handling` + `Tail Calls`) binary encoder
- `Rowa/Codegen.lean` — Monomorphizer, Evidence-Passing compiler & pure UTF-8 byte runtime
- `Rowa/Soundness.lean` — Mechanized `sorry`-free Lean 4 proof of Progress, Preservation & Pure Effect Safety
- `Rowa/Cli/Main.lean` — Stage 0 `rowa` CLI (`check`, `build`, `run --host`)

### Self-Hosted Compiler (`selfhost/` — written 100% in Rowa)
- `selfhost/std.rowa` — Option, array combinators, deterministic maps, weight-balanced `ByteSeq` rope & `Diag` effect
- `selfhost/syntax.rowa` — Self-hosted Rowa AST
- `selfhost/parser.rowa` — Lexer & recursive-descent parser powered by Rowa `Parse` & `Diag` algebraic effects
- `selfhost/infer.rowa` — O(1) union-find Scoped Row Polymorphism inferencer & Tarjan SCC generalizer
- `selfhost/loader.rowa` — Pure path normalizer, module hygiene & DAG loader over `extern effect Fs`
- `selfhost/wasm.rowa` — Pure Core WebAssembly 3.0 binary encoder
- `selfhost/codegen.rowa` — WasmGC monomorphizer, unified `rec` group layout engine & tail-call codegen
- `selfhost/main.rowa` — Self-hosted compiler entrypoint (`compileFile`, `main`)
- `selfhost/rowac.mjs` — Minimal WASI-style host adapter for running `rowac.wasm`
- `selfhost/bootstrap_verify.mjs` — Stage 1 → Stage 2 → Stage 3 bit-for-bit fixed-point & E2E verifier
