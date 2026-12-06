# rowa

**rowa** (**Row** + **Wa**sm) is a minimal, type-theoretically sound programming language written in **Lean 4** that compiles directly to standalone **WasmGC** binaries (with native V8 **JSPI** async host integration).

## Core Design Thesis

Instead of piling on ad-hoc features, **rowa** unifies three orthogonal axes under a single type-theoretic primitive — **Scoped Row Polymorphism** (`Rowa/Infer.lean`):

| Axis | Surface Construct | Underlying Row | WasmGC Representation |
|---|---|---|---|
| **Product (AND)** | Structural records `{ name: "Alice", age: 20 }`, `{ ...u, age: 21 }`, `u.name` | `{ name: String, age: Int \| r }` | Canonical WasmGC `struct` |
| **Sum (OR)** | Structural variants `Ok(x)`, `Err(msg)`, `Some(v)`, `None`, `match` | `[ Err(String) \| Ok(a) \| r ]` | WasmGC open `sub (struct i32)` + `sub final` constructors |
| **Computation (DO)** | Direct-style algebraic effects `Store.load(id)`, `handle ... with` | `/ { Auth, Store \| e }` | Evidence-passing WasmGC closure structs + Wasm `try_table` / `throw` |

## Sound Practical Extensions

1. **Immutable, Invariant `Array<T>`**: Literal `[e1, e2]`, indexing `xs[i]`, `arrLen`, `arrPush`, `arrSet` backed by WasmGC `array`s. Invariant unification eliminates covariant array unsoundness and Value Restriction pitfalls while higher-order combinators (`arrayMap`, `arrayFold`) automatically propagate effect rows.
2. **Effect-Tracked Host FFI (`extern effect` + `Extern<Tag>`)**: `extern fn` is forbidden by design. All host I/O (DOM, `fetch`, Console) is declared as `extern effect` restricted to FFI-safe primitives and nominal opaque `Extern<Tag>` handles (`externref`). Exported `pub fn`s wire host effects via WebAssembly **JSPI** (`WebAssembly.Suspending` / `WebAssembly.promising`) so JavaScript `Promise`s suspend and resume direct-style Rowa code with zero `async/await` — while unit tests can still mock the exact same `extern effect` in pure Wasm via `handle ... with`.
3. **DAG Module System (`import` + `pub`)**: Cycle-checked topological module loading, private symbol hygiene, and mandatory closed type signatures on `pub effect` boundaries to preserve principal types and modular typechecking.
4. **Mechanized Lean 4 Soundness Proof (`Rowa/Soundness.lean`)**: Zero-`sorry` Lean 4 proof of **Preservation**, **Progress with Exact Row-Effect Tracking**, and **Multi-Step Pure Effect Safety** (`effect_soundness`).

## Quick Start

```bash
nix develop

# Build compiler & verify Lean 4 soundness proofs
lake build

# Run full E2E & negative soundness test suite
./tests/run_tests.sh

# Run multi-module async Web/DOM example via V8 WasmGC + JSPI
./.lake/build/bin/rowa run examples/webapp/app.rowa --host examples/webapp/host.mjs
```

## Project Structure

- `Rowa/Syntax.lean` — Surface AST (`Expr`, `TyExpr`, `EffectDecl`, `Program`)
- `Rowa/Parser.lean` — Lexer & recursive-descent parser
- `Rowa/Infer.lean` — Unified HM + Scoped Row Polymorphism type & effect checker
- `Rowa/Loader.lean` — Topological DAG module loader & private symbol hygiene
- `Rowa/Wasm.lean` — Zero-dependency WebAssembly 3.0 / WasmGC + Exception Handling binary encoder
- `Rowa/Codegen.lean` — Monomorphizer, Evidence-Passing compiler, WasmGC array & `extern effect` host codegen
- `Rowa/Soundness.lean` — Mechanized `sorry`-free Lean 4 proof of Progress, Preservation, and Pure Effect Safety
- `Rowa/Cli/Main.lean` — `rowa` CLI (`check`, `build`, `run --host`)
