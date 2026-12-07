# rowa

**rowa** (**Row** + **Wa**sm) is a minimal, type-theoretically sound, **self-hosting** programming language that compiles directly to **Pure Core WebAssembly 3.0** (`WasmGC` + `Exception Handling` + `Tail Calls`) and **WebAssembly Component Model / WASI 0.3 (`@0.3.0`)** components — with zero JS runtime dependency, zero `async/await` function coloring, and 100% WIT-defined external capability boundaries (see [`PHILOSOPHY.md`](./PHILOSOPHY.md) / 日本語版 [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md) and [`SPEC.md`](./SPEC.md) / 日本語版 [`SPEC.ja.md`](./SPEC.ja.md)).

## Core Design Thesis

Instead of piling on ad-hoc syntax, **rowa** unifies three orthogonal axes under **Scoped Row Polymorphism** (`src/infer/`, formalized in `Rowa/Soundness.lean`) and maps WebAssembly Interface Types (**WIT**) 1-to-1 onto Rowa types and algebraic effects:

| Axis | Surface Construct | Underlying Row / WIT Mapping | Wasm 3.0 & Component Representation |
|---|---|---|---|
| **Product (AND)** | Structural records `{ name: "Alice", age: 20 }`, tuples `(a, b)`, WIT `record` / `flags` | `{ name: String, age: Int \| r }` | Canonical WasmGC `struct` + Canonical ABI lift/lower |
| **Sum (OR)** | Open structural variants `Ok(x)`, `Err(msg)`, recursive nominal `enum`, WIT `variant` / `enum` / `result<t, e>` | `[ Err(String) \| Ok(a) \| r ]` | WasmGC `sub (struct i32)` + `sub final` constructors |
| **Computation (DO)** | Algebraic effects `Fail<e>`, `Yield<a>`, WIT `interface` / `resource` / `async func` / `stream<t>` / `future<t>` | `/ { Fail<String>, Environment, Async \| e }` | Evidence structs + Wasm `try_table` fast-path + selective CPS & WASI 0.3 stackless `waitable-set` callbacks |

## Architecture & Self-Hosting Fixed Point

1. **100% WIT-Only External Boundary (`PHILOSOPHY.md` Laws 2, 3, 4 & 6)**:
   - Both `extern fn` and `extern effect` are abolished. Every OS/host capability comes from `.wit` packages (`wit/deps/*.wit` for WASI 0.3 `@0.3.0` or local `.wit` files).
   - No magic `main` function or `main.rowa` file: Component roots declare `world "wasi:cli/command@0.3.0"` and implement exported WIT interfaces symmetrically via `pub impl Run { fn run() -> Result<Unit, Unit> { ... } }`.
   - WIT `resource` handles carry a pure `Mock<Resource>(Int)` branch so every WIT interface and resource can be unit-tested in pure Wasm via `handle { ... } with { ... }` with zero host runtime.
2. **One Unified Explicit Import Syntax (`PHILOSOPHY.md` Law 5)**:
   - Every Rowa module and WIT package uses the single explicit form `import { A, B as C } from "<spec>"` (wildcard and implicit namespace imports are forbidden).
3. **Pure Rowa WIT Frontend, Component Model Binary Encoder & Component Linker (`src/wit/wit.rowa`, `src/codegen/component.rowa`, `src/codegen/compose.rowa`)**:
   - Parses multi-file `.wit` packages (`interface`, `world`, `resource`, `record`, `variant`, `enum`, `flags`, `result`, `option`, `tuple`, `list`, `stream`, `future`, `async func`, `use`, `include`) directly in Rowa with zero external Rust/`wasm-tools` build dependency.
   - Emits valid Component Model `\0asm\x0d\0\x01\0` binaries with Canonical ABI linear-memory lift/lower (`cabi_realloc`) and stackless WASI 0.3 `async` (`canon lower ... async`, `canon lift ... async (callback ...)`, `task.return`, `waitable-set`, `stream<u8>`, `future<T>`, `resource.drop`).
   - Built-in Pure Rowa Component Linker (`./bin/rowac compose <middleware.wasm> <service.wasm> -o <composed.wasm>`) composes upstream/downstream WebAssembly Components (such as `wasi:http/middleware@0.3.0` + `wasi:http/service@0.3.0`) directly in Rowa with zero `wac` or external Rust linker dependency.
4. **Direct-Style Structured Concurrency, Static 1-Shot Fiber Linearity & Multi-Shot Deep Effect Handlers**:
   - No `async`/`await`, `yield`, or `?` keywords (`PHILOSOPHY.md` Law 1).
   - Rank-2 region-scoped structured concurrency (`asyncScope(fn(s) => ...)`, `AsyncScope<h>`, `Task<h, a>`, `s.spawn(...)`, `t.await()`, `t.cancel()`, plus `std/async` combinators `both`, `both3`, `all`, `parMap`, `race`, `raceEither`) multiplexes concurrent fibers over WASI 0.3 `waitable-set` + `subtask.cancel async` and executes deterministically with zero host in pure Core Wasm 3.0 / `handle`-mocked tests.
   - Statically enforces 1-shot vs multi-shot/non-tail-resumptive fiber linearity: non-tail-resumptive, aborting (`Fail`), or multi-shot (`Amb`) handlers are rejected at compile time if they attempt to intercept operations across a `spawn` fiber boundary, while 1-shot tail-resumptive capability mocks and intra-task `handle` / `tryResult` blocks compose freely.
   - Explicit effect annotations on functions (`fn foo() -> T / { E1, E2 }` or `/ {}`) are strictly verified against inferred body effects with automatic call-site sub-effecting.
   - Parameterized `Fail<e>` (`tryOpt`, `tryResult`, `.orFail()`) unifies error propagation at scope boundaries, while selective CPS + Danvy-Filinski prompt-cell lowering supports WASI 0.3 async suspension, generators, and multi-shot continuations without penalizing pure synchronous code.
5. **Effect-Sound Mutability (`let mut` + Region-Scoped `Ref<h, T>` / `runSt`)**:
   - `let mut` & `while` / `break` / `continue` track lexical `Local(x)$h` effects; heap `Ref<h, T>` tracks region-indexed `St<h>` discharged via Rank-2 `runSt(fn() => ...)`.
6. **Rust-Style `trait` / `impl`, 64-Bit Primitives (`Int64`, `Float`) & Rich Pattern Matching**:
   - Static monomorphized traits (`Eq`, `Ord`, `Show`), dot-method chaining, OR-patterns, pattern guards, tuples, and caret-span diagnostics.
7. **Self-Hosted WASI 0.3 Compiler, Component Linker, Formatter & LSP Server (`bootstrap/rowac.wasm`)**:
   - The compiler, component linker (`rowac compose`), comment-preserving formatter (`rowac fmt`), and LSP 3.17 language server (`publishDiagnostics`, `hover`, `definition`, `documentSymbol`, and type-driven `completion`) are written 100% in Rowa (`src/**/*.rowa`) with Persistent Append-Owning Slice WasmGC arrays, compiling into a single WASI 0.3 WebAssembly Component (`bootstrap/rowac.wasm`) running natively on **Wasmtime** (`wasmtime run -S p3=y`) with zero Node.js or V8 dependency.
   - Verified 3-stage self-hosting fixed point: **`stage2.wasm == stage3.wasm`** (bit-for-bit SHA-256 identity).
8. **Mechanized Lean 4 Soundness Proof (`Rowa/Soundness.lean`)**:
   - Zero-`sorry` Lean 4 proof (1,509 lines) of **Preservation**, **Progress with Exact Row-Effect Tracking**, **Multi-Step Pure Effect Safety** (`effect_soundness`), **Rank-2 Region Non-Escape** (`asyncScope_region_non_escape`), and **Static `SpawnSafe` Fiber Linearity** (`control_effect_never_crosses_spawn`) across 1-shot, 0-shot aborting, and 2-shot multi-shot handlers + structured concurrency.

## Quick Start

```bash
nix develop

# Use the standalone WASI 0.3 self-hosted compiler directly on Wasmtime (zero JS runtime!)
./bin/rowac check examples/showcase.rowa
./bin/rowac build examples/showcase.rowa -o build/showcase.wasm
./bin/rowac run examples/showcase.rowa
./bin/rowac run tests/wasi_p3_cli.rowa alpha /tmp/p3_demo.txt
./bin/rowac build examples/http_service/middleware.rowa -o build/http_middleware.wasm
./bin/rowac build examples/http_service/server.rowa -o build/http_service.wasm
./bin/rowac compose build/http_middleware.wasm build/http_service.wasm -o build/http_app.wasm
./bin/rowac fmt --check examples/http_service/middleware.rowa
./bin/rowac test tests
./bin/rowac lsp

# After editing `src/**/*.rowa` or `std/*.rowa`, verify Stage 1 -> 2 -> 3 fixed point & promote seed
./bootstrap/bump_seed.sh

# Run full E2E, WIT/WASI 0.3, std/, negative soundness, LSP & self-hosting bootstrap suite
./tests/run_tests.sh

# Verify mechanized Lean 4 soundness proof (`Rowa/Soundness.lean`)
lake build Rowa.Soundness
```

## Project Structure

### Compiler & Language Server (`src/`, `bin/`, `bootstrap/`, `wit/` — 100% Rowa)
- `PHILOSOPHY.md` / `PHILOSOPHY.ja.md` — The 7 unbreakable laws of Rowa & WIT design (English & Japanese)
- `SPEC.md` / `SPEC.ja.md` — Formal type/effect specification, 3-tier Wasm 3.0 compilation, WasmGC slice arrays & Lean 4 correspondence (English & Japanese)
- `wit/deps/*.wit` — Vendored WASI 0.3 (`@0.3.0`) WIT package definitions (`wasi:cli`, `wasi:filesystem`, `wasi:clocks`, `wasi:random`, `wasi:sockets`, `wasi:http`)
- `bin/rowac` — Standalone `wasmtime` WASI 0.3 CLI (`check`, `build`, `compose`, `fmt`, `run`, `test`, `lsp`) with parallel AOT `.cwasm` caching
- `bootstrap/rowac.wasm`, `bootstrap/bump_seed.sh` & `bootstrap/verify.sh` — Checked-in WASI 0.3 compiler seed & 3-stage fixed-point verifier (`stage2 == stage3`)

```text
src/                              # Strict Acyclic Layered Compiler DAG (Layer 0 -> Layer 6)
├── std.rowa                      # Layer 0: Span, Diag effect & small map primitives
├── frontend/                     # Layer 1: Surface AST & Algebraic-Effect Parser
│   ├── syntax.rowa
│   └── parser.rowa
├── infer/                        # Layer 2: Scoped Row-Polymorphic Type & Effect System
│   ├── types.rowa                #   Ty / Row / TExpr, O(1) Union-Find unifier & type elaboration
│   ├── exhaustiveness.rowa       #   Rich pattern inference & Maranget pattern-matrix exhaustiveness
│   ├── spawn_check.rowa          #   Static 1-shot vs. multi-shot / delegated `spawn` fiber linearity
│   └── infer.rowa                #   Expression, trait, Tarjan SCC & module inferencer
├── wit/                          # Layer 3: WIT Frontend & Acyclic Module/WIT DAG Loader
│   ├── wit.rowa
│   └── loader.rowa
├── codegen/                      # Layer 4: CPS, WasmGC, WASI 0.3 & Component Binary Engine
│   ├── wasm.rowa                 #   Pure Core WebAssembly 3.0 binary encoder
│   ├── component.rowa            #   Component Model Canonical ABI & Section 7/10/11 encoder
│   ├── compose.rowa              #   Pure Rowa `rowac compose` component binary scanner & linker
│   ├── cps.rowa                  #   Leijen slack-row eliminator & selective CPS + prompt lowerer
│   ├── layout.rowa               #   Persistent Append-Owning Slice WasmGC layouts & string runtime
│   ├── wasi.rowa                 #   WASI 0.3 `waitable-set` async scheduler & Canonical ABI lift/lower
│   └── codegen.rowa              #   Core Wasm 3.0 expression compiler & top-level driver
├── tools/                        # Layer 5: Developer Tooling
│   ├── fmt.rowa                  #   Comment-preserving, idempotent, AST-verified formatter (`rowac fmt`)
│   └── lsp.rowa                  #   LSP 3.17 engine (diagnostics, hover, definition, symbols, completion)
└── cli.rowa                      # Layer 6: `world "wasi:cli/command@0.3.0"` root entrypoint
```

### Official Standard Library (`std/` — 100% Pure Rowa)
- `std/async.rowa` — Function-color-free structured concurrency (`AsyncScope<h>.spawn`, `Task<h, a>.await`/`.cancel`, `Stream`/`Future` methods, and `both`, `both3`, `all`, `parMap`, `race`, `raceEither`)
- `std/http.rowa` — Pure Rowa WASI 0.3 (`wasi:http@0.3.0`) HTTP server, client (`Client.send`), and zero-copy streaming middleware helpers (`withResponseHeaders`), demonstrated in `examples/http_service/{router,server,middleware}.rowa`
- `std/wasi.rowa` — Standard WASI 0.3 (`@0.3.0`) capability wrappers (`Environment`, async `Stdin`/`Stdout`/`Stderr` streams, LSP framing, preopen path resolution & streaming `Descriptor` file I/O)
- `std/traits.rowa`, `std/cmp.rowa`, `std/option.rowa`, `std/result.rowa` — Core traits, `Opt<a>`, `Result<a, e>`, `Fail<e>` & `tryOpt`/`tryResult`
- `std/array.rowa`, `std/string.rowa`, `std/bytes.rowa` — Immutable `Array<a>`, UTF-8 `String`, `Bytes` & `ByteSeq` combinators
- `std/map.rowa`, `std/set.rowa` — Deterministic $O(\log N)$ persistent AVL `Map<k, v>` & `Set<k>`
- `std/json.rowa` — RFC 8259 JSON parser, serializer, pretty-printer & fluent query API

### Mechanized Soundness Proof (`Rowa/` — Lean 4)
- `Rowa/Soundness.lean` — Standalone `sorry`-free Lean 4 proof (1,509 lines) of Progress, Preservation, Pure Effect Safety (`effect_soundness`), Rank-2 Region Non-Escape (`asyncScope_region_non_escape`), and Static `SpawnSafe` Fiber Linearity (`control_effect_never_crosses_spawn`)
