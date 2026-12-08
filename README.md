# rowa

> 日本語: [`README.ja.md`](./README.ja.md) | Philosophy: [`PHILOSOPHY.md`](./PHILOSOPHY.md) | Language: [`docs/language.md`](./docs/language.md) | Docs: [`docs/documentation.md`](./docs/documentation.md) | Agents: [`AGENTS.md`](./AGENTS.md)

Self-hosted language unifying data structures and direct-style algebraic effects under Scoped Row Polymorphism, compiling directly to Pure Core WebAssembly 3.0 (`WasmGC` + `Exception Handling` + `Tail Calls`) and WebAssembly Component Model / WASI 0.3 (`@0.3.0`) components.

## Model

| Axis | Construct | Row / WIT Form | Wasm 3.0 / Component Form |
|---|---|---|---|
| **Product (`AND`)** | Records `{ a, b }`, tuples `(a, b)`, WIT `record` / `flags` | `{ a: Int, b: String \| r }` | Canonical WasmGC `struct` + Canonical ABI |
| **Sum (`OR`)** | Open variants `Ok(x)`, nominal `enum`, WIT `variant` / `enum` / `result` | `[ Err(String) \| Ok(a) \| r ]` | WasmGC `sub (struct i32)` + `sub final` |
| **Computation (`DO`)** | Algebraic effects, WIT `interface` / `resource` / `async func` / `stream` / `future` | `/ { Fail<String>, Async \| e }` | Tier 1 evidence structs / Tier 2 `try_table` / Tier 3 selective CPS + `waitable-set` |

## Usage

```bash
nix develop

# Check, build, run
./bin/rowac check examples/showcase.rowa
./bin/rowac build examples/showcase.rowa -o build/showcase.wasm
./bin/rowac run examples/showcase.rowa
./bin/rowac run tests/e2e/wasi_p3_cli.rowa alpha /tmp/p3_demo.txt

# Build and link WASI 0.3 components in Pure Rowa
./bin/rowac build examples/http_service/middleware.rowa -o build/http_middleware.wasm
./bin/rowac build examples/http_service/server.rowa -o build/http_service.wasm
./bin/rowac compose build/http_middleware.wasm build/http_service.wasm -o build/http_app.wasm

# Format, unit-test, launch LSP
./bin/rowac fmt --check
./bin/rowac test tests
./bin/rowac lsp

# Verify 3-stage fixed point, Lean 4 proof, and full E2E suite
./bootstrap/bump_seed.sh
lake build Rowa.Soundness
./tests/run_tests.sh
```

## Structure

```text
.
├── docs/                         # Domain philosophies (language, documentation)
├── bin/rowac                     # Wasmtime WASI 0.3 CLI launcher with .cwasm AOT cache
├── src/                          # Self-hosted compiler, linker, and tooling (20 modules, Layer 0 -> Layer 6 DAG)
│   ├── std.rowa                  # Layer 0: Span, Diag effect, base map helpers
│   ├── frontend/                 # Layer 1: Surface AST, shared lexer primitives, parser
│   │   ├── syntax.rowa
│   │   └── parser.rowa
│   ├── infer/                    # Layer 2: Row-polymorphic type/effect inference and soundness checks
│   │   ├── types.rowa            #   Type/row AST, O(1) Union-Find unifier, generic AST functors
│   │   ├── exhaustiveness.rowa   #   Pattern inference, Maranget exhaustiveness
│   │   ├── spawn_check.rowa      #   Two-layer effect flow, static 1-shot `spawn` fiber linearity
│   │   └── engine.rowa           #   Expression, trait, Rank-2 region, and SCC inference engine
│   ├── wit/                      # Layer 3: WIT frontend and module DAG loader
│   │   ├── idl.rowa              #   `.wit` parser, world resolver, effect synthesizer
│   │   └── loader.rowa           #   Path normalization (`<dir>/mod.rowa`), `pub import` hygiene, acyclic DAG loader
│   ├── codegen/                  # Layer 4: CPS, optimization, WasmGC, WASI 0.3, and Component binary engine
│   │   ├── wasm.rowa             #   Core WebAssembly 3.0 binary encoder
│   │   ├── component.rowa        #   Component Model Canonical ABI encoder
│   │   ├── compose.rowa          #   `rowac compose` component binary linker
│   │   ├── cps.rowa              #   Leijen slack elimination, 3-tier selective CPS + prompts
│   │   ├── layout.rowa           #   Persistent Append-Owning Slice WasmGC layouts
│   │   ├── inline.rowa           #   General immediate-lambda beta-inliner, `match` simplifier, tail-recursion-to-loop pass
│   │   ├── wasi.rowa             #   WASI 0.3 `waitable-set` scheduler, Canonical ABI lift/lower
│   │   └── emit.rowa             #   Core Wasm 3.0 expression emitter, top-level compile driver
│   ├── tools/                    # Layer 5: Developer tooling
│   │   ├── fmt.rowa              #   Comment-preserving, idempotent formatter (`rowac fmt`)
│   │   └── lsp.rowa              #   LSP 3.17 server (`rowac lsp`)
│   └── cli.rowa                  # Layer 6: `world "wasi:cli/command@0.3.0"` entrypoint
├── std/                          # Standard library (6-layer unidirectional DAG; public entrypoints: "std", "std/encoding/json", "std/wasi", "std/wasi/http"; raw intrinsics confined to `std/`, leaving only 5 Rank-2 primitives `runSt`/`refNew`/`refGet`/`refSet`/`asyncScope` in core scope)
│   ├── mod.rowa                  #   "std" re-export entrypoint
│   ├── trait/                    #   Layer 1: Pure contracts (`cmp.rowa`, `hash.rowa`, `fmt.rowa`: `Eq`/`Ord` resolving `==`/`!=` and `<`/`<=`/`>`/`>=` [single Wasm instructions for primitives], `Hash`, `Display`, `Debug`; auto-derived `Eq`/`Ord`/`Hash`/`Debug` for closed records, tuples, and structural variants)
│   ├── prim/                     #   Layer 2: 1-type-1-file scalar impls (`unit.rowa`, `bool.rowa`, `int.rowa`, `float.rowa`, `char.rowa`)
│   ├── control/                  #   Layer 3: Control and coinductive loops (`fail.rowa`, `option.rowa`, `result.rowa`, `loop.rowa`)
│   ├── collections/              #   Layer 4: Method-only collections (`array.rowa`, `bytes.rowa`, `string.rowa`, unified `map.rowa`, `set.rowa`)
│   ├── encoding/                 #   Layer 5: Data encodings (`json.rowa` — "std/encoding/json")
│   └── wasi/                     #   Layer 6: WASI 0.3 (`mod.rowa` — "std/wasi", `async.rowa`, `cli.rowa`, `clocks.rowa` [monotonic/system clocks, async `sleepMs`/`sleepNs`], `fs.rowa`, `http.rowa` — "std/wasi/http", `random.rowa` [CSPRNG `randomBytes`/`randomU64`]; all pure-mockable via `handle ... with`)
├── wit/deps/                     # Vendored WASI 0.3 (`@0.3.0`) WIT package definitions
├── bootstrap/                    # WASI 0.3 compiler seed (`rowac.wasm`) and 3-stage fixed-point scripts
├── scripts/sync_wasi_wit.sh      # Upstream WASI 0.3 WIT synchronization script
├── examples/                     # Showcase, WASI 0.3 HTTP service + middleware, webapp examples
├── tests/                        # Verification suite
│   ├── unit/                     #   Zero-host pure unit tests (`rowac test`)
│   ├── e2e/                      #   Live WASI 0.3 component fixtures and LSP stdio E2E
│   └── run_tests.sh              #   Full test, negative soundness, and fixed-point runner
└── Rowa/Soundness.lean           # Zero-`sorry` Lean 4 proof (core scoped row-polymorphic calculus [records, variants, open/rigid effect rows, parametric substitution], outer-delimited 0/1/multi-shot deep handlers, Rank-2 `St<h>` & `AsyncScope<h>` region isolation with concurrent fiber interleaving; WasmGC emission & WIT Canonical ABI verified via 3-stage fixed point + Wasmtime E2E)
```
