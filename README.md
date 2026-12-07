# rowa

> 日本語版はこちら: [`README.ja.md`](./README.ja.md)

**rowa** (**Row** + **Wa**sm) is a self-hosted programming language that unifies records, variants, and direct-style algebraic effects under **Scoped Row Polymorphism**, compiling directly to **Pure Core WebAssembly 3.0** (`WasmGC` + `Exception Handling` + `Tail Calls`) and **WebAssembly Component Model / WASI 0.3 (`@0.3.0`)** components with zero JS runtime and zero `async`/`await` function coloring.

- **Design Philosophy**: [`PHILOSOPHY.md`](./PHILOSOPHY.md) / 日本語版 [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)
- **Contributor & Agent Playbook**: [`AGENTS.md`](./AGENTS.md)

## The Row Trinity (`AND` / `OR` / `DO`)

| Axis | Surface Construct | Underlying Row / WIT Mapping | Wasm 3.0 & Component Lowering |
|---|---|---|---|
| **Product (`AND`)** | Structural records `{ name: "Alice", age: 20 }`, tuples `(a, b)`, WIT `record` / `flags` | `{ name: String, age: Int \| r }` | Canonical WasmGC `struct` + Canonical ABI lift/lower |
| **Sum (`OR`)** | Open structural variants `Ok(x)`, `Err(msg)`, nominal `enum`, WIT `variant` / `enum` / `result<t, e>` | `[ Err(String) \| Ok(a) \| r ]` | WasmGC `sub (struct i32)` + `sub final` constructors |
| **Computation (`DO`)** | Algebraic effects `Fail<e>`, `Yield<a>`, WIT `interface` / `resource` / `async func` / `stream<t>` / `future<t>` | `/ { Fail<String>, Environment, Async \| e }` | Tier 1 WasmGC evidence structs, Tier 2 `try_table` unwind, Tier 3 selective CPS & WASI 0.3 `waitable-set` |

## Quick Start

```bash
nix develop

# Typecheck, build, run, compose, format, test & launch LSP natively on Wasmtime (zero JS!)
./bin/rowac check examples/showcase.rowa
./bin/rowac build examples/showcase.rowa -o build/showcase.wasm
./bin/rowac run examples/showcase.rowa
./bin/rowac run tests/wasi_p3_cli.rowa alpha /tmp/p3_demo.txt

# Build & link WASI 0.3 HTTP middleware + service components in Pure Rowa
./bin/rowac build examples/http_service/middleware.rowa -o build/http_middleware.wasm
./bin/rowac build examples/http_service/server.rowa -o build/http_service.wasm
./bin/rowac compose build/http_middleware.wasm build/http_service.wasm -o build/http_app.wasm

# Formatter, unit test runner & LSP 3.17 stdio server
./bin/rowac fmt --check
./bin/rowac test tests
./bin/rowac lsp

# Verify 3-stage self-hosting fixed point (stage2 == stage3), Lean 4 soundness proof & full E2E suite
./bootstrap/bump_seed.sh
lake build Rowa.Soundness
./tests/run_tests.sh
```

## Repository Map (Code as Specification)

Rowa treats its layered compiler DAG (`src/`), standard library (`std/`), and Lean 4 formalization (`Rowa/`) as the living specification — open any module below to read its top-of-file invariants and implementation directly:

```text
src/                              # Self-Hosted Compiler, Linker, Formatter & LSP (Layer 0 -> Layer 6 DAG)
├── std.rowa                      # Layer 0: Span, Diag effect & core map primitives
├── frontend/                     # Layer 1: Surface AST, shared lexer primitives & algebraic-effect parser
│   ├── syntax.rowa
│   └── parser.rowa
├── infer/                        # Layer 2: Scoped Row-Polymorphic Type & Effect System
│   ├── types.rowa                #   Ty / Row / TExpr, O(1) Union-Find unifier & generic AST functors
│   ├── exhaustiveness.rowa       #   Rich pattern inference & Maranget pattern-matrix exhaustiveness
│   ├── spawn_check.rowa          #   Two-layer effect flow & static 1-shot `spawn` fiber-linearity checker
│   └── infer.rowa                #   Expression, trait, Rank-2 region (`runSt`/`asyncScope`) & SCC inferencer
├── wit/                          # Layer 3: WIT Frontend & Acyclic Module/WIT DAG Loader
│   ├── wit.rowa                  #   Multi-package `.wit` parser, world resolver & Rowa effect synthesizer
│   └── loader.rowa               #   Path canonicalizer, symbol hygiene & acyclic module DAG loader
├── codegen/                      # Layer 4: CPS, WasmGC, WASI 0.3 & Component Binary Engine
│   ├── wasm.rowa                 #   Pure Core WebAssembly 3.0 binary encoder
│   ├── component.rowa            #   Component Model Canonical ABI & Section 6/7/10/11 encoder
│   ├── compose.rowa              #   Pure Rowa `rowac compose` component binary scanner & linker
│   ├── cps.rowa                  #   Leijen slack-row eliminator & 3-tier selective CPS + prompt lowerer
│   ├── layout.rowa               #   Persistent Append-Owning Slice WasmGC layouts & string runtime
│   ├── wasi.rowa                 #   WASI 0.3 `waitable-set` async scheduler & Canonical ABI lift/lower
│   └── codegen.rowa              #   Core Wasm 3.0 expression compiler & top-level driver
├── tools/                        # Layer 5: Developer Tooling
│   ├── fmt.rowa                  #   Comment-preserving, idempotent, AST-verified formatter (`rowac fmt`)
│   └── lsp.rowa                  #   LSP 3.17 engine (diagnostics, hover, definition, symbols, completion)
└── cli.rowa                      # Layer 6: `world "wasi:cli/command@0.3.0"` root entrypoint

std/                              # Official Standard Library (100% Pure Rowa)
├── traits.rowa, cmp.rowa         # Core traits (`Eq`, `Ord`, `Show`) & comparison helpers
├── option.rowa, result.rowa      # `Opt<a>`, `Result<a, e>`, `Fail<e>` & `tryOpt` / `tryResult`
├── array.rowa, string.rowa, bytes.rowa
├── map.rowa, set.rowa            # Deterministic O(log N) persistent AVL `Map<k, v>` & `Set<k>`
├── json.rowa                     # RFC 8259 JSON parser, serializer, pretty-printer & query API
├── async.rowa                    # Structured concurrency (`AsyncScope<h>`, `Task<h, a>`, `parMap`, `race`, ...)
├── wasi.rowa                     # WASI 0.3 (`@0.3.0`) CLI, environment, stream & filesystem wrappers
└── http.rowa                     # WASI 0.3 HTTP server, `Client.send` & zero-copy streaming middleware helpers

Rowa/
└── Soundness.lean                # Zero-`sorry` Lean 4 proof (Preservation, Progress, Pure Effect Safety,
                                  # Rank-2 `asyncScope` Non-Escape & Static `SpawnSafe` Fiber Linearity)
```
