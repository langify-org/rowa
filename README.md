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
rowac check examples/showcase.rowa
rowac build examples/showcase.rowa -o build/showcase.wasm
rowac run examples/showcase.rowa
rowac run tests/e2e/wasi_p3_cli.rowa alpha /tmp/p3_demo.txt

# Build and link WASI 0.3 components in Pure Rowa
rowac build examples/http_service/middleware.rowa -o build/http_middleware.wasm
rowac build examples/http_service/server.rowa -o build/http_service.wasm
rowac compose build/http_middleware.wasm build/http_service.wasm -o build/http_app.wasm

# Format, unit-test, dump Core IR JSON, launch LSP
rowac fmt --check
rowac test tests/unit
rowac dump-core examples/showcase.rowa -o build/showcase.core.json
rowac lsp

# Promote self-hosted seed and run full parallel verification (seed / proof / certify / conformance / wit / fmt / unit / compiler / wasi / http / lsp)
nix run .#promote
nix flake check
```

## Structure

```text
.
├── flake.nix                     # Entrypoint for `lib` (Nix build system), `packages` (`rowac`), `apps` (`promote`, `sync-wit`), parallel `checks.*`, and `devShells`
├── nix/                          # Declarative build system and verification DAG (`lib.nix`, `sources.nix`, `rowac.nix`, `stages.nix`, `checks.nix`)
├── docs/                         # Domain philosophies (language, documentation)
├── proof/                        # Zero-`sorry` Lean 4 metatheory + Core IR verifier (5-layer metatheory DAG `Row -> Syntax -> Step -> Typing -> Soundness` and `rowa-certify` CLI `Bridge -> {Check, Eval} -> Certify`: whole-program Core IR translation validation of `rowac` itself + Freer-monad reference differential conformance)
├── bootstrap/                    # WASI 0.3 compiler seed (`rowac.wasm`, `SEED_SHA256`) and Pure Rowa judge/promoter (`seed.rowa`, `sha256.rowa`)
├── src/                          # Self-hosted compiler, linker, and tooling (23 modules, Layer 0 -> Layer 7 unidirectional DAG)
│   ├── diag.rowa                 # Layer 0: Span, Diag effect, demangler
│   ├── frontend/                 # Layer 1: Surface AST, shared lexer primitives, parser
│   │   ├── syntax.rowa
│   │   └── parser.rowa
│   ├── infer/                    # Layer 2: Row-polymorphic type/effect inference and soundness checks
│   │   ├── types.rowa            #   Type/row AST, O(1) Union-Find unifier, generic AST functors
│   │   ├── exhaustiveness.rowa   #   Pattern inference, Maranget exhaustiveness
│   │   ├── spawn_check.rowa      #   Two-layer effect flow, static 1-shot `spawn` fiber linearity
│   │   └── engine.rowa           #   Expression, trait, rigid op-polymorphic handler, Rank-2 region, and SCC inference engine
│   ├── wit/                      # Layer 3: WIT frontend and module DAG loader
│   │   ├── idl.rowa              #   `.wit` parser, world resolver, effect synthesizer
│   │   └── loader.rowa           #   Path normalization (`<dir>/mod.rowa`), `pub import` hygiene, acyclic DAG loader
│   ├── core/                     # Layer 4: Canonical minimal Core IR (`CoreExpr`, `PrimOp`) and Lean bridge serializer
│   │   ├── ir.rowa               #   Typed primitives, canonical type/row keys, Core AST
│   │   └── lower.rowa            #   Concrete & structural trait desugaring, Leijen slack elimination, deterministic Core JSON (`dump-core`)
│   ├── codegen/                  # Layer 5: Low IR, CPS, optimization, WasmGC, WASI 0.3, and Component binary engine
│   │   ├── ir.rowa               #   Backend-confined `LowExpr` (`LTailLoop`/`LJump`) and typed `LowRtOp`
│   │   ├── wasm.rowa             #   Core WebAssembly 3.0 binary encoder
│   │   ├── component.rowa        #   Component Model Canonical ABI encoder
│   │   ├── compose.rowa          #   `rowac compose` component binary linker
│   │   ├── cps.rowa              #   3-tier selective CPS + prompts
│   │   ├── layout.rowa           #   Lossless 32-bit `Int` boxing and Persistent Append-Owning Slice WasmGC layouts
│   │   ├── inline.rowa           #   General immediate-lambda beta-inliner, `match` simplifier, tail-recursion-to-loop pass
│   │   ├── wasi.rowa             #   WASI 0.3 `waitable-set` scheduler, symmetric polymorphic `Stream<a>`, Canonical ABI lift/lower
│   │   └── emit.rowa             #   Core Wasm 3.0 expression emitter, top-level compile driver
│   ├── tools/                    # Layer 6: Developer tooling
│   │   ├── fmt.rowa              #   Comment-preserving, idempotent formatter (`rowac fmt`)
│   │   └── lsp.rowa              #   LSP 3.17 server (`rowac lsp`)
│   └── cli.rowa                  # Layer 7: `world "wasi:cli/command@0.3.0"` entrypoint
├── std/                          # Self-contained standard library (6-layer unidirectional DAG; public entrypoints: "std", "std/encoding/json", "std/wasi", "std/wasi/http", "std/wasi/mock"; raw intrinsics confined to `std/`, leaving only 5 Rank-2 primitives `runSt`/`refNew`/`refGet`/`refSet`/`asyncScope` in core scope)
│   ├── mod.rowa                  #   "std" re-export entrypoint
│   ├── trait/                    #   Layer 1: Pure contracts (`cmp.rowa`, `hash.rowa`, `fmt.rowa`: `Eq`/`Ord` resolving `==`/`!=` and `<`/`<=`/`>`/`>=` [single Wasm instructions for primitives], `Hash`, `Display`, `Debug`; auto-derived `Eq`/`Ord`/`Hash`/`Debug` for closed records, tuples, and possibly-empty structural variants)
│   ├── prim/                     #   Layer 2: 1-type-1-file scalar impls (`unit.rowa`, `bool.rowa`, `int.rowa`, `float.rowa`, `char.rowa`)
│   ├── control/                  #   Layer 3: Control and coinductive loops (`fail.rowa`, `option.rowa`, `result.rowa`, `loop.rowa`)
│   ├── collections/              #   Layer 4: Method-only collections (`array.rowa`, `bytes.rowa`, `string.rowa`, unified `map.rowa`, `set.rowa`)
│   ├── encoding/                 #   Layer 5: Data encodings (`json.rowa` — "std/encoding/json")
│   └── wasi/                     #   Layer 6: WASI 0.3 (`mod.rowa` — "std/wasi", `async.rowa`, `cli.rowa`, `clocks.rowa` [monotonic/system clocks, async `sleepMs`/`sleepNs`], `fs.rowa`, `http.rowa` — "std/wasi/http", `random.rowa` [CSPRNG `randomBytes`/`randomU64`], `mock.rowa` — "std/wasi/mock" [virtual clocks, seeded PRNG, virtual CLI/stdio, in-memory FS, mock HTTP & chaos fault injection], `wit/*.wit` [vendored WASI 0.3 WIT definitions])
├── examples/                     # Showcase, algebraic-effect & model-checking patterns, WASI 0.3 HTTP service + middleware, webapp examples
└── tests/                        # 100% Pure Rowa verification suite (executed in parallel by `nix/checks.nix`)
    ├── unit/                     #   Language, standard library, and `std/wasi/mock` unit tests (`rowac test`)
    ├── compiler/                 #   In-memory effect-mocked negative soundness (51 cases), module boundary, and formatter checks
    └── e2e/                      #   Live WASI 0.3 CLI, concurrent fibers, composed component virtualization, HTTP client, and LSP stdio checks
```
