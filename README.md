# rowa

> 日本語: [`README.ja.md`](./README.ja.md) | Philosophy: [`PHILOSOPHY.md`](./PHILOSOPHY.md) | Language: [`docs/language/model.md`](./docs/language/model.md) | Stdlib: [`docs/stdlib.md`](./docs/stdlib.md) | Verification: [`docs/verification.md`](./docs/verification.md) | Docs: [`docs/documentation.md`](./docs/documentation.md) | Agents: [`AGENTS.md`](./AGENTS.md)

Self-hosted language unifying data structures and direct-style algebraic effects under Scoped Row Polymorphism, compiling directly to Pure Core WebAssembly 3.0 (`WasmGC` + `Exception Handling` + `Tail Calls`) and WebAssembly Component Model / WASI 0.3 (`@0.3.0`) components.

## Model

| Axis | Construct | Row / WIT Form | Wasm 3.0 / Component Form |
|---|---|---|---|
| **Product (`AND`)** | Records `{ a, b }`, tuples `(a, b)`, nominal `type {...}` / `type (...)`, WIT `record` / `flags` | `{ a: Int, b: String \| r }` | Canonical WasmGC `struct` + Canonical ABI |
| **Sum (`OR`)** | Open variants `#ok(x)`, nominal `type [...]`, WIT `variant` / `enum` / `result` | `[ #err(String) \| #ok(a) \| r ]` | WasmGC `sub (struct i32)` + `sub final` |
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
├── docs/                         # Domain philosophies and trust boundary (language/{model,data,typing}, stdlib, verification, documentation)
├── proof/                        # Zero-`sorry` Lean 4 metatheory, type-locked TCB manifest (`Boundary.lean`), and zero-trust Core IR verifier
├── bootstrap/                    # WASI 0.3 compiler seed (`rowac.wasm`, `SEED_SHA256`) and Pure Rowa judge/promoter (`seed.rowa`)
├── src/                          # Self-hosted compiler, linker, and tooling (27 modules, Layer 0 -> Layer 7 unidirectional DAG)
│   ├── diag.rowa                 # Layer 0: Span, Diag effect, demangler
│   ├── frontend/                 # Layer 1: Surface AST, shared lexer primitives, parser
│   │   ├── syntax.rowa
│   │   └── parser.rowa
│   ├── infer/                    # Layer 2: Row-polymorphic type/effect inference and soundness checks
│   │   ├── types.rowa            #   Type/row AST, O(1) Union-Find unifier, generic AST functors
│   │   ├── exhaustiveness.rowa   #   Pattern inference, Maranget exhaustiveness
│   │   ├── spawn_check.rowa      #   Two-layer effect flow, static 1-shot `spawn` fiber linearity
│   │   ├── expr.rowa             #   Expression, call, Rank-2 region, and handler inference
│   │   └── engine.rowa           #   Trait solver, rigidity checks, and module SCC inference engine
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
│   │   ├── inline.rowa           #   General immediate-lambda beta-inliner, tail-resumptive handler specializer, `match` simplifier, tail-recursion-to-loop pass
│   │   ├── runtime.rowa          #   WasmGC fibers, `$StreamQueue`/`$TaskCell` channels, `waitable-set` scheduler
│   │   ├── abi.rowa              #   Canonical ABI marshalling and lazy host boundary bridges
│   │   ├── wasi.rowa             #   Polymorphic channel & WIT host op dispatch and reachability analysis
│   │   ├── emit.rowa             #   Pure Core Wasm 3.0 expression emitter and module builder
│   │   └── world.rowa            #   WASI 0.3 Component Model top-level builder
│   ├── tools/                    # Layer 6: Developer tooling
│   │   ├── fmt.rowa              #   Comment-preserving, idempotent formatter (`rowac fmt`)
│   │   └── lsp.rowa              #   LSP 3.17 server (`rowac lsp`)
│   └── cli.rowa                  # Layer 7: `world "wasi:cli/command@0.3.0"` entrypoint
├── std/                          # Pure-Rowa standard library over 48 single-use Wasm primitives (unidirectional DAG + on-demand loading)
│   ├── mod.rowa                  #   "std" re-export entrypoint
│   ├── trait/                    #   Layer 1: Core trait contracts (`cmp.rowa`, `fmt.rowa` — `Eq`, `Ord`, `Display`, `Debug`)
│   ├── prim/                     #   Layer 2: Primitive implementations (`unit.rowa`, `bool.rowa`, `bytes.rowa`, `string.rowa`, `int.rowa`, `float.rowa`, `char.rowa`)
│   ├── control/                  #   Layer 3: Control, scoped regions, and cleanup (`fail.rowa`, `option.rowa`, `result.rowa`, `loop.rowa`, `st.rowa`, `state.rowa`, `reader.rowa`)
│   ├── collections/              #   Layer 4: Persistent collections (`array.rowa`, `bytes.rowa`, `string.rowa`, `deque.rowa`, `map.rowa`, `set.rowa`)
│   ├── encoding/                 #   Layer 5a: Frozen RFC data formats (`hex.rowa`, `base64.rowa`, `json.rowa`)
│   ├── crypto/                   #   Layer 5b: Pure-Rowa ARX cryptography and hashing (`subtle.rowa`, `sha256.rowa`, `hmac.rowa`, `hkdf.rowa`, `chacha20poly1305.rowa`)
│   └── wasi/                     #   Layer 6: Thin WASI 0.3 bindings and pure virtualization kit (`async`, `cli`, `clocks`, `fs`, `http`, `sockets`, `random`, `mock`, `wit/*.wit`)
├── examples/                     # Showcase, algebraic-effect & model-checking patterns, WASI 0.3 HTTP service + middleware, webapp examples
└── tests/                        # 100% Pure Rowa verification suite (executed in parallel by `nix/checks.nix`)
    ├── unit/                     #   Language, standard library, and `std/wasi/mock` unit tests (`rowac test`)
    ├── compiler/                 #   In-memory effect-mocked negative soundness, module boundary, and formatter checks
    └── e2e/                      #   Live WASI 0.3 CLI, sockets, concurrent fibers, composed component virtualization, HTTP, and LSP stdio checks
```
