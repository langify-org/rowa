# Contributing

> 日本語: [`CONTRIBUTING.ja.md`](./CONTRIBUTING.ja.md) | Overview & Usage: [`README.md`](./README.md) | Philosophy: [`PHILOSOPHY.md`](./PHILOSOPHY.md)

Repository architecture, development workflow, and self-hosting verification guide for `langify-org/rowa` (shared source of truth for human contributors and AI agents; `AGENTS.md` symlinks to `CONTRIBUTING.ja.md`). Run commands inside `nix develop --command ...`.

## Structure

```text
.
├── flake.nix                     # Entrypoint for `lib` (Nix build/packaging), `packages` (`rowa`, `rowac`), `overlays`, `templates`, `apps`, and `checks.*`
├── nix/                          # Declarative build system and verification DAG (`lib.nix`, `sources.nix`, `rowac.nix`, `rowa.nix`, `stages.nix`, `checks.nix`)
├── templates/                    # `nix flake init -t` starters (`default` CLI, `http-service` WASI 0.3 HTTP)
├── docs/                         # Domain designs and trust boundary (language/{model,data,typing}, stdlib, tooling, verification, documentation)
├── proof/                        # Zero-`sorry` Lean 4 metatheory, type-locked TCB manifest (`Boundary.lean`), and zero-trust Core IR verifier
├── bootstrap/                    # WASI 0.3 compiler seed (`rowac.wasm`, `SEED_SHA256`) and Pure Rowa judge/promoter (`seed.rowa`)
├── src/                          # Self-hosted compiler, linker, and tooling (29 modules, Layer 0 -> Layer 7 unidirectional DAG)
│   ├── diag.rowa                 # Layer 0: Span, Diag effect, demangler
│   ├── frontend/                 # Layer 1: Surface AST, shared lexer primitives, parser
│   │   ├── syntax.rowa
│   │   └── parser.rowa
│   ├── infer/                    # Layer 2: Row-polymorphic type/effect inference and soundness checks
│   │   ├── types.rowa            #   Type/row AST, O(1) Union-Find unifier, generic AST functors
│   │   ├── exhaustiveness.rowa   #   Pattern inference, Maranget exhaustiveness
│   │   ├── spawn_check.rowa      #   Two-layer effect flow, static 1-shot `spawn` fiber linearity
│   │   ├── resource_check.rowa   #   Strict linear WIT `resource` ownership & multi-shot boundary checker
│   │   ├── expr.rowa             #   Expression, call, Rank-2 region, and handler inference
│   │   └── engine.rowa           #   Trait solver, rigidity checks, and module SCC inference engine
│   ├── wit/                      # Layer 3: WIT frontend and module DAG loader
│   │   ├── idl.rowa              #   `.wit` parser, world resolver, effect synthesizer
│   │   └── loader.rowa           #   `ROWA_PATH` / path normalization (`<dir>/mod.rowa`), `pub import` hygiene, acyclic DAG loader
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
│   │   ├── lsp.rowa              #   LSP 3.17 server (`rowac lsp`)
│   │   └── runner.rowa           #   `HostExec` effect and unhandled-WIT-import capability planner (`rowa`)
│   └── cli.rowa                  # Layer 7: `world "wasi:cli/command@0.3.0"` entrypoint (`rowac` & `rowa`)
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
    ├── unit/                     #   Language, standard library, and `std/wasi/mock` unit tests (`rowa test`)
    ├── compiler/                 #   In-memory negative soundness, `ROWA_PATH`, module boundary, and formatter checks
    └── e2e/                      #   Live WASI 0.3 CLI, sockets, concurrent fibers, composed component virtualization, HTTP, and LSP stdio checks
```

## References

Consult and update the single canonical source for each concern without duplicating rules across files.

- **Root philosophy**: [`PHILOSOPHY.md`](./PHILOSOPHY.md) (日本語: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md))
- **Language**: [`docs/language/model.md`](./docs/language/model.md), [`data.md`](./docs/language/data.md), [`typing.md`](./docs/language/typing.md) (日本語: [`model.ja.md`](./docs/language/model.ja.md), [`data.ja.md`](./docs/language/data.ja.md), [`typing.ja.md`](./docs/language/typing.ja.md))
- **Standard library**: [`docs/stdlib.md`](./docs/stdlib.md) (日本語: [`docs/stdlib.ja.md`](./docs/stdlib.ja.md))
- **Tooling and execution boundary**: [`docs/tooling.md`](./docs/tooling.md) (日本語: [`docs/tooling.ja.md`](./docs/tooling.ja.md))
- **Verification and trust boundary**: [`docs/verification.md`](./docs/verification.md) (日本語: [`docs/verification.ja.md`](./docs/verification.ja.md), type lock: [`proof/Boundary.lean`](./proof/Boundary.lean))
- **Documentation**: [`docs/documentation.md`](./docs/documentation.md) (日本語: [`docs/documentation.ja.md`](./docs/documentation.ja.md))
- **Canonical specification**: The executable code and proofs in `src/`, `std/`, `tests/`, and `proof/`, plus module-top design comments

## Approach

- As stated under Evolving Surface in `docs/language/model.md`, surface syntax, APIs, and internal implementation tactics are open to simplification whenever practice exposes friction or redundancy.
- Respect the unidirectional dependency DAGs shown above (`src/` Layer 0 -> 7, `std/` 6-layer DAG, `proof/` Lean 4 metatheory and Core IR verifier) with zero upward back-references or cycles.
- Confine raw compiler intrinsics strictly inside `std/`, isolate backend control and runtime operations inside `src/codegen/`, and keep general optimization passes independent of standard library symbol names.
- Synchronize module-top rationale comments (Why, memory invariants, Lean theorem correspondence) whenever changing non-obvious mechanisms, and follow `docs/documentation.md` when editing Markdown files.
- Keep all compiler, tooling, test, and build logic purely in Rowa (on Wasmtime WASI 0.3) and declarative Nix (`flake.nix` + `nix/`), introducing no ad-hoc shell or external scripting runtimes.

## Verification

### Day-to-Day Checks

Inside `nix develop` (or `direnv`), the pure compiler `rowac` (`nix/rowac.nix`) and developer runner `rowa` (`nix/rowa.nix`) are available on `PATH`. Because `rowac` executes the promoted seed (`bootstrap/rowac.wasm`), edits under `src/` and `std/` take effect globally upon promotion.

- `rowac check src/cli.rowa`: Type- and effect-check the full compiler
- `rowac dump-core <entry.rowa> [-o <out.json>]`: Emit canonical deterministic Core IR JSON
- `rowa test tests/unit`: Run unit tests (or pass `tests/unit/<file>.rowa`)
- `rowa run tests/compiler/soundness.rowa`: Run in-memory negative soundness, `ROWA_PATH`, and module encapsulation checks
- `rowac fmt`: Format all `.rowa` files idempotently across the repository

### Full Promotion and Verification

Seed invariants are documented at the top of `bootstrap/seed.rowa`, and the declarative build/verification DAG lives under `nix/`. Entering `nix develop` / `direnv` links `.git/hooks/pre-commit` (`nix flake check`), and `nix run .#sync-wit` syncs vendored WASI 0.3 `.wit` definitions from Nix-pinned Wasmtime.

1. `nix run .#promote`: Verifies `stage2` across all parallel checks and the 3-stage fixed point (`stage2.wasm == stage3.wasm`) before updating `bootstrap/rowac.wasm` and `SEED_SHA256`
2. `nix flake check`: Evaluates and runs all 12 parallel checks (`seed`, `proof`, `certify`, `conformance`, `wit`, `fmt`, `unit`, `compiler`, `wasi`, `http`, `lsp`, `downstream`), returning immediately from the Nix store for unchanged inputs
