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
├── bootstrap/                    # Pure compiler seed (`rowac.wasm`, `SEED_SHA256`), seed judge/promoter (`seed.rowa`), and architecture lock (`arch.rowa`)
├── packages/                     # Pure-Rowa package workspace (linear DAG `std -> rowac -> rowa` on `ROWA_PATH=packages`)
│   ├── std/                      #   Package 0: Standard library over 95 single-use Wasm primitives (`"std"`, on-demand loading)
│   │   ├── mod.rowa              #     `"std"` public boundary
│   │   ├── trait/                #     Layer 1: Core and operator trait contracts (`cmp.rowa`, `fmt.rowa`, `ops.rowa`)
│   │   ├── control/              #     Layer 2: Control, scoped regions, and structured concurrency (`fail`, `option`, `result`, `loop`, `st`, `state`, `reader`, `async`)
│   │   ├── prim/                 #     Layer 3: Primitive and single-use scalar operator implementations (`ops`, `unit`, `bool`, `bytes`, `string`, `int`, `float`, `char`)
│   │   ├── collections/          #     Layer 4: Persistent collections (`array`, `bytes`, `string`, `deque`, `map`, `set`) and behavioral contracts (`{byteseq,deque,map,set}.spec.rowa`)
│   │   ├── encoding/             #     Layer 5: Frozen RFC data formats (`hex.rowa`, `base64.rowa`, `json.rowa`) and law contracts (`{hex,base64,json}.spec.rowa`)
│   │   ├── verify.rowa           #     Layer 5: Choice-Stream verification engine (`"std/verify"`: `Gen`, small-scope exhaustive + SplitMix64 random + shortlex shrinking)
│   │   ├── crypto/               #     Layer 6: Pure-Rowa ARX cryptography and hashing (`subtle`, `sha256`, `hmac`, `hkdf`, `chacha20poly1305`) and law contracts (`{subtle,sha256,hmac,hkdf,chacha20poly1305}.spec.rowa`)
│   │   └── wasi/                 #     Layer 7: Thin WASI 0.3 bindings and pure virtualization tree (`cli`, `clocks`, `random`, `fs`, `http`, `sockets`, `mock/*`, `wit/*.wit`)
│   ├── rowac/                    #   Package 1: Pure compiler, linker, and AST tooling (zero `HostExec`, sole seed target, Layer 0 -> 7 DAG)
│   │   ├── diag.rowa             #     Layer 0: Span, Diag effect, demangler
│   │   ├── frontend/             #     Layer 1: Surface AST (`syntax.rowa`) and parser (`parser.rowa`)
│   │   ├── infer/                #     Layer 2: Row-polymorphic inference, exhaustiveness, `spawn` & linear WIT `resource` checks (`types`, `exhaustiveness`, `spawn_check`, `resource_check`, `expr`, `engine`, `{types,exhaustiveness}.spec.rowa`)
│   │   ├── wit/                  #     Layer 3: `.wit` parser (`idl.rowa`) and on-demand `ROWA_PATH` module DAG loader (`loader.rowa`)
│   │   ├── core/                 #     Layer 4: Canonical minimal Core IR (`ir.rowa`), trait desugaring / Lean JSON bridge (`lower.rowa`), and lowering / effect-protocol contracts (`{lower,lower_model}.spec.rowa`)
│   │   ├── codegen/              #     Layer 5: Low IR, optimization, selective CPS, WasmGC, Canonical ABI, and Component linker (`ir`, `wasm`, `component`, `compose`, `cps`, `layout`, `inline`, `runtime`, `abi`, `wasi`, `emit`, `world`, `{cps,inline}.spec.rowa`)
│   │   ├── tools/                #     Layer 6: Formatter (`fmt.rowa`, `fmt.spec.rowa`), LSP 3.17 (`lsp.rowa`), `rowa run` harness synthesizer (`harness.rowa`), and spec-refinement harness synthesizer (`spec_verify.rowa`)
│   │   ├── mod.rowa              #     Layer 7a: `"rowac"` Compiler SDK boundary (zero `std/wasi` and zero `HostExec` imports)
│   │   └── main.rowa             #     Layer 7b: `rowac` WASI 0.3 CLI (`check`, `build`, `compose`, `dump-core`, `fmt`, `lsp`, `verify`)
│   └── rowa/                     #   Package 2: Least-privilege component runner (depends on `"rowac"` SDK, built by `rowac`)
│       ├── mod.rowa              #     `"rowa"` Runner SDK boundary (`HostExec` effect and unhandled-WIT-import capability planner)
│       └── main.rowa             #     `rowa` WASI 0.3 CLI (`run`, `serve`, `verify` only)
└── examples/                     # Showcase, algebraic-effect & model-checking patterns, WASI 0.3 HTTP service + middleware, webapp examples
```

## References

Consult and update the single canonical source for each concern without duplicating rules across files.

- **Root philosophy**: [`PHILOSOPHY.md`](./PHILOSOPHY.md) (日本語: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md))
- **Language**: [`docs/language/model.md`](./docs/language/model.md), [`data.md`](./docs/language/data.md), [`typing.md`](./docs/language/typing.md) (日本語: [`model.ja.md`](./docs/language/model.ja.md), [`data.ja.md`](./docs/language/data.ja.md), [`typing.ja.md`](./docs/language/typing.ja.md))
- **Standard library**: [`docs/stdlib.md`](./docs/stdlib.md) (日本語: [`docs/stdlib.ja.md`](./docs/stdlib.ja.md))
- **Tooling and execution boundary**: [`docs/tooling.md`](./docs/tooling.md) (日本語: [`docs/tooling.ja.md`](./docs/tooling.ja.md))
- **Verification and trust boundary**: [`docs/verification.md`](./docs/verification.md) (日本語: [`docs/verification.ja.md`](./docs/verification.ja.md), type lock: [`proof/Boundary.lean`](./proof/Boundary.lean))
- **Documentation**: [`docs/documentation.md`](./docs/documentation.md) (日本語: [`docs/documentation.ja.md`](./docs/documentation.ja.md))
- **Canonical specification**: The executable code and proofs in `packages/` and `proof/`, plus module-top design comments

## Approach

- As stated under Evolving Surface in `docs/language/model.md`, surface syntax, APIs, and internal implementation tactics are open to simplification whenever practice exposes friction or redundancy.
- Respect the unidirectional dependency DAGs shown above (`packages/` linear `std -> rowac -> rowa`, `packages/rowac/` Layer 0 -> 7, `packages/std/` unidirectional DAG, `proof/` Lean 4 metatheory and Core IR verifier) with zero upward back-references or cycles.
- Confine raw compiler intrinsics strictly inside `packages/std/`, isolate `HostExec` inside `packages/rowa/`, keep backend control and runtime operations inside `packages/rowac/codegen/`, and keep general optimization passes independent of standard library symbol names.
- Synchronize module-top rationale comments (Why, memory invariants, Lean theorem correspondence) whenever changing non-obvious mechanisms, and follow `docs/documentation.md` when editing Markdown files.
- Keep all compiler, tooling, structural verification, and build logic purely in Rowa (on Wasmtime WASI 0.3), declarative Nix (`flake.nix` + `nix/`), and Lean 4 (`proof/`), introducing no ad-hoc shell or external scripting runtimes.

## Verification

### Day-to-Day Checks

Inside `nix develop` (or `direnv`), the pure compiler `rowac` (`nix/rowac.nix`) and developer runner `rowa` (`nix/rowa.nix`) are available on `PATH`. Because `rowac` executes the promoted seed (`bootstrap/rowac.wasm`), edits under `packages/rowac/` and `packages/std/` take effect in `rowac` upon promotion.

- `rowac check packages/rowac/main.rowa`: Type- and effect-check the pure compiler
- `rowac check packages/rowa/main.rowa`: Type- and effect-check the runner CLI
- `rowac dump-core <entry.rowa> [...more.rowa] [-o <out.json>]`: Emit canonical deterministic Core IR JSON (deduplicating the shared module DAG across multiple entrypoints)
- `rowa run bootstrap/arch.rowa`: Run repository architecture, 95-intrinsic confinement, layer DAG, and bilingual doc-lock checks
- `rowac fmt`: Format all `.rowa` files idempotently across the repository
- `rowa verify [targets...]`: Check observational refinement of `*.spec.rowa` against sibling implementations (default target `.`, printing a shrunk counterexample on failure)

### Full Promotion and Verification

Seed invariants are documented at the top of `bootstrap/seed.rowa`, and the declarative build/verification DAG lives under `nix/`. Entering `nix develop` / `direnv` links `.git/hooks/pre-commit` (`nix flake check`), and `nix run .#sync-wit` syncs vendored WASI 0.3 `.wit` definitions from Nix-pinned Wasmtime.

1. `nix run .#promote`: Verifies `stage2` across all parallel checks and the 3-stage fixed point (`stage2.wasm == stage3.wasm`) before updating `bootstrap/rowac.wasm` and `SEED_SHA256`
2. `nix flake check`: Evaluates and runs all 10 parallel external-judge and boundary checks (`seed`, `arch`, `wit`, `fmt`, `proof`, `certify`, `conformance`, `verify`, `http`, `downstream`), returning immediately from the Nix store for unchanged inputs
