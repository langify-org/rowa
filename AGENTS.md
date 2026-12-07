# AGENTS.md — Engineering Playbook for `langify-org/rowa`

## 1. Single Source of Truth & Code-as-Spec

Before making architectural changes, read [`PHILOSOPHY.md`](./PHILOSOPHY.md) (or [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)). Every artifact in this repository has one distinct role — never duplicate rules across multiple markdown files:

- **Why (`PHILOSOPHY.md`)**: Rowa's three core pillars (Row unification without function coloring, WIT-native external boundaries, and algebraic-effect pure testability + mechanized soundness).
- **What & How (`src/` & `std/`)**: **The code itself is the language and compiler specification.** Do not create standalone prose `SPEC` files that drift from implementation. Keep module-top header comments in `src/**/*.rowa` crisp with the *why* (key invariants, memory layouts, and corresponding Lean 4 theorem names), and keep code self-explanatory and DRY.
- **Formal Semantics (`Rowa/Soundness.lean`)**: Machine-checked Lean 4 proofs (`0 sorry`) of type/effect preservation, progress, pure effect safety, Rank-2 region isolation, and `spawn` fiber linearity.

## 2. Evolving the Language vs. Preserving the Core

- **Preserve the 3 Core Pillars**: Do not introduce ad-hoc function-coloring syntax (`async`/`await`, `try`/`catch`, `yield`, `?`), non-WIT host FFI (`extern fn`/`extern effect`), or Node.js/JS runtime dependencies in the compiler or test suite.
- **Proactively Improve Methodology**: Surface ergonomics (`import` forms, module/entrypoint conventions, WIT mapping details, stdlib combinators, compiler passes) are **not frozen**. When writing or refactoring Rowa code exposes boilerplate or friction, point it out and propose cleaner designs to the user.

## 3. Strict Acyclic Compiler DAG (`tree src/`)

`src/` is organized as a strict 1-level downward DAG (`Layer 0 -> Layer 6`):

`std.rowa` (0) $\to$ `frontend/` (1) $\to$ `infer/` (2) $\to$ `wit/` (3) $\to$ `codegen/` (4) & `tools/` (5) $\to$ `cli.rowa` (6)

- Cross-directory imports must always flow strictly downward (never import an upper layer from a lower layer, and never introduce circular module imports).
- Format all Rowa files with `./bin/rowac fmt`.

## 4. Development & Verification Workflow

Run all build, test, and proof commands inside `nix develop --command ...`:

- **Fast Inner Loop (seconds)**:
  - `./bin/rowac check src/cli.rowa` — type- & effect-check the entire compiler DAG
  - `./bin/rowac test tests/<file>.rowa` — run targeted unit tests
  - `./bin/rowac fmt src std examples tests` — format Rowa sources idempotently
- **Pre-Commit Verification Gates** (required whenever `src/`, `std/`, or `Rowa/` changes):
  1. `./bootstrap/bump_seed.sh` — verify the 3-stage self-hosting fixed point (`stage2.wasm == stage3.wasm` bit-for-bit SHA-256 identity) and update `bootstrap/rowac.wasm`
  2. `lake build Rowa.Soundness` — verify `0 sorry` mechanized soundness in Lean 4
  3. `./tests/run_tests.sh` — run the full E2E, negative soundness, WASI 0.3 / `wasmtime`, `rowac compose`, LSP, and `rowac fmt --check` suite
