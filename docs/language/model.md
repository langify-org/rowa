# Language Model

> 日本語: [`model.ja.md`](./model.ja.md) | Root Philosophy: [`../../PHILOSOPHY.md`](../../PHILOSOPHY.md) | Data & Nominalization: [`data.md`](./data.md) | Typing & Semantics: [`typing.md`](./typing.md)

Defines the invariants specific to the Rowa (**Row** + **Wa**sm) programming language and the surface areas open to refinement.

## Invariant Core

### Row Unification of Data and Computation

Unifies product types (records, tuples), sum types (open variants), and computational effects under a single primitive: **Scoped Row Polymorphism** (`Row`).

- Introduces no single-purpose control keywords (dedicated loops, `async`/`await`, `try`/`catch`, `yield`, `?`); iteration, early exit, error handling, dependency injection, and async suspension all reduce to direct-style functions and the dual primitives `handle ... with` (effect-row introduction) and `mask<E>` (1-level effect-row restriction).
- Pairs anonymous open `Row` types orthogonally with single-keyword nominal `type` declarations (and transparent `type alias` bindings) across bracket shapes `()` / `{}` / `[]`, gaining recursion, encapsulation, and fixed layouts without expanding the core calculus ([`data.md`](./data.md)).
- Positions lexically scoped mutable state (`let mut`) type-theoretically as a private scoped-state instance of `handle` + `mask` — statically sound across multi-shot handler resumptions and concurrent fiber boundaries — while lowering uncaptured bindings directly to unboxed Wasm locals at runtime.

### WIT External Boundaries

Declares every boundary with the host, OS, or sibling components in standard **`.wit` (WebAssembly Interface Types)**.

- Provides no ad-hoc FFI (`extern fn`, `extern effect`) and no ambient host authority.
- Compiles pure modules directly to freestanding Pure Core WebAssembly 3.0 and `world` roots to standards-compliant WebAssembly Components.
- Enforces strict linear ownership on WIT `resource` handles (`R` vs `Borrow<R>` and Rank-2 scoped `res.use(fn(r) => ...)`), statically rejecting forgotten drops, Use-After-Drop, Double-Drop, and holding owned handles across multi-shot effect resumptions without lifetime annotations.

### Pure Effect Virtualization

Treats external capabilities as ordinary algebraic effects rather than privileged host syscalls.

- Maps WIT `import` symmetrically to `effect` and WIT `export` to implementation, emitting host ABI glue strictly at unhandled external boundaries.
- Enables deterministic, zero-authority testing of clocks, randomness, stdio, filesystems, and network protocols by closing effects via `handle ... with` or link-time component composition.

### Mechanically Verified Soundness

Guarantees type and effect safety through machine-checked proofs, canonical IR verification, and deterministic self-hosting.

- Proves preservation, progress, and pure effect safety in Lean 4 (`0 sorry`) for the scoped row-polymorphic calculus, deep effect handlers, and concurrent region isolation.
- Connects the compiler's canonical minimal Core IR directly to a Lean 4 type checker and reference evaluator, continuously verifying whole-compiler translation validation and differential conformance against Wasmtime.
- Maintains the compiler and developer tooling in Rowa itself at a bit-for-bit 3-stage self-hosting fixed point (`stage2.wasm == stage3.wasm`).

## Evolving Surface

Working hypotheses simplified or replaced whenever practice exposes friction, provided the invariant core holds.

- **Surface syntax and module ergonomics**: `import` and visibility forms, operator and trait-derivation sugar, entrypoint and package layout conventions
- **Standard library and WIT mapping**: Primitive, resource, and async channel representation details, `std/` layering, and method API ergonomics
- **Intermediate representations and runtime strategy**: Compiler IR staging, CPS and exception lowering, WasmGC memory and channel layouts, and non-normative backend optimization passes (such as higher-order beta-inlining, lexical tail-resumptive handler specialization, and prefix-copy array append fusion)
