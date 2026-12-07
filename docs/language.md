# Language Philosophy

> 日本語: [`language.ja.md`](./language.ja.md) | Root Philosophy: [`../PHILOSOPHY.md`](../PHILOSOPHY.md)

Defines the invariants specific to the Rowa (**Row** + **Wa**sm) programming language and the surface areas open to refinement.

## Invariant Core

### Row Unification of Data and Computation

Unifies product types (records, tuples), sum types (open variants), and computational effects under a single primitive: **Scoped Row Polymorphism** (`Row`).

- Introduces no single-purpose control keywords (`async`/`await`, `try`/`catch`, `yield`, `?`) and zero function coloring.
- Expresses error propagation, dependency injection, generators, and async suspension uniformly via direct-style calls and `handle ... with`.
- Combines polymorphic effect inference with explicit contracts (`/ {}`, `/ { E }`, `/ { E | r }`) and automatic call-site sub-effecting.

### WIT External Boundaries

Declares every boundary with the host, OS, or sibling components in standard **`.wit` (WebAssembly Interface Types)**.

- Provides no ad-hoc FFI (`extern fn`, `extern effect`) and no ambient host authority.
- Compiles pure modules to freestanding Pure Core WebAssembly 3.0 and `world` roots to standards-compliant WebAssembly Components.

### Pure Effect Mockability

Treats external capabilities as ordinary algebraic effects rather than privileged host syscalls.

- Maps WIT `import` symmetrically to `effect` and WIT `export` to implementation.
- Enables deterministic in-memory unit testing of clocks, filesystems, and HTTP handlers via `handle ... with` with zero host runtime.

### Mechanized Soundness

Guarantees type and effect safety through machine-checked proofs and deterministic self-hosting.

- Proves type preservation, progress, pure effect safety, Rank-2 region isolation, and fiber linearity in Lean 4 (`Rowa/Soundness.lean`).
- Maintains the compiler in Rowa itself at a bit-for-bit 3-stage self-hosting fixed point (`stage2.wasm == stage3.wasm`).

## Evolving Surface

- **Surface and module ergonomics**: `import` syntax, visibility rules, entrypoint and package conventions
- **WIT mapping and stdlib APIs**: Primitive/resource representation details and `std/` combinators
- **Compilation and runtime representation**: CPS, exception, and WasmGC memory layouts and optimization passes
