# Philosophy

> 日本語: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)

Defines the boundary between Rowa's (**Row** + **Wa**sm) invariant core and its evolving design surface.

## Invariant Core

### 1. Row Unification of Data and Computation

Unifies product types (records, tuples), sum types (open variants), and computational effects under a single primitive: **Scoped Row Polymorphism** (`Row`).

- Introduces no single-purpose control keywords (`async`/`await`, `try`/`catch`, `yield`, `?`) and zero function coloring.
- Expresses error propagation, dependency injection, generators, and async suspension uniformly via direct-style calls and `handle ... with`.
- Combines polymorphic effect inference with explicit contracts (`/ {}`, `/ { E }`, `/ { E | r }`) and automatic call-site sub-effecting.

### 2. WIT External Boundaries

Declares every boundary with the host, OS, or sibling components in standard **`.wit` (WebAssembly Interface Types)**.

- Provides no ad-hoc FFI (`extern fn`, `extern effect`) and no ambient host authority.
- Compiles pure modules to freestanding Pure Core WebAssembly 3.0 and `world` roots to standards-compliant WebAssembly Components.

### 3. Pure Effect Testability and Formal Soundness

Treats external capabilities as ordinary algebraic effects backed by mechanized proofs.

- **Zero-host mockability**: Maps WIT `import` to `effect` and WIT `export` to implementation so any component can be unit-tested purely in memory via `handle ... with`.
- **Mechanized soundness**: Backs type preservation, progress, pure effect safety, region isolation, and fiber linearity with Lean 4 proofs (`Rowa/Soundness.lean`) and a deterministic self-hosted compiler (`src/`).

## Evolving Design Surface

Concrete mechanisms serving the core above are working hypotheses, refined whenever coding exposes friction or boilerplate.

- **Surface and module ergonomics**: `import` syntax, visibility rules, entrypoint and package conventions
- **WIT mapping and stdlib APIs**: Primitive/resource type-mapping details and `std/` combinators
- **Compilation strategy**: CPS, exception, and WasmGC memory layouts and optimizations
- **Code as specification**: Maintains no separate prose spec files; the layered compiler (`src/`), module-top invariant docblocks, and `Rowa/Soundness.lean` are the specification
