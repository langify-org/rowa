# Language Philosophy

> 日本語: [`language.ja.md`](./language.ja.md) | Root Philosophy: [`../PHILOSOPHY.md`](../PHILOSOPHY.md)

Defines the invariants specific to the Rowa (**Row** + **Wa**sm) programming language and the surface areas open to refinement.

## Invariant Core

### Row Unification of Data and Computation

Unifies product types (records, tuples), sum types (open variants), and computational effects under a single primitive: **Scoped Row Polymorphism** (`Row`).

- Introduces no single-purpose control keywords (`while`/`for`/`break`/`continue`, `async`/`await`, `try`/`catch`, `yield`, `?`) and zero function coloring.
- Expresses iteration solely through functions: coinductive combinators (`Step<s, a> { Next(s), Done(a) }`, `loop`), `Array` methods, and user-defined higher-order combinators compile to zero-allocation Wasm loops and tail calls.
- Expresses error propagation, cross-closure early exit (0-shot `Break<a>`), dependency injection, generators, and async suspension uniformly via direct-style calls and `handle ... with`.
- Combines polymorphic effect inference with explicit contracts (`/ {}`, `/ { E }`, `/ { E | r }`) and automatic call-site sub-effecting.

### WIT External Boundaries

Declares every boundary with the host, OS, or sibling components in standard **`.wit` (WebAssembly Interface Types)**.

- Provides no ad-hoc FFI (`extern fn`, `extern effect`) and no ambient host authority.
- Compiles pure modules to freestanding Pure Core WebAssembly 3.0 and `world` roots to standards-compliant WebAssembly Components.

### Pure Effect Mockability

Treats external capabilities as ordinary algebraic effects rather than privileged host syscalls.

- Maps WIT `import` symmetrically to `effect` and WIT `export` to implementation.
- Enables deterministic in-memory unit testing of clocks, RNG, filesystems, and HTTP handlers via `handle ... with` with zero host runtime.

### Mechanized Soundness

Guarantees type and effect safety through machine-checked proofs and deterministic self-hosting.

- Proves type preservation, progress, pure effect safety, Rank-2 region isolation, and fiber linearity in Lean 4 (`Rowa/Soundness.lean`).
- Maintains the compiler in Rowa itself at a bit-for-bit 3-stage self-hosting fixed point (`stage2.wasm == stage3.wasm`).

## Evolving Surface

- **Surface and module ergonomics**: Enum-scoped constructor imports and explicit re-exports (`import` / `pub import { Symbol, Enum(..) } from "..."`) with module-wide wildcards (`..`) forbidden, directory entrypoint resolution `<dir>/mod.rowa` (`"std"`, `"std/wasi"`, `"./pkg"`), dot-methods alongside static associated functions `Type.fn(...)`, `==` / `!=` and `<` / `<=` / `>` / `>=` resolving through `Eq` and `Ord` traits across all implementing types (compiling primitive comparisons to single Wasm instructions), and backtick template strings (`` `...${expr}...` ``) resolved uniformly via `Display`
- **WIT mapping and stdlib APIs**: Primitive/resource representation details, the 6-layer unidirectional DAG behind the public entrypoints (`"std"`, `"std/encoding/json"`, `"std/wasi"`, `"std/wasi/http"`), `std/wasi/` providing `clocks` (monotonic/system clocks, async `sleepMs` / `sleepNs`) and `random` (CSPRNG `randomBytes` / `randomU64`) alongside `async`, `cli`, `fs`, `http` (all pure-mockable via `handle ... with`), method-only APIs with zero C-style prefix wrappers for unified `Map<k, v>`, `Set<k>`, and iteration combinators (`Step<s, a>`, `Break<a>`, `Array`), and `Display` / `Debug` traits (using `${x.debug()}` for quoted structural inspection)
- **Compilation and runtime representation**: CPS, exception (`try_table`), WasmGC memory layouts, and general immediate-lambda beta-inlining, case-of-known-constructor `match` simplification, and self-tail-recursion-to-loop lowering without hardcoded stdlib names
