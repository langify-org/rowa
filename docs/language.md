# Language Philosophy

> 日本語: [`language.ja.md`](./language.ja.md) | Root Philosophy: [`../PHILOSOPHY.md`](../PHILOSOPHY.md)

Defines the invariants specific to the Rowa (**Row** + **Wa**sm) programming language and the surface areas open to refinement.

## Invariant Core

### Row Unification of Data and Computation

Unifies product types (records, tuples), sum types (open variants), and computational effects under a single primitive: **Scoped Row Polymorphism** (`Row`).

- Introduces no single-purpose control keywords (`while`/`for`/`break`/`continue`, `async`/`await`, `try`/`catch`, `yield`, `?`) and zero function coloring.
- Expresses iteration solely through functions: coinductive combinators (`Step<s, a> { Next(s), Done(a) }`, `loop`), `Array` methods, and user-defined higher-order combinators compile to zero-allocation Wasm loops and tail calls.
- Expresses error propagation, cross-closure early exit (0-shot `Break<a>`), dependency injection, generators, and async suspension uniformly via direct-style calls and `handle ... with`. Lexically scoped `let mut` declared inside a multi-shot `handle` is branch-local (restored on each `resume`), whereas `let mut` declared outside `handle` persists across branches.
- Combines polymorphic effect inference with explicit contracts (`/ {}`, `/ { E }`, `/ { E | r }`) and automatic call-site sub-effecting; type variables and row variables in explicit signatures and operation-polymorphic `effect` handler clauses act as rigid parametric contracts (a body cannot instantiate a polymorphic parameter to a concrete type, widen a rigid effect row variable, or leak a skolem).

### WIT External Boundaries

Declares every boundary with the host, OS, or sibling components in standard **`.wit` (WebAssembly Interface Types)**.

- Provides no ad-hoc FFI (`extern fn`, `extern effect`) and no ambient host authority.
- Compiles pure modules to freestanding Pure Core WebAssembly 3.0 and `world` roots to standards-compliant WebAssembly Components.

### Pure Effect Mockability

Treats external capabilities as ordinary algebraic effects rather than privileged host syscalls.

- Maps WIT `import` symmetrically to `effect` and WIT `export` to implementation.
- Enables deterministic in-memory testing of clocks, RNG, CLI/stdio, filesystems, and HTTP handlers via `handle ... with` (using `"std/wasi/mock"`) or link-time component virtualization via `rowac compose` with zero host authority.

### Mechanized Soundness and Compiler Bridge

Guarantees type and effect safety through machine-checked proofs, Core IR translation validation, differential conformance against a Lean reference evaluator, and deterministic self-hosting.

- Proves preservation, progress, pure effect safety, and `SpawnSafe` in Lean 4 across a 5-layer unidirectional DAG (`proof/{Row,Syntax,Step,Typing,Soundness}.lean`, `0 sorry`) for the core scoped row-polymorphic calculus (records, variants, open/rigid effect rows, parametric substitution), outer-delimited deep effect handlers (0/1/multi-shot), and Rank-2 `St<h>` & `AsyncScope<h>` region isolation with concurrent fiber interleaving.
- Connects `rowac dump-core` (`src/core/`) directly to the Lean 4 checker and Freer-monad delimited-continuation reference evaluator (`proof/{Bridge,Check,Eval,Certify}.lean`, `rowa-certify`), continuously certifying all functions of `rowac` itself (`checks.certify`) and verifying differential conformance against Wasmtime (`checks.conformance`).
- Maintains the compiler in Rowa itself, verifying WasmGC binary emission and WIT Canonical ABI lowering/lifting via a bit-for-bit 3-stage self-hosting fixed point (`stage2.wasm == stage3.wasm`) and the Wasmtime E2E test suite.

## Evolving Surface

- **Surface and module ergonomics**: Enum-scoped constructor imports and explicit re-exports (`import` / `pub import { Symbol, Enum(..) } from "..."`) with module-wide wildcards (`..`) forbidden, directory entrypoint resolution `<dir>/mod.rowa` (`"std"`, `"std/wasi"`, `"./pkg"`), dot-methods alongside static associated functions `Type.fn(...)`, `==` / `!=` and `<` / `<=` / `>` / `>=` resolving through `Eq` and `Ord` traits across all implementing types (compiling primitive comparisons to single Wasm instructions), and backtick template strings (`` `...${expr}...` ``) resolved uniformly via `Display`
- **WIT mapping and stdlib APIs**: Primitive/resource representation details, the 6-layer unidirectional DAG behind the public entrypoints (`"std"`, `"std/encoding/json"`, `"std/wasi"`, `"std/wasi/http"`, `"std/wasi/mock"`), confining raw compiler intrinsics strictly inside `std/` so only the 5 Rank-2 region-skolem primitives (`runSt`, `refNew`, `refGet`, `refSet`, `asyncScope`) remain in core scope, `std/wasi/` providing `clocks`, `random`, `async`, `cli`, `fs`, `http`, and the standard virtualization & chaos fault-injection kit `mock` (`withVirtualClock`, `withSeededRng`, `withVirtualCli`, `withVirtualStdio`, `withMemFs`, `withMockHttp`), method-only APIs with zero C-style prefix wrappers for unified `Map<k, v>`, `Set<k>`, and iteration combinators (`Step<s, a>`, `Break<a>`, `Array`), and `Display` / `Debug` traits (using `${x.debug()}` for quoted structural inspection) plus automatic structural derivation of `Eq`, `Ord`, `Hash`, and `Debug` for closed records, tuples, and possibly-empty structural variants whose fields/payloads implement the trait
- **Compilation and runtime representation**: Clean separation between canonical minimal Core IR (`src/core/`) and backend-confined Low IR (`src/codegen/ir.rowa`), CPS, exception (`try_table`), WasmGC memory layouts including lossless 32-bit `Int` boxing and unified in-memory WasmGC `Stream<a>` / `Future<a>` channels with lazy Component Model `canon stream.*` / `canon future.*` bridging strictly at unhandled WIT boundaries, and general immediate-lambda beta-inlining, case-of-known-constructor `match` simplification, and self-tail-recursion-to-loop lowering without hardcoded stdlib names
