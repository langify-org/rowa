# Rowa Language & WIT Architecture Constitution

> 日本語版はこちら: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md) | Detailed Type & Compiler Specification: [`SPEC.md`](./SPEC.md) / [`SPEC.ja.md`](./SPEC.ja.md)

**rowa** (**Row** + **Wa**sm) is a row-polymorphic, algebraic-effect programming language designed as a **100% WIT-native WebAssembly Component language**.

Every design decision in this repository is governed by the following **7 Unbreakable Laws**. Any feature, syntax, or compiler change that violates these laws must be rejected.

---

## Law 1 — The Orthogonal Row Trinity (`AND` / `OR` / `DO`)

Rowa unifies data and computation under a single type-theoretic primitive: **Scoped Row Polymorphism** (`Row` + `unifyRow`).

| Axis | Construct | Underlying Row |
|---|---|---|
| **Product (`AND`)** | Structural records `{ a: Int, b: String }` & tuple sugar `(Int, String)` | `{ a: Int, b: String \| r }` |
| **Sum (`OR`)** | Structural variants `[ Ok(a) \| Err(e) \| r ]` & nominal `enum` ADTs | `[ Ok(a) \| Err(e) \| r ]` |
| **Computation (`DO`)** | Direct-style algebraic effects `Store.get(k)`, `handle ... with` | `/ { Store, Fail<e> \| r }` |

- **No single-purpose control-flow syntax**: Never introduce `?`, `try`/`catch`, `async`/`await`, or `yield` keywords.
  - Early error propagation is expressed via parameterized effects (`Fail<e>`) and boundary handlers (`tryOpt`, `tryResult`).
  - Generators, backtracking, and coroutines are expressed via general non-tail-resumptive and multi-shot `handle ... with` (`resume`).
- **Explicit Effect Contracts & Automatic Sub-Effecting**:
  - Functions may either let their effect row be inferred polymorphically or declare an explicit effect contract: closed (`/ {}`, `/ { Log, Db }`) or open (`/ { Log | r }`).
  - Closed contracts strictly reject any unlisted effect performed in the body (`unexpected effect '...'`), while call sites automatically sub-effect a narrower callee (`/ {}` or `/ { Log }`) into any broader caller row (`/ { Log, Db | r }`).

---

## Law 2 — 100% WIT-Only External Boundary & Native Component Composition

Rowa has **no `extern fn`**, **no `extern effect`**, and **no compiler-hardcoded host effects**.

- Every boundary between Rowa and the outside world (OS, CLI, filesystem, clocks, sockets, HTTP, host plugins, or other Wasm components) **must be declared in standard `.wit` (WebAssembly Interface Types)** files — including standard WASI 0.3 (`wasi:*@0.3.0`, vendored in `wit/deps/`).
- The compiler emits standards-compliant WebAssembly Components (`\0asm\x0d\0\x01\0`) when a `world` is declared (or freestanding Pure Core Wasm 3.0 modules otherwise), and composes upstream/downstream components natively via `./bin/rowac compose` while preserving nominal WIT `resource` equality (`(type (eq ...))`) with zero external Rust/`wac` linker or JS glue dependency.

---

## Law 3 — Symmetric WIT ⇄ Rowa Duality

WIT constructs and Rowa constructs are 1-to-1 duals with zero code-generation wrapper boilerplate:

- **WIT `import interface foo-bar`** $\iff$ **Rowa `effect FooBar`**
  - Operations are invoked in direct style (`FooBar.doWork(x)`), tracked in the caller's effect row (`/ { FooBar | e }`), and **mockable in pure unit tests using ordinary `handle { ... } with { FooBar.doWork(x) => resume(...) }`**.
- **WIT `export interface run`** $\iff$ **Rowa `pub impl Run { fn run() -> ... }`**
  - Implementing an exported WIT interface uses `pub impl <InterfaceName> { ... }`. A component world (such as `wasi:http/middleware@0.3.0`) may simultaneously `import` and `export` the same WIT interface (`Handler.handle_(req)` inside `pub impl Handler`).
- **WIT top-level `export foo: func(...)`** $\iff$ **Rowa `pub fn foo(...)`**.
- **1-to-1 Value & Type Mapping**:
  - `bool` $\iff$ `Bool`; `s8..u32` / `char` $\iff$ `Int`; `s64` / `u64` $\iff$ `Int64`; `f32` / `f64` $\iff$ `Float`; `string` $\iff$ `String`.
  - `list<u8>` $\iff$ `Bytes`; `list<t>` ($t \neq \text{u8}$) $\iff$ `Array<t>`.
  - `record { ... }` $\iff$ structural record `{ ... }`; `tuple<a, b>` $\iff$ `(a, b)`; `flags { a, b }` $\iff$ `{ a: Bool, b: Bool }`.
  - `variant` / `enum` $\iff$ `enum` (checked by Maranget exhaustiveness).
  - `option<t>` $\iff$ `Opt<t>`; `result<t, e>` $\iff$ `Result<t, e>` (always mapped 1-to-1 to `Result` values for composability across distinct error types and `future`/`stream` nesting; bridgeable to `Fail<e>` via `.orFail()`).
  - `resource r` / `borrow<r>` $\iff$ nominal opaque handle type `R` (with `MockR(Int)` branch for zero-host `handle` testing) and inherent resource methods.

---

## Law 4 — No Magic `main` Function or `main.rowa` File

Rowa treats no function name (`main`) and no file name (`main.rowa`) as special. Every `.rowa` source file is one of two orthogonal kinds:

1. **Pure Module (no `world` header)**: Defines reusable types, traits, effects, and effect-polymorphic functions. Can be imported anywhere and tested purely in memory.
2. **Component Root (`world "<wit-world>"` header)**: Declares the WIT `world` contract this file builds into (`cli.rowa`, `server.rowa`, `middleware.rowa`, etc.).
   - All `export`s required by the `world` must be implemented (`pub impl <Interface>` / `pub fn`).
   - Every unhandled effect remaining at the component boundary **must** belong to the `world`'s `import`ed interfaces (or `Async`); any leaked internal effect, region-scoped `St`, or concurrency scope `AsyncScope` is a compile-time error.
   - Note: `world "..."` only sets the component's capability & export contract — it never dumps names implicitly into lexical scope.

---

## Law 5 — Single Explicit Import Form (`import { A, B as C } from "..."`)

Rowa has **exactly one `import` syntax** across both `.rowa` modules and `.wit` packages/interfaces:

```rowa
import { Environment, Stdout, Run } from "wasi:cli@0.3.0"
import { Descriptor, ErrorCode as FsError } from "wasi:filesystem/types@0.3.0"
import { Result, OkVal, ErrVal, tryResult } from "std/result"
import { Show, Eq } from "std/traits"
```

- **Forbidden**: Wildcard imports (`import "..."`, `import * from "..."`) and whole-module namespace/default imports (`import X from "..."`).
- **Dot-method visibility**:
  1. Core methods on built-in primitive types (`Int`, `Int64`, `Float`, `String`, `Array`, `Bytes`, `Stream`, `Future`, `AsyncScope`, `Task`) are available in the prelude.
  2. Inherent `impl` methods on a nominal/alias type travel with that type.
  3. Trait methods (`.show()`, `.eq()`, `.cmp()`) require explicitly importing the trait (`import { Show } from "std/traits"`).
- Duplicate imported bindings without `as` renaming are always a compile-time error (never shadow silently).

---

## Law 6 — Function-Color-Free WASI 0.3 Structured Concurrency & 1-Shot Fiber Linearity

Rowa targets **WASI 0.3 (`@0.3.0`)** directly (skipping WASI 0.2's deprecated `wasi:io/poll` polling resources).

- **WIT `async func`**: Invoked in **direct style** (`Handler.handle_(req)`) with zero `async`/`await` syntax. Suspension is tracked in the effect row and compiled via Rowa's selective CPS engine onto WASI 0.3's stackless `async` Canonical ABI (`callback` + `waitable-set` + `task.return`).
- **Rank-2 Structured Concurrency (`asyncScope`, `AsyncScope<h>`, `Task<h, a>`)**:
  - `asyncScope(fn(s) => ...)` introduces a Rank-2 phantom region `h` (`(∀ h. AsyncScope<h> -> a) -> a`). Region-scoped `AsyncScope<h>` and `Task<h, a>` handles can never escape `asyncScope`, and unawaited child tasks are automatically cancelled on scope exit (`subtask.cancel async`).
  - Combinators in `std/async` (`both`, `both3`, `all`, `parMap`, `race`, `raceEither`) multiplex fibers over a component's `waitable-set` in WASI 0.3 and degrade to deterministic zero-host execution inside pure Core Wasm / `handle` mocks.
- **Static 1-Shot Fiber Linearity (`SpawnSafe`, Mechanized in `Rowa/Soundness.lean`)**:
  - Spawning a fiber (`s.spawn(...)` / `asyncSpawnBg(...)`) splits the child fiber's completion continuation from the parent continuation.
  - Therefore, **only strictly 1-shot tail-resumptive handlers (whose own delegated operations are also 1-shot)** may intercept effects across a `spawn` boundary. Non-tail-resumptive, 0-shot aborting (`Fail` / `tryResult`), and multi-shot (`Amb`) handlers must be discharged *inside* the spawned task; attempting to intercept them across `spawn` is a compile-time error.
- **`Future<t>` & `Stream<t>`**: First-class WASI 0.3 typed handles supporting zero-copy handle transfer across component boundaries (e.g., streaming HTTP middleware).

---

## Law 7 — Deterministic Self-Hosting Fixed Point & Mechanized Soundness

- The Rowa compiler, component linker (`rowac compose`), formatter (`rowac fmt`), and Language Server (`rowac lsp`) in `src/**/*.rowa` are written 100% in Rowa and target WASI 0.3 natively (`wasmtime run -S p3=y`).
- Every compiler change must preserve:
  1. The **3-stage deterministic fixed point**: `stage2.wasm == stage3.wasm` (exact SHA-256 bit-for-bit equality),
  2. Complete, zero-`sorry` Lean 4 proofs in `Rowa/Soundness.lean` (`lake build Rowa.Soundness`), and
  3. Clean formatting (`./bin/rowac fmt --check`) plus all E2E, WIT/WASI 0.3, `compose`, and LSP tests.
