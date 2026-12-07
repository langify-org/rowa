# Rowa Type System, Effect Engine & WASI 0.3 Compiler Specification

> 日本語版はこちら: [`SPEC.ja.md`](./SPEC.ja.md) | Architectural Constitution: [`PHILOSOPHY.md`](./PHILOSOPHY.md) / [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)

This specification documents the core type-theoretic, runtime, and binary-encoding mechanisms of the self-hosted **Rowa** compiler (`src/**/*.rowa`) and its mechanized Lean 4 formalization (`Rowa/Soundness.lean`).

---

## 1. Scoped Row Polymorphism & Explicit Effect Contracts

Rowa represents structural records, open variants, and algebraic effect sets with a single inductively defined `Row`:

```text
Row ::= REmpty
      | RVar(r)
      | RExtend(label, PayloadTy, Row)
```

Rémy-style scoped row unification (`rewriteRow`) rewrites a target row `ρ` to expose a required `label`:
- Duplicate labels with distinct payloads are permitted as **scoped shadows** (`{ x: Int, x: Bool }` or nested `handle` blocks for the same effect), while distinct labels commute freely (`{ A, B | r } ≡ { B, A | r }`).

### 1.1 Explicit `fn` Effect Signatures & Call-Site Sub-Effecting

Every top-level or `impl` function has an arrow type `(T₁, ..., Tₙ) -> R / ε`:
1. **Inferred Polymorphic Row (no `/ ...` annotation)**: `ε` starts as a fresh row variable `r`, inferring the minimal open row `/ { E₁, ..., Eₖ | r }`.
2. **Closed Effect Contract (`/ {}` or `/ { E₁, ..., Eₖ }`)**: `ε` has tail `REmpty`. Performing any effect outside `{ E₁, ..., Eₖ }` inside the body fails unification against `REmpty` (`unexpected effect '...'`).
3. **Open Effect Contract (`/ { E₁, ..., Eₖ | r }`)**: Explicitly documents required effects while remaining row-polymorphic in `r` for higher-order combinators (`arrMap`, `parMap`, `tryResult`).
4. **Automatic Call-Site Sub-Effecting**: Calling a closed function `f : () -> Int / { Log }` inside a caller with `/ { Log, Db | r }` propagates `Log` into the caller's row without forcing `Db` back into `f`.

### 1.2 Leijen's Row-Polymorphic Slack Elimination

In Hindley-Milner row inference, an unannotated pure function `fn add(x: Int, y: Int) { x + y }` initially generalizes to `∀ r. (Int, Int) -> Int / r`.
Before monomorphization and CPS analysis, Rowa applies **Leijen's Slack Elimination**:
- Any generalized row variable `r` that does **not** occur in any parameter type, return type, or mutually-recursive SCC arrow signature is pure ambient unification slack (`(∀ r. A -> B / { E | r }) ≅ (A -> B / { E })`) and is closed to `REmpty`.
- Result: pure functions never receive spurious ambient effects (like `Async` or `Amb`) from their callers, compiling to zero-overhead direct Wasm functions.

---

## 2. Two-Layer Effect Semantics: May-Accept Upper Bound vs. Actually-Performs Lower Bound

A central research finding implemented in Rowa's inferencer is the distinction between **two layers of effect information**:

| Layer | Representation | Mathematical Meaning | Used For |
|---|---|---|---|
| **Layer 1: HM Effect Row (`effRow: Row`)** | `TArrow(params, ret, effRow)` | **May-Accept Upper Bound** (includes open row slack unified from surrounding context) | Type safety, capability containment, evidence passing, sub-effecting |
| **Layer 2: Call-Graph Effective Flow (`CallableSummary`)** | `{ effs, paramIdxs }` + `Scheme.{ spawnEffs, spawnParamIdxs, forbidSpawnArgs }` | **Actually-Performs Lower Bound** (exact concrete operations & higher-order parameter invocations, immune to HM slack) | Static `spawn` fiber-linearity checking across modules & higher-order combinators |

### Why Both Layers Are Necessary

Consider a valid program mixing multi-shot `Amb` with parallel `parMap`:

```rowa
handle {
  let flag = Amb.flip()
  parMap([1, 2, 3], fn(x) => if flag { x * 10 } else { x })
} with {
  Amb.flip() => resume(true).concat(resume(false))
}
```

In Layer 1 (HM unification), `Amb` is active in the ambient row of the `handle` block. Bidirectional row unification unifies `Amb` into the open slack tail of `fn(x) => ...`, making its Layer 1 HM row `{ Async, Amb | r }`. If `spawn` safety inspected Layer 1 alone, it would falsely reject this pure parallel map!

Layer 2 (`CallableSummary`) instead computes what `fn(x) => ...` **actually performs** (`{}`) and summarizes `parMap`'s `Scheme` with `spawnParamIdxs = [1]` (meaning `parMap` spawns a fiber invoking its parameter `1`) and `tryResult`'s `Scheme` with `forbidSpawnArgs = [{ paramIdx: 0, effs: ["Fail"] }]`. Thus:
- `let flag = Amb.flip(); parMap([1, 2], fn(x) => x + 1)` $\implies$ **Accepted** (zero slack false positives).
- `parMap([1, 2], fn(x) => tryResult(fn() => Fail.fail("ok")))` $\implies$ **Accepted** (`Fail` is discharged *inside* the spawned task).
- `tryResult(fn() => parMap([1, 2], fn(x) => Fail.fail("boom")))` $\implies$ **Statically Rejected** (`Fail` crosses `parMap`'s `spawn` boundary).

---

## 3. Rank-2 Structured Concurrency & Static 1-Shot Fiber Linearity (`SpawnSafe`)

### 3.1 Rank-2 Region Isolation (`asyncScope`)

`asyncScope` has the Rank-2 type:

```text
asyncScope : ∀ a, r. (∀ h. (AsyncScope<h>) -> a / { AsyncScope<h> | r }) -> a / r
```

- `h` is a fresh skolem region `TRegion(regId)`.
- Neither `AsyncScope<h>` nor `Task<h, τ>` (nor any closure requiring effect `AsyncScope<h>`) can appear in the return type `a` or outer context (`asyncScope_region_non_escape` in `Rowa/Soundness.lean`).
- Exiting `asyncScope` runs `__scopeCleanup`, issuing `subtask.cancel async` on any still-pending child tasks in the nursery.

### 3.2 Why Non-Linear Handlers Cannot Cross `spawn` Boundaries

When `s.spawn(thunk)` creates a concurrent fiber:
- The parent immediately receives a `Task<h, a>` handle and continues with parent continuation `k_parent : Task<h, a> -> R`.
- The child fiber runs independently with completion continuation `k_task_done : a -> EventCode` (writing the result into the one-shot `Task` cell and waking any waiter on the component's `waitable-set`).

Consequently, a handler `handle { ... } with { E.op(x) => clause }` enclosing `s.spawn(thunk)` captures **`k_task_done`**, *not* `k_parent`:
1. **Strictly 1-Shot Tail-Resumptive Clause** (every execution path terminates in `resume(v)` with no `resume` in subexpressions): resumes `k_task_done` linearly in place — **100% sound across `spawn`** in both direct evidence-passing and async CPS modes!
2. **0-Shot Aborting (`Fail`), Non-Tail Wrapping (`resume(v) + 1`), or Multi-Shot (`resume(true).concat(resume(false))`)**: either abandons `k_task_done` to jump to `k_parent` from inside an async fiber callback, expects `R` where `k_task_done` returns `EventCode`, or completes a one-shot `Task` cell twice — **statically rejected at compile time**.
3. **Second-Order Handler Delegation**: If effect `Clock` crosses a `spawn` boundary and is handled by a 1-shot tail-resumptive clause `Clock.tick() => { let b = Amb.flip(); resume(...) }`, that clause executes *on the spawned fiber's continuation*. Rowa therefore propagates `directEffectsOfBody(clause)` into the `TEHandle`'s `spawn`-crossed effects, catching second-order smuggling of `Amb` or `Fail` (`SpawnSafe.append` in `Rowa/Soundness.lean`).

---

## 4. Three-Tier Algebraic Effect Compilation Strategy

Rowa compiles the single surface construct `handle { body } with { ... }` into three specialized Wasm 3.0 execution tiers depending on handler linearity:

| Tier | Handler Shape | Wasm 3.0 Lowering | Overhead |
|---|---|---|---|
| **Tier 1: Tail-Resumptive** | Every clause ends in `resume(val)` (capabilities, DI, `Reader`, `Writer`, WASI mocks) | Direct WasmGC evidence struct `$Ev` passed as hidden parameter; `resume(val)` is a direct `return` from the clause function! | Near-zero (`call_ref` + tail return, zero stack unwinding or heap frames) |
| **Tier 2: Aborting / 0-Shot** | Clause returns without calling `resume` (`Fail<e>`, `tryOpt`, `tryResult`) in non-CPS contexts | Core Wasm 3.0 Exception Handling (`tag` + `throw` + `try_table (catch $tag ...)`) | Zero cost on non-failing path; native Wasm stack unwind on abort |
| **Tier 3: Deep / Multi-Shot & WASI 0.3 Async** | Non-tail `resume`, multi-shot `resume`, or suspension across WASI 0.3 `async` waitables | Selective CPS (`exprCanPerformDeep`) + Danvy-Filinski mutable prompt cells (`__prompt : Ref<KClos>`) | Allocated only for subexpressions that can actually perform a deep/async effect |

---

## 5. Persistent Append-Owning Slice WasmGC Memory Layout

Core WasmGC `(array (mut T))` arrays have fixed length and do not natively support sub-slice views. To achieve $O(1)$ amortized `arrPush` while preserving 100% pure immutable value semantics (even across forked aliases and multi-shot `Amb` continuations), Rowa represents `Array<T>` as a 3-object WasmGC structure:

```wasm
(type $RawArr<T>  (array (mut <elemVt>)))
(type $BackBuf<T> (struct (field $used (mut i32)) (field $raw (ref null $RawArr<T>))))
(type $ArrView<T> (struct (field $len i32)        (field $buf (ref null $BackBuf<T>))))
```

- **Write-Once Prefix Invariant**: Every slot `0 <= i < $BackBuf.$used` in `$raw` is written **at most once** and never mutated thereafter.
- **Unique Frontier Ownership (`v.$len == v.$buf.$used`)**: When `arrPush(v, x)` is called and `v.$len == v.$buf.$used < array.len(v.$buf.$raw)`, `v` uniquely owns slot `v.$len`. It writes `$raw[v.$len] := x`, increments `$buf.$used := v.$len + 1`, and returns `$ArrView(v.$len + 1, v.$buf)` in **$O(1)$** — without disturbing any older alias `v_old` (whose `$len <= v.$len` only ever reads `0 ..< v_old.$len`).
- **Automatic Forking**: If an older alias or a second multi-shot `resume` pushes again (`v_old.$len < $buf.$used`) or `$raw` is full, a fresh `$BackBuf` of capacity `max(8, 2 * len)` is allocated via `array.copy`.

---

## 6. Pure Rowa Component Model Linker (`rowac compose`) & Zero-Copy Middleware

### 6.1 Nominal WIT Resource Equality (`(type (eq ...))`)

In the WebAssembly Component Model (`\0asm\x0d\0\x01\0`), resources such as `wasi:http/types@0.3.0.request` and `response` are generative nominal types. When composing an upstream component (`middleware.wasm`) with a downstream component (`server.wasm`):
1. Every Rowa-built component re-exports its `use`d WIT types and resource aliases (`sort = 0x03`) alongside lifted functions (`sort = 0x01`) inside its exported interface instances (Section 5).
2. `rowac compose` (`src/codegen/compose.rowa`) scans Sections 6, 7, 10, and 11 of both binaries, computes the **minimal union of actually imported WIT functions** per host interface, emits a single shared set of host WASI imports, embeds both child components in Section 4, instantiates downstream first, aliases its exported `wasi:http/handler@0.3.0` instance in Section 6, and wires it into upstream's `wasi:http/handler@0.3.0` import in Section 5.
3. Because both components receive the exact same host `wasi:http/types@0.3.0` instance, `(export "response" (type (eq $response)))` validates cleanly under `wasm-tools validate --features all` and executes natively on `wasmtime serve -S p3=y`.

### 6.2 Zero-Copy Streaming HTTP Middleware

Because WASI 0.3 separates headers (`Fields`) from body streams (`Stream<u8>`) and trailers (`Future<Result<Opt<Fields>, ErrorCode>>`), `std/http.withResponseHeaders` clones and mutates `Fields`, calls `Response.consumeBody` on the downstream response, and passes the resulting `Stream<u8>` and trailers `Future` **directly** into `Response.new` — forwarding arbitrarily large response streams across composed components with zero body buffering.

---

## 7. Mechanized Soundness Correspondence (`Rowa/Soundness.lean`)

| Compiler Guarantee | Implementation Module | Lean 4 Theorem (`Rowa/Soundness.lean`, `0 sorry`) |
|---|---|---|
| Type & Row Preservation under 1-shot, 0-shot, 2-shot handlers + `asyncScope`/`spawn`/`await` | `src/infer/types.rowa`, `src/infer/infer.rowa` | `preservation`, `steps_preservation` |
| Progress with Exact Unhandled Effect Row Tracking | `src/infer/infer.rowa` | `progress_with_effects`, `pure_effect_safety` |
| Multi-Step Pure (`/ {}`) Effect Safety | `src/infer/infer.rowa` | `effect_soundness` |
| Non-Linear Control Effects (`Fail`, `Amb`) Never Cross `spawn` | `src/infer/spawn_check.rowa` | `control_effect_never_crosses_spawn` |
| Rank-2 `AsyncScope<h>` & `Task<h, τ>` Handles Never Escape `asyncScope` | `src/infer/infer.rowa` | `asyncScope_region_non_escape` |
