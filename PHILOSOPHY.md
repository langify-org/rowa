# Rowa Philosophy

> 日本語版はこちら: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)

**rowa** (**Row** + **Wa**sm) is a self-hosted programming language built around **Scoped Row Polymorphism**, **Direct-Style Algebraic Effects**, and the **WebAssembly Component Model (WIT / WASI 0.3)**.

Rowa's identity rests on **three core pillars**. Everything else — concrete surface syntax, module ergonomics, standard library APIs, and compiler lowering strategies — is **open to evolution** whenever real-world coding reveals a cleaner design.

---

## 1. One Row Primitive for Data and Computation (`AND` / `OR` / `DO`)

Rowa unifies product types, sum types, and computational effects under a single type-theoretic primitive: **Scoped Row Polymorphism** (`Row`).

| Axis | Meaning | Underlying Row |
|---|---|---|
| **Product (`AND`)** | Structural records & tuples | `{ a: Int, b: String \| r }` |
| **Sum (`OR`)** | Open structural variants (alongside nominal `enum` ADTs) | `[ Ok(a) \| Err(e) \| r ]` |
| **Computation (`DO`)** | Direct-style algebraic effects & handlers | `/ { Store, Fail<e> \| r }` |

- **Zero Function Coloring**: Rowa avoids single-purpose control-flow keywords (`async`/`await`, `try`/`catch`, `yield`, `?`). Error short-circuiting, dependency injection, generators, backtracking, and asynchronous I/O suspension are all expressed through direct-style functions, effect rows, and `handle ... with`.
- **Composable Effect Contracts**: Functions can leave effect rows polymorphic or state explicit contracts (`/ {}`, `/ { Log }`, `/ { Log | r }`), with narrower functions naturally callable inside broader contexts.

---

## 2. WIT-Native External Boundaries (Zero Ad-Hoc FFI)

Rowa has **no `extern fn`**, **no `extern effect`**, and **no ambient host authority**.

- Every boundary between Rowa and the outside world — OS capabilities, WASI (`wasi:*@0.3.0`), host plugins, or sibling Wasm components — is declared as a standard **`.wit` (WebAssembly Interface Types)** contract.
- Modules without a `world` contract compile to freestanding **Pure Core WebAssembly 3.0**; modules targeting a WIT `world` compile directly to standards-compliant **WebAssembly Components** that compose natively without external glue runtimes.

---

## 3. Pure Effect Testability & Mechanized Soundness

External capabilities are ordinary algebraic effects rather than untyped host syscalls:

- **Zero-Host Pure Testing**: Imported WIT interfaces map to Rowa effects, and exported WIT interfaces map symmetrically to Rowa implementations. Any component or library — whether talking to clocks, filesystems, or HTTP handlers — can be unit-tested deterministically in pure memory by intercepting its effects with `handle ... with`.
- **Mechanized Soundness**: Type safety, effect-row tracking, region isolation, and concurrency fiber-linearity invariants are backed by machine-checked **Lean 4** proofs (`Rowa/Soundness.lean`) and a deterministic self-hosted compiler (`src/`).

---

## Principle of Evolution (Core vs. Methodology)

These three pillars define *why* Rowa exists, not a frozen syntax freeze:

- **Core (Stable)**: Row unification of data/effects without function coloring, WIT-defined external boundaries, pure effect mockability, and mechanically verified soundness.
- **Methodology (Evolving)**: Surface syntax ergonomics (such as `import` forms, entrypoint/package conventions, WIT type-mapping details, concurrency combinators, and Wasm lowering tiers) are practical design hypotheses. When writing Rowa code exposes boilerplate or friction, we refine the design rather than treating current conventions as dogma.
- **Code as Specification**: Rowa intentionally avoids separate prose spec documents that drift from reality. The authoritative specification is the layered compiler DAG (`src/`), its module-top invariant docblocks, and the mechanized Lean 4 formalization (`Rowa/Soundness.lean`).
