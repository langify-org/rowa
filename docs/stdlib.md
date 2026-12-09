# Standard Library Philosophy

> 日本語: [`stdlib.ja.md`](./stdlib.ja.md) | Root Philosophy: [`../PHILOSOPHY.md`](../PHILOSOPHY.md)

Defines the strict-minimal admission criteria, unidirectional layering, and core invariants of `std/`.

## Invariant Core

### Single-Use Minimal Intrinsics and Zero Privilege

Builds `std/` as ordinary pure Rowa code atop thin 1:1 WebAssembly wrappers rather than privileged compiler magic.

- Exposes zero compiler intrinsics to user space outside `std/`, delivering every standard capability through explicit module boundaries.
- Restricts compiler intrinsics to minimal 1:1 primitives for WebAssembly 3.0 / WasmGC instructions (`__wasm_*`), Component Model Canonical ABI operations (`__cm_*`), and Rank-2 region/fiber delimiters (`__rt_*`), mechanically enforcing that each intrinsic is called **exactly once** across `std/`.
- Introduces no high-level builtins for asymptotic performance (such as persistent array append or concatenation), pairing pure Rowa reference definitions with name-agnostic backend optimizations.

### Unification on Deterministic Total Order

Unifies value comparison, formatting traits, and associative collections under a single deterministic model.

- Restricts core traits to `Eq`, `Ord`, `Display`, and `Debug`, omitting a `Hash` trait and hash-table containers from `std/`.
- Standardizes maps and sets (`Map`, `Set`) on persistent balanced trees keyed by `Ord` (composable with automatic structural `Ord` derivation), guaranteeing purity (`/ {}`), insertion-order-independent determinism, and worst-case `O(log N)` complexity (structural HashDoS immunity).
- Omits `Ord` for `Float` (whose IEEE 754 `NaN` violates transitivity and would corrupt balanced-tree invariants), providing explicit bit-level total ordering via `Float.totalCmp` instead.

### Frozen Standards and 1:1 WIT Boundaries

Admits only bit-frozen foundational algorithms and thin 1:1 bindings to vendored WIT interfaces, leaving policy-dependent domain libraries outside `std/`.

- Limits pure encoding and cryptography modules (`encoding/`, `crypto/`) to universal specifications frozen to exact bit-level test vectors by RFC / FIPS / IEEE (UTF-8, JSON, Base16, Base64, ARX symmetric ciphers and hashes), excluding policy-heavy or evolving formats (WHATWG URL, TOML, templating, application frameworks).
- Exposes untrusted boundary conversions (overflow-checked scalar `tryParse`, RFC 3629 `Bytes.tryToStr`, canonical Base64 decoding, and size-bounded HTTP body readers) explicitly in `Opt` / `Result` without silent truncation or fallback defaults.
- Keeps `wasi/` strictly as a thin, complete 1:1 exposure of capabilities declared in vendored WASI 0.3 `.wit` packages, expressing deterministic resource cleanup across `Fail` via `control/` effect combinators (`bracket` / `ensuring`) rather than dedicated `try/finally` syntax.
- Implements `crypto/` solely with secret-branch-free, table-free ARX primitives and branchless byte comparison (`ctEq`), while explicitly not claiming post-JIT machine-code constant-time execution or WasmGC heap zeroization.

### Unidirectional Layering and On-Demand Loading

Organizes `std/` as an acyclic hierarchy where adding standard modules imposes zero cost on programs that do not import them.

- Enforces the strict unidirectional DAG `trait -> prim / control -> collections -> encoding / crypto -> wasi` with zero upward back-references.
- Re-exports only universal primitives, control combinators, and core collections from `"std"`, loading `encoding/*`, `crypto/*`, and `wasi/*` strictly on demand along the explicit `import` graph.

## Evolving Surface

Areas refined or simplified whenever real-world usage exposes friction, provided the invariant core holds.

- **Method vocabulary and module granularity**: Helper method names, parameter conventions, and file splits under `std/`
- **Internal data-structure representations**: Balancing strategies and internal layouts of persistent trees, double-ended queues (`Deque`), byte ropes (`ByteSeq`), and scalar parsers/formatters
- **WASI 0.3 tracking and virtualization ergonomics**: Thin wrapper ergonomics as WASI 0.3 evolves and deterministic test helpers in `std/wasi/mock`
