# Standard Library

> 日本語: [`stdlib.ja.md`](./stdlib.ja.md) | Root Philosophy: [`../PHILOSOPHY.md`](../PHILOSOPHY.md) | Tooling: [`tooling.md`](./tooling.md)

Defines the strict-minimal admission criteria, unidirectional layering, and core invariants of `packages/std/` (`"std"`).

## Invariant Core

### Single-Use Minimal Intrinsics and Zero Privilege

Builds `std/` as ordinary pure Rowa code atop thin 1:1 WebAssembly wrappers rather than privileged compiler magic.

- Exposes zero compiler intrinsics to user space outside `std/`, delivering every standard capability through explicit module boundaries.
- Restricts compiler intrinsics to minimal 1:1 primitives for WebAssembly 3.0 / WasmGC instructions (`__wasm_*`), Component Model Canonical ABI operations (`__cm_*`), and Rank-2 region/fiber delimiters (`__rt_*`), mechanically enforcing that each intrinsic is called **exactly once** across `std/`.
- Introduces no high-level builtins for asymptotic performance (such as persistent array append or concatenation), pairing pure Rowa reference definitions with name-agnostic backend optimizations.

### Unification on Deterministic Total Order

Unifies value comparison, formatting traits, and associative collections under a single deterministic model.

- Provides core comparison/formatting traits (`Eq`, `PartialOrd`, `Ord`, `Display`, `Debug`) alongside pure (`/ {}`) operator traits (`Add`, `Sub`, `Mul`, `Div`, `Rem`, `Neg`, `Not`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr`, `UShr`, `Semigroup`), omitting a `Hash` trait and hash-table containers from `std/`.
- Standardizes maps and sets (`Map`, `Set`) on persistent balanced trees keyed by `Ord` (composable with automatic structural `Ord` derivation), guaranteeing purity (`/ {}`), insertion-order-independent determinism, and worst-case `O(log N)` complexity (structural HashDoS immunity). Provides region-scoped Copy-on-Write transient builders (`Map.build` / `edit`, `Set.build` / `edit`) in pure Rowa over `runSt` and `<h>(...) -> ...` without extra compiler intrinsics.
- Omits `Ord` for `Float` (whose IEEE 754 `NaN` violates transitivity and would corrupt balanced-tree invariants; `<`, `<=`, `>`, `>=` resolve through `PartialOrd`), providing explicit bit-level total ordering via `Float.totalCmp` instead.

### Frozen Standards and 1:1 WIT Boundaries

Admits only bit-frozen foundational algorithms and thin 1:1 bindings to vendored WIT interfaces, leaving policy-dependent domain libraries outside `std/`.

- Limits pure encoding and cryptography modules (`encoding/`, `crypto/`) to universal specifications frozen to exact bit-level test vectors by RFC / FIPS / IEEE (UTF-8, JSON, Base16, Base64, ARX symmetric ciphers and hashes), excluding policy-heavy or evolving formats (WHATWG URL, TOML, templating, application frameworks).
- Exposes untrusted boundary conversions (overflow-checked scalar `tryParse`, RFC 3629 `Bytes.tryToStr`, canonical Base64 decoding, and size-bounded HTTP body readers) explicitly in `Opt` / `Result` without silent truncation or fallback defaults.
- Keeps `wasi/` strictly as a thin, complete 1:1 exposure of capabilities declared in vendored WASI 0.3 `.wit` packages, expressing deterministic resource cleanup across `Fail` via `control/` effect combinators (`bracket` / `ensuring`) rather than dedicated `try/finally` syntax.
- Implements `crypto/` solely with secret-branch-free, table-free ARX primitives and branchless byte comparison (`ctEq`), while explicitly not claiming post-JIT machine-code constant-time execution or WasmGC heap zeroization.

### Unidirectional Layering and On-Demand Loading

Organizes `std/` as an acyclic hierarchy where adding standard modules imposes zero cost on programs that do not import them.

- Enforces the strict unidirectional DAG `trait -> control -> prim -> collections -> {encoding, verify} -> crypto -> wasi` with zero upward back-references. Layer 5 `verify.rowa` is an intrinsic-free, WASI-free pure-Rowa choice-stream engine that, like `encoding/`, references Layers 1–4 only.
- Places each module's behavioral contract beside it as `*.spec.rowa` (`collections/{byteseq,deque,map,set}.spec.rowa`, `encoding/{hex,base64,json}.spec.rowa`, `crypto/{subtle,sha256,hmac,hkdf,chacha20poly1305}.spec.rowa`) holding naive reference definitions and `law_*` laws, outside every production import tree. Specs obey the same layer rules, so Layer 4 specs never import `verify.rowa`; generators and shrinking live in the harness synthesized by `rowac verify`.
- Re-exports only universal primitives, control and structured-concurrency combinators, and opaque core collections (`ByteSeq`, `Deque`, `Map`, and `Set` keep internal node representations private) from `"std"`, loading `verify`, `encoding/*`, `crypto/*`, and `wasi/*` strictly on demand along the explicit `import` graph.

## Public Module Entrypoints

| Import Path | Exported Boundary |
|---|---|
| `"std"` | Core and operator traits (`Eq`, `PartialOrd`, `Ord`, `Display`, `Debug`, `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Neg`, `Not`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr`, `UShr`, `Semigroup`), ASCII classification, control & scoped state (`Opt`, `Result`, `Fail`, `Step`, `loop`, `Break`, `runSt`, `State`, `Reader`, `bracket`, `ensuring`), opaque persistent collections (`ByteSeq`, `Deque`, `Map`, `MapBuilder`, `Set`, `SetBuilder`), structured concurrency (`asyncScope`, `parMap`, `race`, etc.) |
| `"std/verify"` | Choice-Stream verification engine: the `Gen` effect (`choose`, `size`, `reject`) with `assume`, `withSize`, and `withSeed` (64-bit SplitMix64); generators whose all-zero tape maps to the minimal value (`genBool`, `genRange`, `genIntRange`, `genSmallKey`, `genInt`, `genInt64`, `genFloat`, `genAsciiString`, `genBytes`, `genOpt`, `genResult`, `genArray`); and small-scope exhaustive -> random -> shortlex-shrinking judges (`checkGenEquiv`, `checkProp`, `checkDiff`) |
| `"std/encoding/hex"` | RFC 4648 Base16 encoding and decoding (`hexEncode`, `hexEncodeUpper`, `hexDecode`) |
| `"std/encoding/base64"` | RFC 4648 standard and URL-safe Base64 encoding and canonical-checked decoding |
| `"std/encoding/json"` | RFC 8259 strict JSON AST (`Json`, `JsonEntry`), parser, and serializer |
| `"std/crypto/subtle"` | Secret-branch-free constant-length byte comparison (`ctEq`) |
| `"std/crypto/sha256"` | FIPS 180-4 SHA-256 (`sha256`, `sha256Hex`) |
| `"std/crypto/hmac"` | RFC 2104 HMAC-SHA256 (`hmacSha256`, `verifyHmacSha256`) |
| `"std/crypto/hkdf"` | RFC 5869 HKDF-SHA256 (`hkdfExtractSha256`, `hkdfExpandSha256`, `hkdfSha256`) |
| `"std/crypto/chacha20poly1305"` | RFC 8439 ChaCha20-Poly1305 and XChaCha20-Poly1305 AEAD |
| `"std/wasi"` | Core WASI 0.3 host capabilities (`cli`, `clocks`, `random`, `fs`) |
| `"std/wasi/http"` | WASI 0.3 HTTP client, server, and streaming body helpers |
| `"std/wasi/sockets"` | WASI 0.3 IPv4/IPv6 addressing, DNS resolution, and TCP/UDP helpers |
| `"std/wasi/mock"` | Zero-authority pure effect handlers and fault-injection harnesses for WASI 0.3 (also importable per domain via `"std/wasi/mock/{clocks_random,cli_fs,http,sockets}"`) |

## Evolving Surface

Areas refined or simplified whenever real-world usage exposes friction, provided the invariant core holds.

- **Method vocabulary and module granularity**: Helper method names, parameter conventions, and file splits under `std/`
- **Internal data-structure representations**: Balancing strategies and internal layouts of persistent trees, double-ended queues (`Deque`), byte ropes (`ByteSeq`), and scalar parsers/formatters
- **WASI 0.3 tracking and virtualization ergonomics**: Thin wrapper ergonomics as WASI 0.3 evolves and deterministic test helpers in `std/wasi/mock`
