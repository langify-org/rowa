# Data and Nominalization

> 日本語: [`data.ja.md`](./data.ja.md) | Parent Model: [`model.md`](./model.md) | Typing & Semantics: [`typing.md`](./typing.md)

Defines the symmetric design and rationale connecting anonymous open `Row` data with single-keyword nominal `type` declarations and `type alias` bindings.

## Symmetry of Structure and Nominality

### Anonymous Open Rows

Represents declaration-free structural data uniformly through bracket shapes and lowercase labels.

- **Positional tuples `(...)` and records `{ ... }`**: Express anonymous products. Record patterns separate **closed matching** `{ x, y }` (rejecting extra fields) from **open matching** `{ x, .. }` (ignoring residual row fields), admitting no silently discarded rest-binding syntax.
- **Structural variants `[#tag(T) | r]`**: Express anonymous sums. Requiring **`#` plus a lowercase label** (`#ok(42)`, `#missing`) across expressions, patterns, and types eliminates syntactic collisions with variable lookups, function calls, wildcard pattern bindings, type variables, and uppercase nominal constructors while preventing constructor typos from silently escaping as open variants.
- **Structural trait derivation**: Closed anonymous tuples, records, and structural variants automatically derive `Eq`, `Ord`, and `Debug` whenever their constituent types satisfy the trait.

### Single Nominalization and Transparent Aliases

Replaces shape-specific declaration keywords (`struct`, `enum`, `newtype`) with a clean split between **nominal sealing (`type`)** and **transparent naming (`type alias`)**.

- **Nominal data declarations `type Name<...>`**: The immediately following bracket shape specifies the sealed underlying structure:
  - `type UserId(Int)`: Nominal tuple / newtype (construction `UserId(42)`, projection `u.0`, pattern `UserId(n)`)
  - `type Point { x: Float, y: Float }`: Nominal record (construction `Point { x: 1.0, y: 2.0 }`, projection `p.x`, update `Point { ...p, x: 3.0 }`, pattern `Point { x, y }` / `Point { x, .. }`)
  - `type Opt<a> [ Some(a) | None ]`: Nominal variant (construction `Some(42)` / `None`, pattern `Some(x) | None`)
- **Why nominalization is single-step**: A two-step scheme that defines an anonymous recursive type before sealing it diverges into an infinite equi-recursive expansion on step one and leaves sum constructor names implicit. Sealing in one step via `type` simultaneously provides the iso-recursive fold point for finite unification, the anchor for `impl` blocks and traits, and a fixed flat WasmGC struct layout.
- **Transparent aliases `type alias Name<...> = Ty`**: Restricted strictly to non-nominal type abbreviations, statically rejecting cyclic alias definitions.

### Module Encapsulation and Kernel Lowering

Reduces all three nominal forms to one visibility rule at module boundaries and one representation in the verified core.

- **Unified `import { T }` vs `import { T(..) }` encapsulation**: Rather than per-field visibility modifiers, every nominal `type` obeys a single module rule: `import { T }` exposes only the opaque type and its `impl` methods, whereas `import { T(..) }` unlocks construction, field projection, functional update, and pattern destructuring. Nominal types do not auto-expose structural `Eq`/`Ord`/`Debug`, preserving representation invariants unless explicitly implemented.
- **Zero kernel bloat**: Nominal tuples, records, and variants normalize to a single nominal representation during Core IR lowering, verified in the Lean 4 kernel as a 1-step nominal fold/unfold (`nominalIntro` / `nominalElim`) over a closed structural variant row.
