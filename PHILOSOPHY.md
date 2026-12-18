# Philosophy

> 日本語: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)

Defines the foundational principles shared across code, language design, directory layout, and documentation in this repository.

## Universal Principles

### Unified Tree and Unidirectional Dependency

Organizes every structure as a normalized tree or directed acyclic graph (DAG) where context flows strictly from parent to child.

- Repeats no parent context or vocabulary in child names or child items.
- Aligns sibling nodes at the same level of abstraction, granularity, and form.
- Permits no upward back-references or cyclic dependencies.

### Orthogonality and Single Source of Truth

Assigns each concept, responsibility, and fact to exactly one primitive and one canonical location.

- Adds no single-purpose construct where composition of existing primitives suffices.
- Duplicates no rule or specification across multiple files.

### Structure and Laws

Make explicit which information each operation preserves.

- Row equivalence permits exchanging distinct labels and preserves the order of repeated labels. Field lookup selects the first occurrence. Keep the projection that discards hidden fields for layout separate from equivalence.
- Share structural traversals where possible. Keep binder shadowing, short-circuit evaluation and state changes visible where they matter.
- Express the boundary between pure operations and stateful inference through the direction of module dependencies.

### Mechanically Verified Truth

Prioritizes artifacts verified deterministically by machines over prose claims.

- Grounds behavior and specifications in executable code, static types, self-hosting fixed points, and formal proofs.
- Reserves prose for recording underlying rationale (Why) and invariants not immediately obvious from code lines alone.

### Invariant Core and Evolving Surface

Arranges proofs, types, and implementations along a single continuous spectrum of stability governed by how essential each claim is to preserve.

- **Pinning claims by importance**: Locks non-negotiable guarantees in the highest-stability layers (mechanized Lean 4 kernel proofs, followed by Rowa types and `.wit` boundary contracts) so they act as higher-level types constraining lower-level implementations.
- **Keeping tactics unpinned and free of same-layer tests**: Leaves replaceable tactics (such as a specific internal algorithm or complexity) deliberately unpinned so better implementations can be swapped in without friction; omits self-authored same-layer tests and resolves complexity by decomposing modules until their correctness is self-evident.
- **Continuous surface simplification**: Provided pinned upper-layer claims hold, treats surface syntax, layout, and implementation tactics as working hypotheses, simplifying them whenever practice exposes friction.

## Domain Philosophies

- [`docs/language/`](./docs/language/model.md): Language and compiler design ([`model.md`](./docs/language/model.md), [`data.md`](./docs/language/data.md), [`typing.md`](./docs/language/typing.md))
- [`docs/stdlib.md`](./docs/stdlib.md): Standard library boundaries (strict-minimal scope, `Ord` unification, and WIT wrappers)
- [`docs/tooling.md`](./docs/tooling.md): Package resolution (`ROWA_PATH`), host-agnostic builds, and unhandled-effect sandboxing (`rowac` / `rowa`)
- [`docs/verification.md`](./docs/verification.md): Mechanized proofs, zero-trust translation validation, and external-judge trust boundary (TCB)
- [`docs/documentation.md`](./docs/documentation.md): Directory and Markdown tree normalization
