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

### Mechanically Verified Truth

Prioritizes artifacts verified deterministically by machines over prose claims.

- Grounds behavior and specifications in executable code, static types, self-hosting fixed points, and formal proofs.
- Reserves prose for recording underlying rationale (Why) and invariants not immediately obvious from code lines alone.

### Invariant Core and Evolving Surface

Separates timeless core invariants from the surface mechanisms currently chosen to express them.

- Preserves core invariants strictly.
- Treats surface syntax, layout, and implementation tactics as working hypotheses, simplifying them whenever practice exposes friction.

## Domain Philosophies

- [`docs/language/`](./docs/language/model.md): Language and compiler design ([`model.md`](./docs/language/model.md), [`data.md`](./docs/language/data.md), [`typing.md`](./docs/language/typing.md))
- [`docs/stdlib.md`](./docs/stdlib.md): Standard library boundaries (strict-minimal scope, `Ord` unification, and WIT wrappers)
- [`docs/tooling.md`](./docs/tooling.md): Package resolution (`ROWA_PATH`), host-agnostic builds, and unhandled-effect sandboxing (`rowac` / `rowa`)
- [`docs/verification.md`](./docs/verification.md): Mechanized proofs, zero-trust translation validation, and trust boundary (TCB)
- [`docs/documentation.md`](./docs/documentation.md): Directory and Markdown tree normalization
