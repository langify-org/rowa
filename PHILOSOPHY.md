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

Arranges proofs, types, specifications, and implementations not as distinct tools but as one continuous observational refinement chain $M_0 \sqsupseteq M_1 \sqsupseteq M_2 \sqsupseteq M_3$ ordered by how essential each claim is to preserve. Each layer acts as a higher type over the layer beneath it, and every boundary crossing is a mechanically judged check that the lower layer refines the observable behavior of the upper one.

1. **Mechanized kernel theorems** ($M_0$): Universally quantified soundness and effect/region isolation in Lean 4 under `proof/`
2. **Static types, effect rows, and `.wit` capability contracts** ($M_1$): Value shapes and authority checked on every compilation
3. **Executable behavioral specifications** ($M_2$): Self-evident naive reference definitions and relational algebraic laws `law_*` in `*.spec.rowa`, erased from production binaries and acting as value- and protocol-level higher types over implementations
4. **Replaceable optimized implementations** ($M_3$): Balanced trees, CoW transients, caches, and compiler passes in `*.rowa`

- **Pinning claims by importance**: Locks non-negotiable guarantees in the most stable upper layers, leaving lower layers free to be swapped whenever they still refine the upper layer's observations.
- **Excluding same-layer tests, admitting upper-layer specifications**: Omits self-authored example tests within the implementation layer, since they replicate the author's assumptions and freeze internal tactics. Admits `*.spec.rowa` because it serves as a human-comprehended "upper type" (concise self-evident reference definitions or universally quantified relational laws $\forall x.\ P(x)$) that never freezes internal algorithms or representations and compresses human comprehension into minimal boundary definitions. Concrete input/output example vectors and hand-crafted per-bug scenario templates are strictly forbidden in `*.spec.rowa`, as they merely reintroduce example-test soup and defeat cognitive compression; input enumeration, fault injection, and counterexample shrinking are left to mechanical judges along a continuous assurance spectrum (small-scope exhaustive enumeration -> choice-stream differential PBT -> Lean 4 deductive proof).
- **Self-evident implementations**: Resolves complexity not by same-layer tests but by decomposing modules until their correctness is self-evident.
- **Continuous surface simplification**: Provided pinned upper-layer claims hold, treats surface syntax, layout, and implementation tactics as working hypotheses, simplifying them whenever practice exposes friction.

## Domain Philosophies

- [`docs/language/`](./docs/language/model.md): Language and compiler design ([`model.md`](./docs/language/model.md), [`data.md`](./docs/language/data.md), [`typing.md`](./docs/language/typing.md))
- [`docs/stdlib.md`](./docs/stdlib.md): Standard library boundaries (strict-minimal scope, `Ord` unification, and WIT wrappers)
- [`docs/tooling.md`](./docs/tooling.md): Package resolution (`ROWA_PATH`), host-agnostic builds, and unhandled-effect sandboxing (`rowac` / `rowa`)
- [`docs/verification.md`](./docs/verification.md): Mechanized proofs, zero-trust translation validation, and external-judge trust boundary (TCB)
- [`docs/documentation.md`](./docs/documentation.md): Directory and Markdown tree normalization
