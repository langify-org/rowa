# Documentation Philosophy

> 日本語: [`documentation.ja.md`](./documentation.ja.md) | Root Philosophy: [`../PHILOSOPHY.md`](../PHILOSOPHY.md)

Defines how information is structured continuously from repository directories down to Markdown headings and lists.

## Tree Normalization

### Single Connected Tree

Models `Directory -> File (#) -> Section (##) -> Subgroup (###) -> List Item` as one continuous tree.

- Repeats no context already established by a parent directory or parent heading inside child filenames, subheadings, or list items.
- Aligns sibling nodes along the same classification axis, abstraction level, and grammatical shape.
- Introduces no single-child intermediate wrapper headings or directories.

### Semantic Markdown Syntax

Uses Markdown constructs strictly according to their structural type rather than visual styling.

- Encodes hierarchy depth solely via heading levels (`#`, `##`, `###`) without level jumps or decorative rules (`---`).
- Uses bullet lists (`-`) exclusively for unordered sets of homogeneous items.
- Uses numbered lists (`1.`) exclusively for sequences where execution or stage order matters.
- Writes in concise, direct declarative prose.

## Code and Prose Division

### Code as Specification

Maintains no standalone prose specification (`SPEC`); executable code and mechanized proofs are the specification.

- Expresses syntax, types, and runtime behavior directly through `src/`, `std/`, `tests/`, and `proof/`.
- Records non-obvious rationale (Why), memory invariants, and Lean theorem links in module-top header comments.

### Orthogonal Document Roles

Assigns each Markdown file a single non-overlapping responsibility.

- `README`: Language summary, model, usage commands, and Flake integration (user-facing entrypoint)
- `PHILOSOPHY` and `docs/`: Boundary between invariant core principles and evolving design areas
- `CONTRIBUTING` (`AGENTS.md` symlink): Full repository directory map, development approach, and verification/promotion workflow (shared contributor & agent source of truth)
