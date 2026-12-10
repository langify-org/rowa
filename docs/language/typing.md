# Type Checking and Semantic Boundaries

> 日本語: [`typing.ja.md`](./typing.ja.md) | Parent Model: [`model.md`](./model.md) | Data & Nominalization: [`data.md`](./data.md)

Defines the zero-silent-discard principles governing surface-to-Core type/effect checking and the semantic invariants of primitive operators and total ordering.

## Zero Silent Discard and Explicit Boundaries

### Complete Annotation and Literal Validation

Checks every type annotation and scalar literal written in source rather than parsing and discarding unverified syntax.

- **Unified lambda and function parameters**: Unifies inline parameter type annotations on lambdas (`fn(x: Ty) => ...`) under the exact same rules as top-level `fn` declarations, inferring parameter types only when omitted.
- **Omnidirectional effect-row validation**: Validates effect existence and type-argument arity uniformly across `fn` headers, arrow types `(A) -> B / { ... }`, `let` annotations, `trait` method signatures, and `mask<E>` expressions.
- **Checked integer literal bounds**: Rejects out-of-range 32-bit `Int` and 64-bit `Int64` (`L`-suffixed) literals at compile time rather than silently wrapping two's-complement arithmetic.

### Consistent Effect Elision

Determines the meaning of an omitted `/ { ... }` effect clause from a single rule: whether an inference context exists.

- **Contexts with inference (`fn` implementations and arrow types `(A) -> B`)**: Omitting `/ { ... }` denotes effect polymorphism (a fresh inferred effect row), keeping higher-order functions polymorphic over caller effects without boilerplate.
- **Bodyless contract declarations (`trait` method signatures)**: Like `pub effect` operations, `trait` method declarations have no body from which to infer effects and therefore require an explicit `/ {}` or `/ { e }` effect row rather than silently defaulting to pure `/ {}`.

### Explicit Value Discard and Monomorphic Local Bindings

Prevents values and unconstrained type variables from silently disappearing or collapsing behind the programmer's back.

- **`Unit` enforcement on intermediate block expressions**: Requires every non-final expression `e1` in `{ e1; e2 }` to have type `Unit`, requiring `let _ = e1` to discard non-`Unit` results. This statically eliminates both newline unary-minus hazards (`a\n - b`) under semicolon elision and accidental dropping of `Result` values.
- **Monomorphic local `let` and no silent `Unit` defaulting**: Restricts polymorphic generalization to top-level `fn` SCCs while keeping local `let` bindings monomorphic (*Let Should Not Be Generalized*), and rejects unconstrained ambiguous local type variables instead of silently defaulting them to `Unit`.

### First-Class Phantom Rank-2 Arrow Types

Supports first-class Rank-2 function types `<h>(...) -> Ret / { ... }` so region-scoped capabilities (`runSt`, `asyncScope`, `Map.build`, and user-defined scoped transactions) compose as ordinary values without dedicated keywords or runtime boxing.

- **Strict phantom and region-only quantification**: Validates across every type annotation that each quantified parameter `<h>` appears solely in region slots (such as `Ref<h, T>`) or phantom type-argument positions of nominal `type` and `effect` declarations. Because runtime value layouts never depend on `<h>`, explicit Core IR `ty_lam` / `ty_app` nodes (certified in System F) erase cleanly at WasmGC codegen entry with zero boxing or ABI overhead.
- **Static skolem non-escape**: Instantiates `<h>` as a fresh rigid skolem at each callback boundary and rejects any escape of scoped handles or `{ Eff<h> }` closures through return types, outer effect rows, row-variable tails, or captured environments.

## Operator and Total-Order Invariants

### Pure Operator Desugaring and Orphan Coherence

Fixes the surface operator vocabulary and precedence in the grammar while eliminating privileged operator nodes from Core IR in favor of ordinary pure (`/ {}`) method and trait dispatch.

- **Static `/ {}` purity enforcement**: Desugars short-circuit `&&` and `||` directly to `if` expressions and resolves every other operator (arithmetic, bitwise, unary `-`/`!`, comparison, concatenation `++`, and indexing `[]`) to a pure (`/ {}`) inherent method (supporting heterogeneous operands and custom `index`) or `"std"` operator trait, statically rejecting effectful operator implementations.
- **Coherence (orphan rule)**: Outside `"std"`, permits `impl Trait for Type` only when the current module defines either `Trait` or `Type`, and permits inherent `impl Type` only within the module defining nominal `Type`, preventing `import`-dependent operator hijacking.

### Signed Arithmetic vs Logical Right Shift

Separates signed arithmetic shifts from unsigned bit-extraction shifts on two's-complement `Int` and `Int64`.

- **`>>` (arithmetic right shift `Shr` / `shr_s`)**: Preserves the sign bit (`-4 >> 1 == -2`), matching the signed semantics of `/`, `%`, and `<`.
- **`>>>` (logical right shift `UShr` / `shr_u`)**: Zero-fills high bits, making unsigned bit manipulation in cryptography, encoding, and binary serialization explicit in source.

### Total-Order Contract and Floating Point

Preserves `Ord` strictly as a mathematical total order that can never corrupt balanced-tree invariants in `Map`, `Set`, or `binarySearch`.

- Because IEEE 754 `Float` violates reflexivity and total ordering in the presence of `NaN`, `Float` implements `PartialOrd` rather than `Ord` (keeping direct IEEE 754 `<`, `<=`, `>`, `>=` comparisons while statically rejecting `Map<Float, _>` keys).
- Deterministic sorting over floating-point values uses the canonical bit-level total comparator `Float.totalCmp` paired with `Array.sortBy`.
