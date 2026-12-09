# Verification and Trust Boundary

> 日本語: [`verification.ja.md`](./verification.ja.md) | Root Philosophy: [`../PHILOSOPHY.md`](../PHILOSOPHY.md) | Type-Locked Manifest: [`../proof/Boundary.lean`](../proof/Boundary.lean)

Defines what Rowa proves mechanically in Lean 4, what it re-verifies on every compilation at Core IR, and what remains inside the Trusted Computing Base (TCB), mapped 1:1 against the machine-checked declarations in [`proof/Boundary.lean`](../proof/Boundary.lean).

## Mechanized Guarantees

### Calculus and Concurrent Runtime

Proves the following theorems with zero unproven holes (`0 sorry`) over `CoreExpr`, covering Scoped Row Polymorphism, deep algebraic effect handlers, and Rank-2 regions (`St<h>`, `AsyncScope<h>`).

- `Boundary.theorem_preservation` / `Boundary.theorem_progress`: Single-step expression type preservation and progress into a value, reduction step, declared algebraic effect operation, or active region redex
- `Boundary.theorem_pure_effect_safety` / `Boundary.theorem_spawn_isolation`: Absence of unhandled algebraic effects under the pure row `/ {}`, and static impossibility of non-portable `.control` effects (0-shot abort or multi-shot continuation capture) crossing a concurrent `spawn` fiber boundary
- `Boundary.theorem_region_isolation`: Absence of leaked `St<h>` or `AsyncScope<h>` handles in any closed value or returned closure satisfying `RegionFreeTy`
- `Boundary.theorem_config_preservation` / `Boundary.theorem_config_progress` / `Boundary.theorem_effect_soundness`: Multi-step preservation, freedom from `awaitTask` and nursery join deadlocks, and freedom from Use-After-Scope faults on retired regions across nondeterministic concurrent fiber execution (`ConfigSteps`)

### Executable Kernel Checker

Bridges the declarative `HasType` judgment to a total, terminating executable certifier applicable to lowered compiler output.

- `Boundary.theorem_row_equiv_sound` / `Boundary.theorem_row_sub_sound`: Soundness of decidable Leijen scoped row-permutation equivalence (`checkTyEquiv`) and effect sub-row inclusion (`checkRowSub`)
- `Boundary.theorem_kernel_checker_sound` / `Boundary.theorem_certified_effect_soundness`: Proof that every `AnnotatedExpr` accepted with `.ok τ` by `checkCalculusExpr` satisfies `HasType` and inherits full concurrent delimited-effect and region soundness
- `Boundary.theorem_certified_fn_sound`: Theorem that for every function accepted by the per-function certifier `certifyDumpFn`, the lowered term satisfies `HasType` under the context "parameters + the reported assumption list `Γ_ext`". It holds for whatever the unproved validator and lowering produce. It does not state that the lowered term means the same as the source function.

## Zero-Trust Translation Validation

### Untrusted Compiler Annotations

`Boundary.translationValidator` (`rowa-certify`) re-verifies every function emitted by `rowac dump-core` (including every function of the self-hosted compiler itself) without trusting compiler-attached expression type annotations. The re-check runs twice: through the unproved validator `checkDumpExpr`, and through the proved checker `checkCalculusExpr` on the lowered term.

- `Boundary.pureCoercion`: Pins `coerceAnn` at the type level as a stateless `Except` function incapable of accessing `StateM` or minting external context assumptions; coercions succeed strictly via syntactic equality, proved row permutation (`.conv`), or kernel-checked higher-order arrow/pair eta-expansion.
- `Boundary.tamper_forged_coercion_rejected` / `Boundary.tamper_forged_perform_rejected` / `Boundary.tamper_forged_recUpdate_rejected` / `Boundary.tamper_forged_traitCall_rejected` / `Boundary.tamper_negative_tvar_rejected`: Kernel-computed proofs (`rfl`) that `translationValidator` rejects forged coercions, forged `perform` return annotations, forged untouched field types on `recUpdate`, forged `traitCall` return types, and attempts to abuse negative skolem variables (`TVar(-1)`) as wildcards

### External Assumptions and Certification Tiers

Each function body is lowered to an `AnnotatedExpr` and accepted by `checkCalculusExpr` under an external context `Γ_ext`. The resulting `HasType` is relative to `Γ_ext`, whose entries are restricted to the closed 9-constructor `VerifiedAssumption` inductive. `Boundary.TrustClass` and `Boundary.classifyAssumption` partition them exhaustively into three classes.

- **Declared interfaces** (`declaredInterface`: `topFnRef`, `nominalIntro`, `nominalElim`, `traitMethod`): References unified against `CoreProgram`'s `fns`, `enums`, and `traits` tables. A nominal `enum` is treated as an abstract data type with constructors `nominalIntro` and a one-step unfold `nominalElim` (`Enum<args> -> [C1(..) | ... | Cn(..)]`) whose type is determined by the declaration table alone. These remain inherently in a function-at-a-time check, and the referenced function bodies are checked in the same pass.
- **Undischarged gaps** (`undischargedGap`: `handleElim`, `effectOp`, `resumeCont`, `lexicalMutCap`): Control and state semantics that the lowering could not express in kernel syntax. At those sites, performing and discharging effects, continuation resumption, and mutable cell access themselves are assumed and lie outside the proof. They are to be eliminated, and no constructor is to be added.
- **Trusted backend primitive contracts** (`trustedBackendPrimitive`: `primIntrinsic`): Closed `PrimOp` typing rules with zero wildcard fallthrough

`Boundary.certificationTier` classifies each function from `Γ_ext` alone into three tiers, and `rowa-certify check` reports the function count per tier.

- **A** (`closed`): No assumptions. `Boundary.theorem_certified_effect_soundness` applies directly.
- **B** (`declOnly`): `HasType` assuming only declared interfaces and primitive contracts
- **C** (`hasGap`): At least one undischarged gap. `Boundary.tier_hasGap_iff` pins this criterion, and `Boundary.gap_classification_agrees` pins the agreement between the reported criterion and `Boundary.classifyAssumption`.

`certifyMaxGap` in `nix/checks.nix` pins an upper bound on the tier C function count; exceeding it fails `checks.certify`.

### Lowering of Effects

The core calculus gives one effect label exactly one `(paramTy, retTy)` pair, so effect rows are encoded into per-operation labels `E<args>::op` whose signatures are built from the declaration table.

- `perform` is lowered to the kernel construct `perform`. An operation of the form `op<a>(..) -> a` is treated as returning the empty variant, and its perform site is wrapped in `absurdVar`.
- `handle` is lowered to nested kernel `handle` constructs, one per operation. The operation clause is the curried lambda `paramTy -> (retTy -> τ / ε) -> τ / ε` required by the kernel rule, and `resume` is the lambda-bound continuation.
- An effect row of the core calculus is a multiset over user labels: a duplicated label is not absorbed (only a duplicated region label is). The calculus has no weakening rule for rows with a variable tail either. A call made inside a handler to a function whose row lacks the handled label is wrapped in the kernel construct `mask`. `mask<L>` skips the innermost handler frame for `L` and adds one `L` to the row of its body. Calls and performs that the clause of an inner operation makes under the outer labels are typed the same way.
- A function is first lowered entirely into kernel constructs and passed to `checkCalculusExpr`; only if it cannot be lowered or is rejected is the whole function re-lowered using `handleElim` / `resumeCont` / `lexicalMutCap`. Tiers are per function, so the latter is always tier C.
- Operations that are themselves type- or row-polymorphic (other than the empty-variant form above) are not lowered and remain undischarged gaps.
- Semantic difference: at run time and in the reference evaluator, the innermost handler is selected by effect name. When a function whose row variable is instantiated with the handled effect is called inside the handler, that handler captures the effect at run time, whereas in the kernel term with `mask` inserted it passes through to the outer handler. Type and effect soundness hold for the kernel term, but the lowering does not preserve meaning in this case.
- `Boundary.tamper_resume_wrong_type_rejected`: Kernel-computed proof that a `resume` with a value of a type other than the declared one is rejected

### Lowering of `let mut`

`let mut x = v; body` is lowered to a state-passing handler for a label `Local(x)$id` dedicated to the mutable cell.

- The scope is wrapped in the kernel construct `handle` with answer type `cellTy -> τ / ε` and operation parameter type `[get(()) | set(cellTy)]`. The whole handler is applied to the initial value.
- A read is `perform (get ())` and a write is `perform (set v)`; no assumption about the mutable cell is introduced.
- A cell captured by a closure appears as a label in that closure's effect row. The kernel checker rejects a call from a context whose row lacks the label.
- A call made inside the scope to a function whose row lacks the cell's label is wrapped in `mask`. At run time the mutable cell is a real cell that the callee cannot touch either, so this insertion agrees with the run-time meaning.
- A function containing a scope the core calculus cannot type, such as a closure that reads or writes the cell while its row does not record the label, falls back to the lowering that uses `lexicalMutCap` and is tier C.
- Semantic difference: at run time and in the reference evaluator, a mutable cell outside a multi-shot handler is restored to its value at capture time on every `resume`. In the state-passing handler the state carries over between branches. The cell has the same type in both, so type and effect soundness are unaffected, but the lowering does not preserve meaning here.
- `Boundary.tamper_let_mut_wrong_write_rejected`: Kernel-computed proof that writing a value of a type other than the cell's type is rejected

### Decision-Tree Lowering of `match`

A `match` is lowered without any per-site assumption into a decision tree of the kernel constructs `matchVar` / `absurdVar` / `ifElse`.

- A nominal `enum` is unfolded once through `nominalElim`, every constructor in declaration order is tested with `matchVar`, and the chain ends in `absurdVar` on the empty variant. An uncovered constructor has no kernel term, so exhaustiveness is enforced by construction.
- Each arm body is lowered exactly once as a join-point lambda that the leaves of the tree apply. A failed guard continues with the following rows.
- `Boundary.tamper_missing_ctor_match_rejected` / `Boundary.tamper_guard_only_match_rejected`: Kernel-computed proofs that a `match` omitting a constructor, and a `match` covering a constructor only by a guarded arm, are rejected

## Trust Boundary

### Passes Outside the Safety TCB

Compiler passes enumerated in `Boundary.UntrustedVerifiedPass` sit outside the type-and-effect safety TCB: any inference or desugaring bug that produces an ill-typed Core IR term is caught and rejected by `Boundary.translationValidator`.

- **Row-polymorphic type and effect inferencer** (`rowTypeAndEffectInferencer`: `src/infer/`): Union-Find unification, trait constraint resolution, Rank-2 region generalization, and pattern inference
- **Core IR lowering and slack elimination** (`coreLoweringAndSlackStripper`: `src/core/lower.rowa`): Concrete and structural trait desugaring and implicit row-slack variable stripping

### Components Inside the TCB

`Boundary.TrustedComponent` enumerates the five components that remain inside the TCB and their corresponding mitigations.

- **Surface intent and declaration tables** (`surfaceIntentAndDecls`: `src/frontend/`, declaration table construction, and `PrimOp` contracts): Trusting that parsed surface declarations (`fns`, `enums`, `effects`, `traits`) and built-in primitive typing rules faithfully capture language intent
- **Core JSON bridge** (`coreJsonBridge`: `coreProgramToJson` in `src/core/lower.rowa` and `proof/Bridge.lean`): 1:1 serialization and deserialization between `CoreProgram` and Lean `DumpProgram`
- **Lowering to kernel syntax** (`kernelLowering`: `lowerExprInfer` in `proof/Check.lean`): That lowering `DumpExpr` to `AnnotatedExpr` faithfully represents the original function. The proved checker guarantees typing of the lowered term; meaning preservation of the lowering is not proved.
- **Core-to-Wasm backend** (`coreToWasmBackend`: `src/codegen/`): Selective CPS lowering, WasmGC layouts, and Component Model Canonical ABI emission, continuously cross-checked via Differential Conformance (`checks.conformance`) comparing live Wasmtime P3 execution against the independent Lean reference evaluator `Boundary.differentialOracle` (`proof/Eval.lean`)
- **Foundational execution engines** (`foundationalEngines`): The Lean 4 kernel (guarded by Nix evaluation-time zero-hole scanning), the Wasmtime WASI 0.3 runtime, and the Nix derivation sandbox enforcing the 3-stage self-hosting fixed point (`stage2.wasm == stage3.wasm`)

### Bidirectional Documentation Lock

Two mechanical gates prevent [`verification.ja.md`](./verification.ja.md) and [`verification.md`](./verification.md) from ever drifting out of sync with the proofs.

1. **Lean type lock** (`lake build Boundary`): [`proof/Boundary.lean`](../proof/Boundary.lean) pins every theorem signature, the exhaustive match over `VerifiedAssumption`, the pure type of `pureCoercion`, and the kernel `rfl` proofs of all five tamper-rejection theorems at Lean compile time.
2. **Nix evaluation-time bidirectional lock** (`docBoundarySyncHolds` in `nix/checks.nix`): Compares the exact set of public declarations in [`proof/Boundary.lean`](../proof/Boundary.lean) against the set of `` `Boundary.<ident>` `` references in both Japanese and English documents during `nix flake check` evaluation, failing immediately if either side adds, renames, or removes a symbol without the other.
