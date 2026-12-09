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

`Boundary.translationValidator` (`rowa-certify`) re-verifies every function emitted by `rowac dump-core` (including every function of the self-hosted compiler itself) without trusting compiler-attached expression type annotations. The re-check has two stages. The unproved validator `checkDumpExpr` (`proof/Check/Validate.lean`) is the sole owner of `DumpTy`-level checks: it synthesizes the type of every node from its children and the declaration tables and compares it with the annotation. Only a function that passes it is given to the lowering (`proof/Check/Lower/`), which reads annotations without comparing them again. The proved checker `checkCalculusExpr` judges the lowered term. Both stages share the declaration-table resolvers (`proof/Check/Decl.lean`).

- `Boundary.pureCoercion`: Pins `coerceAnn` at the type level as a stateless `Except` function incapable of accessing `StateM` or minting external context assumptions; coercions succeed strictly via syntactic equality, proved row permutation (`.conv`), or kernel-checked higher-order arrow/pair eta-expansion.
- `Boundary.tamper_forged_coercion_rejected` / `Boundary.tamper_forged_perform_rejected` / `Boundary.tamper_forged_recUpdate_rejected` / `Boundary.tamper_forged_traitCall_rejected` / `Boundary.tamper_negative_tvar_rejected`: Kernel-computed proofs (`rfl`) that `translationValidator` rejects forged coercions, forged `perform` return annotations, forged untouched field types on `recUpdate`, forged `traitCall` return types, and attempts to abuse a negative type variable ID outside any handler clause that binds it as a wildcard

### External Assumptions and Certification Tiers

Each function body is lowered to an `AnnotatedExpr` and accepted by `checkCalculusExpr` under an external context `Γ_ext`. The resulting `HasType` is relative to `Γ_ext`, whose entries are restricted to the closed 5-constructor `VerifiedAssumption` inductive. `Boundary.TrustClass` and `Boundary.classifyAssumption` classify every constructor, and `Boundary.theorem_zero_gap_assumptions` proves at the type level that zero constructors belong to `undischargedGap`.

- **Declared interfaces** (`declaredInterface`: `topFnRef`, `nominalIntro`, `nominalElim`, `traitMethod`): References unified against `CoreProgram`'s `fns`, `enums`, and `traits` tables. A nominal `enum` is treated as an abstract data type with constructors `nominalIntro` and a one-step unfold `nominalElim` (`Enum<args> -> [C1(..) | ... | Cn(..)]`) whose type is determined by the declaration table alone. These remain inherently in a function-at-a-time check, and the referenced function bodies are checked in the same pass.
- **Trusted backend primitive contracts** (`trustedBackendPrimitive`: `primIntrinsic`): Closed `PrimOp` typing rules with zero wildcard fallthrough

`Boundary.certificationTier` classifies each function from `Γ_ext` alone into tiers, and `rowa-certify check` reports the function count per tier.

- **A** (`closed`): No assumptions. `Boundary.theorem_certified_effect_soundness` applies directly.
- **B** (`declOnly`): `HasType` assuming only declared interfaces and primitive contracts
- **C** (`hasGap`): Tier for undischarged gaps. `Boundary.tier_hasGap_iff` and `Boundary.gap_classification_agrees` pin the classification criterion, while `Boundary.theorem_zero_gap_assumptions` guarantees that tier C is unreachable (always `0`).

`certifyMaxGap = 0` in `nix/checks.nix` locks `C = 0` across local and CI checks.

### Lowering of Effects

The core calculus gives one effect label exactly one `(paramTy, retTy)` pair, so monomorphic effect rows are encoded into per-operation labels `E<args>::op` whose signatures are built from the declaration table.

- `perform` is lowered to the kernel construct `perform`. An operation of the form `op<a>(..) -> a` whose type variable is absent from its parameters is treated as returning the empty variant, and its perform site is wrapped in `absurdVar`.
- A `handle` over monomorphic operations is lowered to nested kernel `handle` constructs, one per operation. The operation clause is the curried lambda `paramTy -> (retTy -> τ / ε) -> τ / ε` required by the kernel rule, and `resume` is the lambda-bound continuation.
- A `handle` with type- or row-polymorphic operations (`op<a, r>(..) -> ..`) binds each operation clause once via `letIn` as a System F / row-polymorphic continuation-passing handler quantified with `tyLam` / `rowLam`, and lowers the handled body via local selective CPS instantiating each `perform` site with `tyApp` / `rowApp`. The kernel checker mechanically enforces that operation-polymorphic skolem variables never escape into the handler answer type, outer effect row, or external assumptions.
- The rigid variables bound by an operation-polymorphic clause are explicit on the Core IR clause itself (`tyVars` / `rowVars`) and have negative IDs. They are the only negative type or row variable IDs in Core IR; every ID declared by a declaration table or a function is non-negative. `checkDumpExpr` checks their lexical scope: the binder counts match the operation declaration, the binders of one clause are distinct, a clause never rebinds a rigid variable of an enclosing clause, and a negative ID occurs only in the parameter types, result type, and body of a clause that binds it.
- An effect row of the core calculus is a multiset over user labels: a duplicated label is not absorbed (only a duplicated region label is). The calculus has no weakening rule for rows with a variable tail either. Both explicit surface `mask<E>` expressions and implicit masks inserted by `src/core/lower.rowa` (`insertScopedMasksCore`) when an open-row call runs under an active effect row containing surplus user effect labels lower to the same `CMask` primitive; the kernel calculus (`mask<L>`), the 3-tier WasmGC runtime (`LMask` popping the per-effect evidence stack plus per-frame heap prompts for masked aborting handlers), and the reference evaluator `Eval.lean` (`Outcome.underMask`) all execute identical lexically scoped tunneling semantics (skipping one innermost `L` frame to resolve against the outer handler).
- `Boundary.tamper_resume_wrong_type_rejected` / `Boundary.tamper_op_poly_skolem_escape_rejected` / `Boundary.tamper_clause_skolem_shadow_rejected`: Kernel-computed proofs that resuming with a value of the wrong type, leaking an operation-polymorphic skolem variable into the handler answer type, or rebinding a rigid variable of an enclosing clause in an inner clause, is rejected

### Lowering of `let mut`

`let mut x = v; body` is lowered to a state-passing handler for a label `Local(x)$id` dedicated to the mutable cell.

- The scope is wrapped in the kernel construct `handle` with answer type `cellTy -> τ / ε` and operation parameter type `[get(()) | set(cellTy)]`. The whole handler is applied to the initial value.
- A read is `perform (get ())` and a write is `perform (set v)`; no assumption about the mutable cell is introduced.
- A cell captured by a closure appears as a label in that closure's effect row. Inline `runSt` / `asyncScope` region thunks and `handle` blocks do not form closure boundaries and carry enclosing active cell labels; the kernel checker rejects any call from a context whose row lacks a required cell label.
- A call made inside the scope to a function whose row lacks the cell's label is wrapped in `mask`. At run time the mutable cell is a real cell that the callee cannot touch either, so this insertion agrees with the run-time meaning.
- Semantic difference: at run time and in the reference evaluator, a mutable cell outside a multi-shot handler is restored to its value at capture time on every `resume`. In the state-passing handler the state carries over between branches. The cell has the same type in both, so type and effect soundness are unaffected, but the lowering does not preserve meaning here.
- `Boundary.tamper_let_mut_wrong_write_rejected`: Kernel-computed proof that writing a value of a type other than the cell's type is rejected

### Decision-Tree Lowering of `match`

A `match` is lowered without any per-site assumption into a decision tree of the kernel constructs `matchVar` / `absurdVar` / `ifElse`.

- A nominal `enum` is unfolded once through `nominalElim`, every constructor in declaration order is tested with `matchVar`, and the chain ends in `absurdVar` on the empty variant. An uncovered constructor has no kernel term, so exhaustiveness is enforced by construction.
- Each arm body is lowered exactly once as a join-point lambda that the leaves of the tree apply. A failed guard continues with the following rows.
- `Boundary.tamper_missing_ctor_match_rejected` / `Boundary.tamper_guard_only_match_rejected`: Kernel-computed proofs that a `match` omitting a constructor, and a `match` covering a constructor only by a guarded arm, are rejected

## Trust Boundary

### Division of Verification Strategy

Rowa deliberately does not write or prove the entire compiler in Lean (CompCert style). Locking surface desugaring and backend optimization passes into end-to-end equivalence proofs would freeze language evolution and forfeit Rowa-in-Rowa WebAssembly self-hosting. Instead, Rowa partitions assurance along the boundary between the invariant core and the evolving surface into three orthogonal layers.

- **Mechanized proofs of the invariant calculus**: Proves soundness once and for all in Lean 4 (`0 sorry`) strictly over the minimal kernel calculus (`Row`, `handle`, `mask`, Rank-2 regions, concurrent fibers).
- **Per-compilation translation validation**: Leaves type inference and desugaring unproved, re-verifying their Core IR output on every build via a zero-trust validator so frontend passes can evolve freely outside the safety TCB.
- **Differential conformance and self-hosting fixed point**: Keeps backend passes (higher-order and tail-resumptive handler specialization, selective CPS, WasmGC and Component ABI emission) free of rigid formal performance or structural specs, validating semantic preservation empirically via Differential Conformance (`Eval.lean` vs Wasmtime) and the 3-stage self-hosting fixed point (`stage2.wasm == stage3.wasm`).

### Passes Outside the Safety TCB

Compiler passes enumerated in `Boundary.UntrustedVerifiedPass` sit outside the type-and-effect safety TCB: any inference or desugaring bug that produces an ill-typed Core IR term is caught and rejected by `Boundary.translationValidator`.

- **Row-polymorphic type and effect inferencer** (`rowTypeAndEffectInferencer`: `src/infer/`): Union-Find unification, trait constraint resolution, Rank-2 region generalization, and pattern inference
- **Core IR lowering and slack elimination** (`coreLoweringAndSlackStripper`: `src/core/lower.rowa`): Concrete and structural trait desugaring and implicit row-slack variable stripping

### Components Inside the TCB

`Boundary.TrustedComponent` enumerates the five components that remain inside the TCB and their corresponding mitigations.

- **Surface intent and declaration tables** (`surfaceIntentAndDecls`: `src/frontend/`, declaration table construction, and `PrimOp` contracts): Trusting that parsed surface declarations (`fns`, `enums`, `effects`, `traits`) and built-in primitive typing rules faithfully capture language intent
- **Core JSON bridge** (`coreJsonBridge`: `coreProgramToJson` in `src/core/lower.rowa` and `proof/Bridge.lean`): 1:1 serialization and deserialization between `CoreProgram` and Lean `DumpProgram`
- **Lowering to kernel syntax** (`kernelLowering`: `lowerExpr` in `proof/Check/Lower/`): That lowering `DumpExpr` to `AnnotatedExpr` faithfully represents the original function. The proved checker guarantees typing of the lowered term; meaning preservation of the lowering is not proved.
- **Core-to-Wasm backend** (`coreToWasmBackend`: `src/codegen/`): Selective CPS lowering, WasmGC layouts, and Component Model Canonical ABI emission, continuously cross-checked via Differential Conformance (`checks.conformance`) comparing live Wasmtime P3 execution against the independent Lean reference evaluator `Boundary.differentialOracle` (`proof/Eval.lean`)
- **Foundational execution engines** (`foundationalEngines`): The Lean 4 kernel (guarded by Nix evaluation-time zero-hole scanning), the Wasmtime WASI 0.3 runtime, and the Nix derivation sandbox enforcing the 3-stage self-hosting fixed point (`stage2.wasm == stage3.wasm`)

### Bidirectional Documentation Lock

Two mechanical gates prevent [`verification.ja.md`](./verification.ja.md) and [`verification.md`](./verification.md) from ever drifting out of sync with the proofs.

1. **Lean type lock** (`lake build Boundary`): [`proof/Boundary.lean`](../proof/Boundary.lean) pins every theorem signature, the exhaustive match over `VerifiedAssumption`, the pure type of `pureCoercion`, and the kernel `rfl` proofs of all tamper-rejection theorems at Lean compile time.
2. **Nix evaluation-time bidirectional lock** (`docBoundarySyncHolds` in `nix/checks.nix`): Compares the exact set of public declarations in [`proof/Boundary.lean`](../proof/Boundary.lean) against the set of `` `Boundary.<ident>` `` references in both Japanese and English documents during `nix flake check` evaluation, failing immediately if either side adds, renames, or removes a symbol without the other.
