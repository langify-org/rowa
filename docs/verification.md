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

## Zero-Trust Translation Validation

### Untrusted Compiler Annotations

`Boundary.translationValidator` (`rowa-certify`) re-verifies every function emitted by `rowac dump-core` (including every function of the self-hosted compiler itself) from scratch without trusting compiler-attached expression type annotations.

- `Boundary.pureCoercion`: Pins `coerceAnn` at the type level as a stateless `Except` function incapable of accessing `StateM` or minting external context assumptions; coercions succeed strictly via syntactic equality, proved row permutation (`.conv`), or kernel-checked higher-order arrow/pair eta-expansion.
- `Boundary.tamper_forged_coercion_rejected` / `Boundary.tamper_forged_perform_rejected` / `Boundary.tamper_forged_recUpdate_rejected` / `Boundary.tamper_forged_traitCall_rejected` / `Boundary.tamper_negative_tvar_rejected`: Kernel-computed proofs (`rfl`) that `translationValidator` rejects forged coercions, forged `perform` return annotations, forged untouched field types on `recUpdate`, forged `traitCall` return types, and attempts to abuse negative skolem variables (`TVar(-1)`) as wildcards

### Closed External Assumption Algebra

Every external context entry in `Γ_ext` introduced while lowering a function into `checkCalculusExpr` belongs to the closed 9-constructor `VerifiedAssumption` inductive, partitioned exhaustively by `Boundary.TrustClass` and `Boundary.classifyAssumption`.

- **Mutually certified declarations** (`mutuallyCertifiedDecl`: `topFnRef`, `nominalIntro`, `effectOp`, `traitMethod`): Cross-declaration references unified against `CoreProgram`'s `fns`, `enums`, `effects`, and `traits` tables, where referenced function bodies are themselves certified in the same validation pass
- **Decomposed eliminator and local rules** (`coreEliminatorRule`: `matchElim`, `handleElim`, `resumeCont`, `lexicalMutCap`): Structural rules whose pattern bindings, match arms, `$args` effect payloads, rigid operation-polymorphic skolems, `resume` continuations, and `let mut` reads/writes are each individually checked through `checkCalculusExpr`
- **Trusted backend primitive contracts** (`trustedBackendPrimitive`: `primIntrinsic`): 75 closed `PrimOp` typing rules with zero wildcard fallthrough, enforcing Rank-2 `runSt`/`asyncScope` region non-escape and dual `Stream`/`Future` channel contracts

## Trust Boundary

### Passes Outside the Safety TCB

Compiler passes enumerated in `Boundary.UntrustedVerifiedPass` sit outside the type-and-effect safety TCB: any inference or desugaring bug that produces an ill-typed Core IR term is caught and rejected by `Boundary.translationValidator`.

- **Row-polymorphic type and effect inferencer** (`rowTypeAndEffectInferencer`: `src/infer/`): Union-Find unification, trait constraint resolution, Rank-2 region generalization, and pattern inference
- **Core IR lowering and slack elimination** (`coreLoweringAndSlackStripper`: `src/core/lower.rowa`): Concrete and structural trait desugaring and implicit row-slack variable stripping

### Components Inside the TCB

`Boundary.TrustedComponent` enumerates the four irreducible components that remain inside the TCB and their corresponding mitigations.

- **Surface intent and declaration tables** (`surfaceIntentAndDecls`: `src/frontend/`, declaration table construction, and `PrimOp` contracts): Trusting that parsed surface declarations (`fns`, `enums`, `effects`, `traits`) and built-in primitive typing rules faithfully capture language intent
- **Core JSON bridge** (`coreJsonBridge`: `coreProgramToJson` in `src/core/lower.rowa` and `proof/Bridge.lean`): 1:1 serialization and deserialization between `CoreProgram` and Lean `DumpProgram`
- **Core-to-Wasm backend** (`coreToWasmBackend`: `src/codegen/`): Selective CPS lowering, WasmGC layouts, and Component Model Canonical ABI emission, continuously cross-checked via Differential Conformance (`checks.conformance`) comparing live Wasmtime P3 execution against the independent Lean reference evaluator `Boundary.differentialOracle` (`proof/Eval.lean`)
- **Foundational execution engines** (`foundationalEngines`): The Lean 4 kernel (guarded by Nix evaluation-time zero-hole scanning), the Wasmtime WASI 0.3 runtime, and the Nix derivation sandbox enforcing the 3-stage self-hosting fixed point (`stage2.wasm == stage3.wasm`)

### Bidirectional Documentation Lock

Two mechanical gates prevent [`verification.ja.md`](./verification.ja.md) and [`verification.md`](./verification.md) from ever drifting out of sync with the proofs.

1. **Lean type lock** (`lake build Boundary`): [`proof/Boundary.lean`](../proof/Boundary.lean) pins every theorem signature, the exhaustive match over `VerifiedAssumption`, the pure type of `pureCoercion`, and the kernel `rfl` proofs of all five tamper-rejection theorems at Lean compile time.
2. **Nix evaluation-time bidirectional lock** (`docBoundarySyncHolds` in `nix/checks.nix`): Compares the exact set of public declarations in [`proof/Boundary.lean`](../proof/Boundary.lean) against the set of `` `Boundary.<ident>` `` references in both Japanese and English documents during `nix flake check` evaluation, failing immediately if either side adds, renames, or removes a symbol without the other.
