# Verification and Trust Boundary

> 日本語: [`verification.ja.md`](./verification.ja.md) | Root Philosophy: [`../PHILOSOPHY.md`](../PHILOSOPHY.md) | Type-Locked Manifest: [`../proof/Boundary.lean`](../proof/Boundary.lean)

Defines what Lean 4 proves mechanically, what Core IR translation validation re-checks on every build, and what remains inside the Trusted Computing Base (TCB) or outside formal proof, mapped 1:1 against [`proof/Boundary.lean`](../proof/Boundary.lean).

## Verification Architecture

### Three-Layer Division

Proving the entire compiler in Lean (CompCert style) would freeze language evolution and forfeit Rowa-in-Rowa WebAssembly self-hosting, so Rowa splits assurance along the boundary between the invariant core and the evolving compiler.

- **Mechanized kernel calculus proofs**: Proves type and effect soundness in Lean 4 (`0 sorry`) over the minimal kernel calculus `CoreExpr` (`Row`, `handle`, `mask`, Rank-2 regions, concurrent fibers).
- **Per-compilation Core IR translation validation**: Leaves inference and desugaring unproved, re-checking every emitted Core IR function via `Boundary.translationValidator` (`rowa-certify`).
- **Differential conformance and self-hosting fixed point**: Keeps backend optimizations, selective CPS, and WasmGC emission free of rigid formal specs, validating them continuously against the independent Lean reference evaluator `Boundary.differentialOracle` (`proof/Eval.lean`) on Wasmtime and the 3-stage fixed point (`stage2.wasm == stage3.wasm`).

### Bidirectional Documentation Lock

Two mechanical gates prevent the Japanese and English documents from drifting out of sync with the Lean proofs.

1. **Lean type lock** (`lake build Boundary`): [`proof/Boundary.lean`](../proof/Boundary.lean) pins every theorem signature, the exhaustive assumption classification, and the kernel `rfl` tamper-rejection proofs at compile time.
2. **Architecture check lock** (`checks.arch`): Mechanically verifies exact set equality between the public declarations of [`proof/Boundary.lean`](../proof/Boundary.lean) and the `` `Boundary.<ident>` `` references in both documents alongside heading-tree parity.

### External Judges over Self-Authored Tests

Having the same author (human or AI) write both implementation and tests within the same stability layer replicates the author's assumptions without providing independent assurance; self-authored unit suites are therefore omitted by default.

- **Boundary-only verification**: Restricts automated checks strictly to passing the evolving implementation layer through higher-stability layers and external executable implementations (the Lean 4 kernel, `wasm-tools validate`, Wasmtime, and standard external tools) alongside mechanical repository-architecture locks.
- **Observational refinement and choice-stream bisimulation**: Unifies behavioral specifications (`*.spec.rowa ⊒ *.rowa`), compiler differential conformance (`Eval.lean == Wasmtime`), and external standard judges (`sha256sum` / `curl`) as one judgment: whether the lower layer refines the observations of the upper layer across a boundary. `*.spec.rowa` takes two forms, and its author writes no input enumeration, mocks, or counterexamples.
  - **Isomorphic reference implementations**: Same-named naive definitions. Opaque `pub type` ADTs are compared by multi-slot state-machine bisimulation synthesized from initializer, transition, and observer functions (catching CoW aliasing across branched versions); functions with `/ { E }` receive automatically synthesized free-monad operation traces and fault-injection handlers, comparing both return values and traces. When caching or batching legitimately changes the trace, equivalence is judged modulo the handler's state.
  - **Relational algebraic laws**: Properties without a reference model, written as `Bool`-returning `pub fn law_*` functions. Every `pub fn law_*` must be universally quantified over at least one generated input parameter (0-parameter example assertions are mechanically rejected by `checks.arch`), and hand-crafted scenario templates or concrete example vectors are prohibited in `*.spec.rowa`. Byte-level conformance against frozen external standards (RFC/FIPS digests, ciphers, codecs) is judged directly against external reference tools (`sha256sum`, `base64`, `openssl`, `curl`) in Nix rather than self-authored vector literals.
  - Both forms are driven by the single Choice-Stream engine of `"std/verify"`, chaining small-scope DFS exhaustive enumeration, 64-bit SplitMix64 random exploration, and automatic shortlex shrinking over one tape representation. Specification and implementation consume the identical post-input choice stream, so injected responses agree by construction.
- **Defect absorption**: Resolves defects not by accumulating isolated point-regression scripts, but by decomposing modules until their behavior is self-evident, tightening static type boundaries, or strengthening the formal translation validator.

## Mechanized Kernel Theorems

### Evaluation and Concurrency

Proves the following `0 sorry` theorems over single-step `CoreExpr` reduction and nondeterministic concurrent fiber execution (`ConfigSteps`).

- `Boundary.theorem_preservation` / `Boundary.theorem_progress`: Single-step type preservation and progress of closed terms into a value, reduction step, declared effect operation, or active region redex
- `Boundary.theorem_pure_effect_safety` / `Boundary.theorem_spawn_isolation`: Absence of unhandled user effects under the pure row `/ {}`, and static impossibility of `.control` effects crossing a kernel `.spawn` fiber boundary
- `Boundary.theorem_region_isolation`: Absence of leaked `St<h>` or `AsyncScope<h>` handles in any closed value or returned closure satisfying `RegionFreeTy`
- `Boundary.theorem_config_preservation` / `Boundary.theorem_config_progress` / `Boundary.theorem_effect_soundness`: Multi-step configuration preservation, freedom from nursery join deadlocks, and freedom from Use-After-Scope faults on retired regions

### Executable Kernel Checker

Connects the declarative `HasType` judgment to the total, decidable checker `checkCalculusExpr`.

- `Boundary.theorem_row_equiv_sound` / `Boundary.theorem_row_sub_sound`: Soundness of decidable scoped row-permutation equivalence (`checkTyEquiv`) and effect sub-row inclusion (`checkRowSub`)
- `Boundary.theorem_kernel_checker_sound` / `Boundary.theorem_certified_effect_soundness`: Proof that every term accepted by `checkCalculusExpr` satisfies `HasType`, and that closed pure terms (`Γ = []`, `ε = {}`) inherit concurrent effect and region soundness
- `Boundary.theorem_certified_fn_sound`: Proof that for every function accepted by `certifyDumpFn`, its lowered term satisfies `HasType` under `params ++ Γ_ext` regardless of what the unproved validator and lowering stages produced

## Core IR Translation Validation

### Validation Pipeline

Re-checks every function emitted by `rowac dump-core` (including the self-hosted compiler itself) one function at a time without trusting compiler type annotations.

1. **Annotation re-synthesis** (`proof/Check/Validate.lean`, unproved): `checkDumpExpr` synthesizes each node's `DumpTy` solely from declaration tables and closed `PrimOp` rules, compares it with the annotation, and checks lexical scoping of handler-clause rigid variables.
2. **Kernel lowering** (`proof/Check/Lower/`, unproved): Translates the validated function into an `AnnotatedExpr` under an external context `Γ_ext`; `Boundary.pureCoercion` (`coerceAnn`) is a stateless `Except` function restricted to exact match, row permutation, and eta-expansion, incapable of minting assumptions.
3. **Kernel acceptance** (`proof/Check/Pipeline.lean`, proved): The proved checker `checkCalculusExpr` judges the lowered term.

### External Assumptions and Tiers

Restricts `Γ_ext` to the closed 5-constructor `VerifiedAssumption` inductive and classifies each function via `Boundary.TrustClass`, `Boundary.classifyAssumption`, and `Boundary.certificationTier`.

- **A (`closed`)**: Functions with empty `Γ_ext`; closed parameterless pure functions inherit the kernel soundness theorem directly.
- **B (`declOnly`)**: Functions assuming only declaration-checked interfaces (`declaredInterface`: `topFnRef`, `nominalIntro`, `nominalElim`, `traitMethod`) and built-in primitive contracts (`trustedBackendPrimitive`: `primIntrinsic`).
- **C (`hasGap`)**: Tier for undischarged gaps (`undischargedGap`); `Boundary.tier_hasGap_iff` and `Boundary.gap_classification_agrees` pin the predicate, while `Boundary.theorem_zero_gap_assumptions` guarantees that tier C is unreachable (always `0`).

### Construct Lowering and Tamper Rejection

Lowers Core IR constructs into kernel syntax with zero gap assumptions and pins tamper rejection via kernel `rfl` proofs.

- **Annotation and rigid-ID tamper rejection**: Rejects forged coercions, forged `perform` return types, forged untouched `recUpdate` fields, inconsistent `traitCall` annotations, and negative type variable IDs outside a binding clause (`Boundary.tamper_forged_coercion_rejected` / `Boundary.tamper_forged_perform_rejected` / `Boundary.tamper_forged_recUpdate_rejected` / `Boundary.tamper_forged_traitCall_rejected` / `Boundary.tamper_negative_tvar_rejected`).
- **Monomorphic effects and `mask`**: Lowers operations to per-operation labels `E<args>::op` with nested kernel `handle` and curried `resume` continuations; both explicit surface `mask<E>` and implicit open-row call masks lower to kernel `mask` over multiset user-effect rows (`Boundary.tamper_resume_wrong_type_rejected`).
- **Operation-polymorphic handlers**: Validates lexical scoping and non-shadowing of negative rigid clause binders (`tyVars` / `rowVars`) and lowers clauses via `tyLam` / `rowLam` and local CPS to block skolem escape (`Boundary.tamper_op_poly_skolem_escape_rejected` / `Boundary.tamper_clause_skolem_shadow_rejected`).
- **Lexical mutable bindings (`let mut`)**: Lowers each mutable binding to a state-passing `handle` (`get` / `set`) on a dedicated label `Local(x)$id`, wrapping non-capturing calls in `mask` (`Boundary.tamper_let_mut_wrong_write_rejected`).
- **Pattern matching (`match`)**: Unfolds nominal `type` declarations via `nominalElim` into a `matchVar` / `absurdVar` / `ifElse` decision tree where uncovered constructors have no representable kernel term (`Boundary.tamper_missing_ctor_match_rejected` / `Boundary.tamper_guard_only_match_rejected`).
- **Rank-2 regions and `spawn` fiber linearity**: Lowers `__rt_run_st*` and `__rt_async_scope` (`std`'s `runSt` and `asyncScope`) to System F `tyLam` region quantification paired with a scoped capability `handle` (`Region(St)$r<h>` / `Region(AsyncScope)$r<h>`), blocking `Ref<h, T>`, `Task<h, T>`, `WasmArray<h, T>`, and `{ St<h> }` closure escapes (`Boundary.tamper_runSt_region_escape_rejected` / `Boundary.tamper_asyncScope_region_escape_rejected`). In addition, `proof/Check/Spawn.lean` independently re-runs the interprocedural fixed-point and `mask`-depth-aware frame-stack check to reject non-tail-resumptive, multi-shot, or `mask`-tunneled handlers across `__rt_task_spawn` and `__rt_fiber_spawn_bg` (`Boundary.tamper_spawn_control_escape_rejected` / `Boundary.tamper_spawn_masked_escape_rejected`).
- **First-class phantom Rank-2 arrows (`<h>(...) -> ...`)**: Validates that explicit Core IR `forall` / `ty_lam` / `ty_app` binders use negative rigid IDs strictly in phantom or region positions and lowers them directly to System F `forallTy` / `tyLam` / `tyApp`, rejecting value-handle escapes, effect-only thunk escapes, and non-phantom value quantifiers (`Boundary.tamper_rank2_handle_escape_rejected` / `Boundary.tamper_rank2_effect_thunk_escape_rejected` / `Boundary.tamper_rank2_non_phantom_rejected`).

## Trust Boundary and Unproved Scope

### Re-Checked Untrusted Passes

Passes in `Boundary.UntrustedVerifiedPass` cannot silently slip ill-typed expressions, non-exhaustive matches, skolem leaks, uncaptured local-cell accesses, Rank-2 region escapes, or non-linear `spawn` handler crossings past Core IR validation.

- **Row-polymorphic type and effect inferencer** (`rowTypeAndEffectInferencer`: `packages/rowac/infer/`): Unification, trait resolution, and pattern exhaustiveness inference
- **Core IR lowering and slack elimination** (`coreLoweringAndSlackStripper`: `packages/rowac/core/lower.rowa`): Trait desugaring, slack row-variable stripping, and `CMask` insertion

### Components Inside the TCB

`Boundary.TrustedComponent` enumerates the five components that remain trusted and their non-proof mitigations.

- **Surface intent and declaration tables** (`surfaceIntentAndDecls`): Parsing, construction of `fns`, `enums`, `effects`, and `traits` tables, and faithfulness of `PrimOp` typing rules to language intent
- **Core JSON bridge** (`coreJsonBridge`): 1:1 serialization and deserialization between `packages/rowac/core/lower.rowa` and `proof/Bridge.lean`
- **Lowering to kernel syntax** (`kernelLowering`): Faithfulness of `proof/Check/Lower/` when translating `DumpExpr` into `AnnotatedExpr`
- **Wasm codegen backend** (`coreToWasmBackend`): Inlining/handler specialization, selective CPS, and WasmGC / Component ABI emission in `packages/rowac/codegen/` (mitigated by Differential Conformance)
- **Foundational execution engines** (`foundationalEngines`): The Lean 4 kernel (guarded by zero-forbidden-token checks), Wasmtime WASI 0.3 runtime, and Nix build sandbox

### Explicit Non-Claims

To avoid overclaiming, the following boundaries remain explicitly outside mechanized proof today.

- **Semantic preservation of kernel lowering**: `lowerExpr` is not proved to preserve operational meaning. In particular, at runtime and in `Eval.lean` a `let mut` cell inside a multi-shot handler rewinds to its captured value on each `resume` while a cell outside it carries mutations across branches, and the state-passing handler lowering is not proved to reproduce this behavior (the proof covers type soundness only).
- **`PrimOp` contracts and `spawn` linearity re-checking**: While `__rt_run_st*` and `__rt_async_scope` region scoping is enforced in the kernel via `tyLam` and capability `handle` frames, individual intrinsics (`__wasm_*`, `__cm_*`, `__rt_task_*`) remain `primIntrinsic` assumptions (tier B) rather than the kernel calculus's built-in store/nursery redexes. Likewise, because the kernel calculus's `SpawnSafe` premise forbids open row variables, `spawn` handler linearity over open-row functions is re-checked by `proof/Check/Spawn.lean` (an unproved checker outside `checkCalculusExpr`).
- **Whole-program linking and termination**: Translation validation runs function-by-function without a whole-program linking theorem discharging `topFnRef` / `traitMethod` assumptions into one closed term, and proves partial soundness rather than termination of general recursion.
- **Formal Wasm backend equivalence**: Semantic preservation from Core IR to WebAssembly bytecode is validated empirically via Differential Conformance and the 3-stage self-hosting fixed point rather than a mechanized backend proof.
