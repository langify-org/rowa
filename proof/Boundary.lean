import Soundness
import Check
import Eval

/-!
# Type-Locked Soundness & Trusted Computing Base Manifest (`Boundary.lean`)

This module is the machine-checked contract between Rowa's Lean 4 proofs (`proof/`) and its
verification architecture documentation (`docs/verification.ja.md`, `docs/verification.md`).

1. **Type-Pinned Soundness Theorems**: Re-exports the core calculus, region isolation, concurrent
   fiber, and executable kernel-checker theorems with explicit type signatures so any weakening
   fails `lake build Boundary`.
2. **Closed Assumption & Pure Coercion Witnesses**: Witnesses at the type level that `coerceAnn`
   is stateless (`Except`, unable to fabricate external context entries) and exhaustively
   classifies all 5 `VerifiedAssumption` constructors into explicit trust classes, and that
   none of them is an undischarged core-semantics gap (`Ω`).
3. **Adversarial Tamper-Rejection Proofs**: Proves by kernel definitional reduction (`rfl`) that forged
   compiler annotations on coercions, `perform`, `recUpdate`, `traitCall`, a negative type
   variable id outside a handler clause that binds it, a handler clause that rebinds a rigid
   variable of an enclosing clause, non-exhaustive `match` expressions, ill-typed `resume`,
   Rank-2 region escapes from `runSt` and `asyncScope`, and non-portable or `mask`-tunneled
   handlers crossing `spawn` fiber boundaries are rejected by `certifyDumpProgram`.
4. **Bidirectional Documentation Lock**: `tests/compiler/arch.rowa` (`checks.arch`) parses every
   public declaration in this file and every `` `Boundary.<ident>` `` reference in both
   `docs/verification.ja.md` and `docs/verification.md`, failing `nix flake check` on any mismatch.
-/

namespace Rowa.Boundary

open Rowa.Soundness
open Rowa.Bridge
open Rowa.Check
open Rowa.Eval

/-! ## 1. Type-Pinned Core Calculus & Concurrent Runtime Theorems -/

/-- Single-step expression subject reduction (`Step` preserves `HasType`). -/
theorem theorem_preservation :
    ∀ {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy} {e e' : CoreExpr} {τ : CoreTy},
      HasType sig S [] ε e τ → Step e e' → HasType sig S [] ε e' τ :=
  @Rowa.Soundness.preservation

/-- Single-step expression progress with algebraic effects and region redexes. -/
theorem theorem_progress :
    ∀ {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy} {e : CoreExpr} {τ : CoreTy},
      HasType sig S [] ε e τ → ProgressResult ε e :=
  @Rowa.Soundness.progress_with_effects

/-- Closed pure (`/ {}`) expressions never perform an unhandled user algebraic effect. -/
theorem theorem_pure_effect_safety :
    ∀ {sig : EffSig} {S : StoreCtx} {ctx : EvalCtx} {eff : String} {v : CoreExpr} {τ : CoreTy}
      {n : Nat},
      ctx.free eff 0 = some n →
      HasType sig S [] .empty (ctx.plug (.perform eff v)) τ →
      False :=
  @Rowa.Soundness.pure_no_unhandled_perform

/-- Non-portable `.control` effects (0-shot abort or multi-shot capture) never cross `spawn`. -/
theorem theorem_spawn_isolation :
    ∀ {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy} {sc : CoreExpr}
      {ctx : EvalCtx} {eff : String} {v : CoreExpr} {τ : CoreTy},
      (sig eff).mode = .control →
      ∀ {n : Nat}, ctx.free eff 0 = some n →
      HasType sig S [] ε (.spawn sc (.lam (ctx.plug (.perform eff v)))) τ →
      False :=
  @Rowa.Soundness.control_effect_never_crosses_spawn

/-- Closed values of `h`-region-free types contain zero leaked `St<h>` or `AsyncScope<h>` handles. -/
theorem theorem_region_isolation :
    ∀ {sig : EffSig} {S : StoreCtx} {ε : Row CoreTy} {h : Nat} {v : CoreExpr} {τ : CoreTy},
      IsValue v →
      HasType sig S [] ε v τ →
      RegionFreeTy h τ = true →
      NoLeakedRegionHandle h v = true :=
  @Rowa.Soundness.value_no_leaked_region

/-- Multi-step nondeterministic concurrent configuration preservation (`ConfigSteps`). -/
theorem theorem_config_preservation :
    ∀ {sig : EffSig} {S : StoreCtx} {c₁ c₂ : Config} {τ : CoreTy},
      WfConfig sig S c₁ τ →
      ConfigSteps c₁ c₂ →
      ∃ S', StoreExt S S' ∧ WfConfig sig S' c₂ τ :=
  @Rowa.Soundness.config_steps_preservation

/-- Concurrent configuration progress without nursery deadlocks or retired-region faults. -/
theorem theorem_config_progress :
    ∀ {sig : EffSig} {S : StoreCtx} {cfg : Config} {τ : CoreTy},
      WfConfig sig S cfg τ →
      (IsValue cfg.main ∧ ∀ t ∈ cfg.tasks, IsValue t.expr) ∨ ∃ cfg', ConfigStep cfg cfg' :=
  @Rowa.Soundness.config_progress

/-- End-to-end concurrent delimited-effect and Rank-2 region soundness for `CoreExpr`. -/
theorem theorem_effect_soundness :
    ∀ {sig : EffSig} {prog : CoreExpr} {cfg : Config} {τ : CoreTy},
      NoActiveFrames prog = true →
      HasType sig emptyStore [] .empty prog τ →
      ConfigSteps (initConfig prog) cfg →
      (IsValue cfg.main ∧ (∀ t ∈ cfg.tasks, IsValue t.expr) ∧
        ∃ S, HasType sig S [] .empty cfg.main τ) ∨
      ∃ cfg', ConfigStep cfg cfg' :=
  @Rowa.Soundness.effect_soundness

/-- Soundness of decidable Leijen scoped row-permutation type equivalence (`checkTyEquiv`). -/
theorem theorem_row_equiv_sound :
    ∀ {t₁ t₂ : CoreTy}, checkTyEquiv t₁ t₂ = true → TyEquiv t₁ t₂ :=
  @Rowa.Check.checkTyEquiv_sound

/-- Soundness of decidable effect sub-row inclusion (`checkRowSub`). -/
theorem theorem_row_sub_sound :
    ∀ {r₁ r₂ : Row CoreTy}, checkRowSub r₁ r₂ = true → RowSub r₁ r₂ :=
  @Rowa.Check.checkRowSub_sound

/-- Soundness of the executable kernel calculus typechecker (`checkCalculusExpr`). -/
theorem theorem_kernel_checker_sound :
    ∀ {sig : EffSig} {Γ : Ctx} {ε : Row CoreTy} {e : AnnotatedExpr} {τ : CoreTy},
      checkCalculusExpr sig Γ ε e = .ok τ →
      HasType sig emptyStore Γ ε e.erase τ :=
  @Rowa.Check.checkCalculusExpr_sound

/-- Soundness of the per-function certifier: every function accepted by `certifyDumpFn` has a
    lowered term that satisfies `HasType` under the context `params ++ Γ_ext`, where `Γ_ext` is
    exactly the reported assumption list. The validator and the lowering are not trusted for
    this: the statement holds for whatever they produce. It does not say that the term means the
    same as the source function (`TrustedComponent.kernelLowering`). -/
theorem theorem_certified_fn_sound :
    ∀ {g : ValidatorGlobal} {decl : DumpFnDecl} {assumptions : List VerifiedAssumption},
      certifyDumpFn g decl = .ok assumptions →
      ∃ c : LoweredFn, c.assumptions = assumptions ∧
        HasType (effSigOfEntries c.sigEntries) emptyStore
          (c.params ++ assumptions.map VerifiedAssumption.ty) c.eff c.term.erase c.ret := by
  intro g decl assumptions h
  unfold certifyDumpFn at h
  cases hC : certifyDumpFnCert g decl with
  | error e => simp [hC, Except.map] at h
  | ok c =>
      simp only [hC, Except.map, Except.ok.injEq] at h
      subst h
      exact ⟨c, rfl, certifyDumpFnCert_sound hC⟩

/-- End-to-end concurrent soundness for every closed program certified by `checkCalculusExpr`. -/
theorem theorem_certified_effect_soundness :
    ∀ {sig : EffSig} {e : AnnotatedExpr} {cfg : Config} {τ : CoreTy},
      NoActiveFrames e.erase = true →
      checkCalculusExpr sig [] .empty e = .ok τ →
      ConfigSteps (initConfig e.erase) cfg →
      (IsValue cfg.main ∧ (∀ t ∈ cfg.tasks, IsValue t.expr) ∧
        ∃ S, HasType sig S [] .empty cfg.main τ) ∨
      ∃ cfg', ConfigStep cfg cfg' :=
  @Rowa.Check.checkCalculusExpr_effect_soundness

/-! ## 2. Zero-Trust Translation Validation & Assumption Classification -/

/-- Type-level witness that `coerceAnn` is a pure `Except` function (no `StateM` access):
    it can never mint a `VerifiedAssumption` or trust an unproved compiler coercion. -/
def pureCoercion : Nat → CoreTy → CoreTy → AnnotatedExpr → Except String AnnotatedExpr :=
  @Rowa.Check.coerceAnn

/-- Trust class of each assumption slot in `Γ_ext` during `certifyDumpFn`.
    - `declaredInterface` (`Δ`): a declaration the function links against. Legitimate in a
      function-at-a-time check; the referenced function bodies are certified in the same pass.
    - `undischargedGap` (`Ω`): core control/state semantics that the lowering does not yet express
      in kernel syntax. The kernel proof says nothing about these; they are to be eliminated.
    - `trustedBackendPrimitive`: the type contract of a built-in `PrimOp`. -/
inductive TrustClass where
  | declaredInterface
  | undischargedGap
  | trustedBackendPrimitive
  deriving DecidableEq, Repr

/-- Exhaustive classification of all 5 `VerifiedAssumption` constructors. Adding any new
    constructor to `VerifiedAssumption` forces a compile-time update here and in the docs. -/
def classifyAssumption : VerifiedAssumption → TrustClass
  | .topFnRef _ _       => .declaredInterface
  | .nominalIntro _ _ _ => .declaredInterface
  | .nominalElim _ _    => .declaredInterface
  | .traitMethod _ _ _  => .declaredInterface
  | .primIntrinsic _ _  => .trustedBackendPrimitive

/-- `classifyAssumption` and the tier predicate `VerifiedAssumption.isGap` used by the
    `rowa-certify` report agree on which constructors are undischarged gaps. -/
theorem gap_classification_agrees :
    ∀ a : VerifiedAssumption, a.isGap = (classifyAssumption a == .undischargedGap) := by
  intro a; cases a <;> rfl

/-- Universal zero-gap theorem: no `VerifiedAssumption` constructor is an undischarged gap,
    so `certifyDumpFn` can never accept a function via an unproved core-semantics gap assumption. -/
theorem theorem_zero_gap_assumptions :
    ∀ a : VerifiedAssumption, a.isGap = false := by
  intro a; cases a <;> rfl

/-- Per-function certification tier (A `closed` / B `declOnly` / C `hasGap`) derived from `Γ_ext`. -/
def certificationTier : List VerifiedAssumption → CertTier :=
  @Rowa.Check.classifyTier

/-- A function is reported as tier C exactly when its `Γ_ext` contains an undischarged gap. -/
theorem tier_hasGap_iff :
    ∀ as : List VerifiedAssumption,
      certificationTier as = .hasGap ↔ as.any VerifiedAssumption.isGap = true := by
  intro as
  unfold certificationTier classifyTier
  cases as with
  | nil => simp
  | cons a rest =>
      by_cases h : (a :: rest).any VerifiedAssumption.isGap = true
      · simp [h]
      · simp [h]

/-- Whole-program Core IR translation validator (`rowa-certify` entrypoint). -/
def translationValidator : DumpProgram → Except String CertReport :=
  @Rowa.Check.certifyDumpProgram

/-- Independent Lean 4 reference evaluator for differential conformance against Wasmtime P3. -/
def differentialOracle : DumpProgram → String → Nat → Except String String :=
  @Rowa.Eval.evalDumpProgram

/-! ## 3. Explicit Trusted Computing Base (TCB) Partition -/

/-- Compiler passes excluded from the type-and-effect safety TCB because their Core IR output is
    re-verified from scratch on every certified build by `translationValidator`. -/
inductive UntrustedVerifiedPass where
  | rowTypeAndEffectInferencer
  | coreLoweringAndSlackStripper
  deriving DecidableEq, Repr

/-- Components that remain inside Rowa's Trusted Computing Base (TCB). -/
inductive TrustedComponent where
  | surfaceIntentAndDecls
  | coreJsonBridge
  | kernelLowering
  | coreToWasmBackend
  | foundationalEngines
  deriving DecidableEq, Repr

/-! ## 4. Kernel-Proved Adversarial Tamper-Rejection Theorems -/

private def mkSingleFnProg
    (fn : DumpFnDecl)
    (effects : List DumpEffectInfo := [])
    (traits : List DumpTraitInfo := []) : DumpProgram :=
  { enums := [], effects := effects, traits := traits, impls := [], fns := [fn] }

private def fixtureForgedCoercion : DumpProgram :=
  mkSingleFnProg {
    isPub := true
    name := "forgedCoercion"
    tyVars := []
    rowVars := []
    constraints := []
    params := [("x", .int)]
    ret := .str
    eff := .empty
    body := .var "x" .str
  }

private def fixtureForgedPerform : DumpProgram :=
  mkSingleFnProg
    (fn := {
      isPub := true
      name := "forgedPerform"
      tyVars := []
      rowVars := []
      constraints := []
      params := []
      ret := .str
      eff := .extend "Ask" (.enumTy "$args" [.int]) .empty
      body := .perform "Ask" "ask" [] .str
    })
    (effects := [{
      name := "Ask"
      tyParams := [10]
      ops := [{
        name := "ask"
        tyVars := []
        rowVars := []
        params := []
        ret := .var 10
      }]
    }])

private def fixtureForgedRecUpdate : DumpProgram :=
  let baseTy : DumpTy := .record (.extend "a" .int (.extend "b" .int .empty))
  let forgedTy : DumpTy := .record (.extend "a" .int (.extend "b" .str .empty))
  mkSingleFnProg {
    isPub := true
    name := "forgedRecUpdate"
    tyVars := []
    rowVars := []
    constraints := []
    params := [("r", baseTy)]
    ret := forgedTy
    eff := .empty
    body := .recUpdate (.var "r" baseTy) [("a", .lit (.int 1))] forgedTy
  }

private def fixtureForgedTraitCall : DumpProgram :=
  mkSingleFnProg
    (fn := {
      isPub := true
      name := "forgedTraitCall"
      tyVars := [5]
      rowVars := []
      constraints := [{ traitName := "Eq", tyVar := 5 }]
      params := [("x", .var 5), ("y", .var 5)]
      ret := .int
      eff := .empty
      body := .traitCall "Eq" "eq" (.var 5) [] [] [.var "x" (.var 5), .var "y" (.var 5)] .empty .int
    })
    (traits := [{
      name := "Eq"
      paramVar := 1
      methods := [{
        name := "eq"
        selfTyVar := 1
        extraTyVars := []
        extraBounds := []
        rowVars := []
        params := [.var 1, .var 1]
        ret := .bool
        eff := .empty
      }]
    }])

private def fixtureForgedNegativeTVar : DumpProgram :=
  mkSingleFnProg {
    isPub := true
    name := "forgedNegativeTVar"
    tyVars := []
    rowVars := []
    constraints := []
    params := [("x", .var (-1))]
    ret := .int
    eff := .empty
    body := .var "x" .int
  }

private def colorEnum : DumpEnumInfo :=
  { name := "Color", tyVars := [], ctors := [{ name := "Red", fields := [] }, { name := "Green", fields := [.int] }] }

private def colorTy : DumpTy := .enumTy "Color" []

private def mkColorMatchProg (arms : List (DumpPat × Option DumpExpr × DumpExpr)) : DumpProgram :=
  {
    enums := [colorEnum]
    effects := []
    traits := []
    impls := []
    fns := [{
      isPub := true
      name := "colorCode"
      tyVars := []
      rowVars := []
      constraints := []
      params := [("c", colorTy)]
      ret := .int
      eff := .empty
      body := .matchExpr (.var "c" colorTy) arms .int
    }]
  }

private def redArm : DumpPat × Option DumpExpr × DumpExpr :=
  (.enumPat colorTy "Color" "Red" [], none, .lit (.int 0))

private def greenArm : DumpPat × Option DumpExpr × DumpExpr :=
  (.enumPat colorTy "Color" "Green" [(.var "n" .int, .int)], none, .var "n" .int)

private def fixtureExhaustiveMatch : DumpProgram := mkColorMatchProg [redArm, greenArm]

private def fixtureMissingCtorMatch : DumpProgram := mkColorMatchProg [greenArm]

private def fixtureGuardOnlyMatch : DumpProgram :=
  mkColorMatchProg [
    redArm,
    (.enumPat colorTy "Color" "Green" [(.var "n" .int, .int)], some (.lit (.bool true)), .var "n" .int)
  ]

private def askEffect : DumpEffectInfo :=
  { name := "Ask", tyParams := [], ops := [{ name := "ask", tyVars := [], rowVars := [], params := [], ret := .int }] }

private def mkAskHandlerProg (resumeArg : DumpExpr) : DumpProgram :=
  {
    enums := []
    effects := [askEffect]
    traits := []
    impls := []
    fns := [{
      isPub := true
      name := "askOne"
      tyVars := []
      rowVars := []
      constraints := []
      params := []
      ret := .int
      eff := .empty
      body := .handle ["Ask"] (.perform "Ask" "ask" [] .int)
        [{ eff := "Ask", op := "ask", tyVars := [], rowVars := [], params := [], ret := .int, body := .resume resumeArg .int }] .empty .int
    }]
  }

private def fixtureHandledAsk : DumpProgram := mkAskHandlerProg (.lit (.int 1))

private def fixtureResumeWrongType : DumpProgram := mkAskHandlerProg (.lit (.str "one"))

private def mkCounterProg (written : DumpExpr) (writtenTy : DumpTy) : DumpProgram :=
  {
    enums := []
    effects := []
    traits := []
    impls := []
    fns := [{
      isPub := true
      name := "counter"
      tyVars := []
      rowVars := []
      constraints := []
      params := []
      ret := .int
      eff := .empty
      body := .letMut "n" (.lit (.int 0)) .int
        (.letIn "_" (.mutSet "n" written writtenTy) .unit (.mutGet "n" .int) .int) .int
    }]
  }

private def fixtureLetMutCounter : DumpProgram := mkCounterProg (.lit (.int 5)) .int

private def fixtureLetMutWrongWrite : DumpProgram := mkCounterProg (.lit (.str "five")) .str

private def progTy : DumpTy := .arrow [] .int (.var 7)

private def callProg : DumpExpr := .app (.var "prog" progTy) [] (.var 7) .int

private def mkOpenRowProg (name : String) (body : DumpExpr) : DumpProgram :=
  {
    enums := []
    effects := [askEffect]
    traits := []
    impls := []
    fns := [{
      isPub := true
      name := name
      tyVars := []
      rowVars := [7]
      constraints := []
      params := [("prog", progTy)]
      ret := .int
      eff := .var 7
      body := body
    }]
  }

private def fixtureOpenRowLetMut : DumpProgram :=
  mkOpenRowProg "withCell"
    (.letMut "n" (.lit (.int 0)) .int
      (.letIn "_" (.mutSet "n" callProg .int) .unit (.mutGet "n" .int) .int) .int)

private def fixtureOpenRowHandle : DumpProgram :=
  mkOpenRowProg "withAsk"
    (.handle ["Ask"] (.letIn "x" callProg .int (.perform "Ask" "ask" [] .int) .int)
      [{ eff := "Ask", op := "ask", tyVars := [], rowVars := [], params := [], ret := .int, body := .resume (.lit (.int 1)) .int }] (.var 7) .int)

/-- Forging a mismatched type annotation (`Int` disguised as `String`) is rejected. -/
theorem tamper_forged_coercion_rejected :
    (certifyDumpProgram fixtureForgedCoercion).isOk = false :=
  rfl

/-- Forging the return annotation of `perform Ask.ask()` against `Ask<Int>` is rejected. -/
theorem tamper_forged_perform_rejected :
    (certifyDumpProgram fixtureForgedPerform).isOk = false :=
  rfl

/-- Forging an untouched field's type on `recUpdate` (`{ ...r, a = 1 }`) is rejected. -/
theorem tamper_forged_recUpdate_rejected :
    (certifyDumpProgram fixtureForgedRecUpdate).isOk = false :=
  rfl

/-- Forging a `traitCall` return annotation against its declared `DumpTraitInfo` is rejected. -/
theorem tamper_forged_traitCall_rejected :
    (certifyDumpProgram fixtureForgedTraitCall).isOk = false :=
  rfl

/-- Exploiting a negative skolem variable (`TVar(-1)`) as a wildcard for `Int` is rejected. -/
theorem tamper_negative_tvar_rejected :
    (certifyDumpProgram fixtureForgedNegativeTVar).isOk = false :=
  rfl

/- Build-time evaluated (not kernel-reduced) positive control for the two rejection theorems
   below: the exhaustive variant of the same fixture is certified, and its only assumption is
   the declaration-derived unfold interface (`nominalElim`), so it is tier B with no gap. -/
#guard (certifyDumpProgram fixtureExhaustiveMatch).toOption.map (fun r => (r.tierB, r.tierC)) == some (1, 0)

-- Reducing the whole certifier on the two `match` fixtures needs slightly more than the default
-- heartbeat budget.
set_option maxHeartbeats 400000 in
/-- A `match` that omits a constructor has no kernel term and is rejected. -/
theorem tamper_missing_ctor_match_rejected :
    (certifyDumpProgram fixtureMissingCtorMatch).isOk = false :=
  rfl

set_option maxHeartbeats 400000 in
/-- A constructor covered only by a guarded arm is not exhaustive and is rejected. -/
theorem tamper_guard_only_match_rejected :
    (certifyDumpProgram fixtureGuardOnlyMatch).isOk = false :=
  rfl

/- Build-time evaluated positive control: a handler that performs and resumes one operation is
   lowered to the kernel `perform` / `handle` constructs with no assumption at all (tier A). -/
#guard (certifyDumpProgram fixtureHandledAsk).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (1, 0, 0)

/-- Resuming `Ask.ask() -> Int` with a `String` is rejected. -/
theorem tamper_resume_wrong_type_rejected :
    (certifyDumpProgram fixtureResumeWrongType).isOk = false :=
  rfl

/- Build-time evaluated positive control: a `let mut` cell that is written and read is lowered to
   a kernel state handler (`handle` with state-passing clauses) with no assumption (tier A). -/
#guard (certifyDumpProgram fixtureLetMutCounter).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (1, 0, 0)

/-- Writing a `String` into a `let mut` cell of type `Int` is rejected. -/
theorem tamper_let_mut_wrong_write_rejected :
    (certifyDumpProgram fixtureLetMutWrongWrite).isOk = false :=
  rfl

/- Build-time evaluated controls for `checkRowSub`: user effect labels form a multiset, so a
   duplicated user label is not absorbed (it is one more handler frame, crossed with `mask`);
   a duplicated region label still is (`RowSub.drop_dup`); a label missing on the right is refused. -/
#guard !checkRowSub (.extend "a" .unit (.extend "a" .unit .empty)) (.extend "a" .unit .empty)
#guard checkRowSub (.extend (effSt 0) (.region 0) (.extend (effSt 0) (.region 0) .empty))
  (.extend (effSt 0) (.region 0) .empty)
#guard !checkRowSub (.extend "a" .unit (.extend "b" .unit .empty)) (.extend "a" .unit .empty)

/- Build-time evaluated positive controls for `mask`: a `let mut` scope and a handler body that
   call a function of an open row `e` run under the row `{L | e}`, which no weakening reaches from
   `e`. The lowering wraps the call in `mask L`, so both are certified by the kernel checker with
   no assumption (tier A) instead of falling back to a gap. -/
#guard (certifyDumpProgram fixtureOpenRowLetMut).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (1, 0, 0)
#guard (certifyDumpProgram fixtureOpenRowHandle).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (1, 0, 0)

/- Controls for the kernel checker on `mask`: it consumes exactly one occurrence of its label, so
   a masked perform is accepted under two occurrences and refused under one (the term
   `handle L (mask L (perform L ()))` would otherwise be typed as pure and get stuck). -/
#guard (checkCalculusExpr sigAB [] (.extend "B" .unit (.extend "B" .unit .empty))
  (.mask "B" (.perform "B" .unit))).isOk
#guard !(checkCalculusExpr sigAB [] (.extend "B" .unit .empty) (.mask "B" (.perform "B" .unit))).isOk

/- Controls for the kernel checker on `tyLam`, independent of the validator's scope rule for clause
   binders: entering the binder shifts the outer context, so the bound `tvar 0` is distinct from
   every outer type. An outer value of the outer variable (seen as `tvar 1` inside) is accepted at
   `tvar 1` and refused at the bound `tvar 0`, and a value of the bound type cannot be passed to an
   outer function whose domain is the outer variable, so it cannot leak into the outer context. -/
#guard (checkCalculusExpr sigAB [.tvar 0] .empty (.tyLam (.app (.lam (.tvar 1) .empty (.var 0)) (.var 0)))).isOk
#guard !(checkCalculusExpr sigAB [.tvar 0] .empty (.tyLam (.app (.lam (.tvar 0) .empty (.var 0)) (.var 0)))).isOk
#guard !(checkCalculusExpr sigAB [.arrow (.tvar 0) .int .empty] .empty
  (.tyLam (.lam (.tvar 0) .empty (.app (.var 1) (.var 0))))).isOk

private def polyPipeEffect : DumpEffectInfo :=
  {
    name := "PolyPipe"
    tyParams := []
    ops := [{ name := "bounce", tyVars := [10], rowVars := [], params := [.var 10], ret := .var 10 }]
  }

private def fixtureOpPolyBounce : DumpProgram :=
  {
    enums := []
    effects := [polyPipeEffect]
    traits := []
    impls := []
    fns := [{
      isPub := true
      name := "polyBounceOk"
      tyVars := []
      rowVars := []
      constraints := []
      params := []
      ret := .int
      eff := .empty
      body := .handle ["PolyPipe"] (.perform "PolyPipe" "bounce" [.lit (.int 42)] .int)
        [{ eff := "PolyPipe", op := "bounce", tyVars := [-101], rowVars := [], params := [("v", .var (-101))], ret := .var (-101), body := .resume (.var "v" (.var (-101))) .int }]
        .empty .int
    }]
  }

private def fixtureOpPolySkolemEscape : DumpProgram :=
  {
    enums := []
    effects := [polyPipeEffect]
    traits := []
    impls := []
    fns := [{
      isPub := true
      name := "polyBounceEscape"
      tyVars := []
      rowVars := []
      constraints := []
      params := [("z", .var (-101))]
      ret := .var (-101)
      eff := .empty
      body := .handle ["PolyPipe"]
        (.letIn "_" (.perform "PolyPipe" "bounce" [.lit (.int 42)] .int) .int
          (.var "z" (.var (-101))) (.var (-101)))
        [{ eff := "PolyPipe", op := "bounce", tyVars := [-101], rowVars := [], params := [("v", .var (-101))], ret := .var (-101), body := .var "v" (.var (-101)) }]
        .empty (.var (-101))
    }]
  }

/- Positive control for operation-polymorphic `handle`: `PolyPipe.bounce<a>(a) -> a` is lowered via
   System F `tyLam`/`tyApp` and local selective CPS with zero assumptions (tier A). -/
#guard (certifyDumpProgram fixtureOpPolyBounce).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (1, 0, 0)

/-- Leaking the rigid variable of an operation-polymorphic clause into the handler answer type
    and the function signature is rejected: a negative id is in scope only inside the clause
    that binds it. The lowering also quantifies the clause with `tyLam`, so the kernel checker
    scopes the binder as well. -/
theorem tamper_op_poly_skolem_escape_rejected :
    (certifyDumpProgram fixtureOpPolySkolemEscape).isOk = false :=
  rfl

private def polyTapEffect : DumpEffectInfo :=
  {
    name := "PolyTap"
    tyParams := []
    ops := [{ name := "tap", tyVars := [11], rowVars := [], params := [.var 11], ret := .var 11 }]
  }

/-- `handle { PolyPipe.bounce(41) } with { bounce(v) => { let w = handle { PolyTap.tap(1) }
    with { tap(u) => { let keep = v; resume(u) } }; resume(v) } }`, where the inner clause binds
    the rigid variable `innerId` and reads the outer clause's parameter `v`. -/
private def mkNestedOpPolyProg (innerId : Int) : DumpProgram :=
  let outerTy : DumpTy := .var (-101)
  let innerTy : DumpTy := .var innerId
  let innerHandle : DumpExpr :=
    .handle ["PolyTap"] (.perform "PolyTap" "tap" [.lit (.int 1)] .int)
      [{ eff := "PolyTap", op := "tap", tyVars := [innerId], rowVars := [],
         params := [("u", innerTy)], ret := innerTy,
         body := .letIn "keep" (.var "v" outerTy) outerTy (.resume (.var "u" innerTy) .int) .int }]
      .empty .int
  {
    enums := []
    effects := [polyPipeEffect, polyTapEffect]
    traits := []
    impls := []
    fns := [{
      isPub := true
      name := "nestedOpPoly"
      tyVars := []
      rowVars := []
      constraints := []
      params := []
      ret := .int
      eff := .empty
      body := .handle ["PolyPipe"] (.perform "PolyPipe" "bounce" [.lit (.int 41)] .int)
        [{ eff := "PolyPipe", op := "bounce", tyVars := [-101], rowVars := [],
           params := [("v", outerTy)], ret := outerTy,
           body := .letIn "w" innerHandle .int (.resume (.var "v" outerTy) .int) .int }]
        .empty .int
    }]
  }

private def fixtureNestedOpPoly : DumpProgram := mkNestedOpPolyProg (-102)

private def fixtureClauseSkolemShadow : DumpProgram := mkNestedOpPolyProg (-101)

/- Positive control for nested operation-polymorphic handlers: the inner clause binds its own
   rigid variable and reads a parameter typed at the outer clause's rigid variable. Both clauses
   are quantified separately and the function is certified with zero assumptions (tier A). -/
#guard (certifyDumpProgram fixtureNestedOpPoly).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (1, 0, 0)

/-- An inner handler clause that rebinds the rigid variable of an enclosing clause would make the
    two variables indistinguishable; it is rejected. -/
theorem tamper_clause_skolem_shadow_rejected :
    (certifyDumpProgram fixtureClauseSkolemShadow).isOk = false :=
  rfl

private def st0Eff : DumpRow DumpTy := .extend "St" (.region 0) .empty
private def ref0IntTy : DumpTy := .ref (.region 0) .int

private def fixtureRunStPureOk : DumpProgram :=
  mkSingleFnProg {
    isPub := true
    name := "runStPureOk"
    tyVars := []
    rowVars := []
    constraints := []
    params := []
    ret := .int
    eff := .empty
    body := .prim "__rt_run_st" none
      [.lam [] (.lit (.int 42)) st0Eff (.arrow [] .int st0Eff)] .int
  }

private def fixtureRunStRefOk : DumpProgram :=
  mkSingleFnProg {
    isPub := true
    name := "runStRefOk"
    tyVars := []
    rowVars := []
    constraints := []
    params := []
    ret := .int
    eff := .empty
    body := .prim "__rt_run_st" none
      [.lam []
        (.letIn "r" (.prim "__wasm_struct_new_ref" none [.lit (.int 21)] ref0IntTy) ref0IntTy
          (.prim "__wasm_struct_get_ref" none [.var "r" ref0IntTy] .int) .int)
        st0Eff (.arrow [] .int st0Eff)] .int
  }

/-- Forged `__rt_run_st` leaking a stateful `{ St<0> }` closure disguised under a stripped `() -> Int / {}`
    return annotation. -/
private def fixtureRunStClosureEscape : DumpProgram :=
  let innerClosTy : DumpTy := .arrow [] .int st0Eff
  let forgedPureClosTy : DumpTy := .arrow [] .int .empty
  mkSingleFnProg {
    isPub := true
    name := "runStClosureEscape"
    tyVars := []
    rowVars := []
    constraints := []
    params := []
    ret := forgedPureClosTy
    eff := .empty
    body := .prim "__rt_run_st" none
      [.lam []
        (.letIn "r" (.prim "__wasm_struct_new_ref" none [.lit (.int 1)] ref0IntTy) ref0IntTy
          (.lam [] (.prim "__wasm_struct_get_ref" none [.var "r" ref0IntTy] .int) st0Eff innerClosTy)
          innerClosTy)
        st0Eff (.arrow [] innerClosTy st0Eff)]
      forgedPureClosTy
  }

private def asyncScopeEnums : List DumpEnumInfo := [
  { name := "AsyncScope", tyVars := [1], ctors := [{ name := "__AsyncScope", fields := [] }] },
  { name := "Task", tyVars := [1, 2], ctors := [{ name := "__Task", fields := [] }] }
]

private def scope0Ty : DumpTy := .enumTy "AsyncScope" [.region 0]
private def task0IntTy : DumpTy := .enumTy "Task" [.region 0, .int]
private def scope0Eff : DumpRow DumpTy := .extend "AsyncScope" (.region 0) .empty

private def fixtureAsyncScopeOk : DumpProgram :=
  {
    enums := asyncScopeEnums
    effects := []
    traits := []
    impls := []
    fns := [{
      isPub := true
      name := "asyncScopeOk"
      tyVars := []
      rowVars := []
      constraints := []
      params := []
      ret := .int
      eff := .empty
      body := .prim "__rt_async_scope" none
        [.lam [("s", scope0Ty)]
          (.letIn "t"
            (.prim "__rt_task_spawn" none
              [.var "s" scope0Ty, .lam [] (.lit (.int 42)) .empty (.arrow [] .int .empty)]
              task0IntTy)
            task0IntTy
            (.prim "__rt_task_await" none [.var "t" task0IntTy] .int)
            .int)
          scope0Eff (.arrow [scope0Ty] .int scope0Eff)]
        .int
    }]
  }

private def fixtureAsyncScopeTaskEscape : DumpProgram :=
  {
    enums := asyncScopeEnums
    effects := []
    traits := []
    impls := []
    fns := [{
      isPub := true
      name := "asyncScopeTaskEscape"
      tyVars := []
      rowVars := []
      constraints := []
      params := []
      ret := task0IntTy
      eff := .empty
      body := .prim "__rt_async_scope" none
        [.lam [("s", scope0Ty)]
          (.prim "__rt_task_spawn" none
            [.var "s" scope0Ty, .lam [] (.lit (.int 42)) .empty (.arrow [] .int .empty)]
            task0IntTy)
          scope0Eff (.arrow [scope0Ty] task0IntTy scope0Eff)]
        task0IntTy
    }]
  }

private def mkSpawnHandlerProg (name : String) (outerClauseBody : DumpExpr)
    (wrapInnerMask : Bool) : DumpProgram :=
  let askEff : DumpRow DumpTy := .extend "Ask" .unit .empty
  let innerAskEff : DumpRow DumpTy :=
    if wrapInnerMask then .extend "Ask" .unit askEff else askEff
  let scopeWithAsk : DumpRow DumpTy := .extend "AsyncScope" (.region 0) innerAskEff
  let performExpr : DumpExpr :=
    if wrapInnerMask then .mask "Ask" (.perform "Ask" "ask" [] .int) .int
    else .perform "Ask" "ask" [] .int
  let scopeCall : DumpExpr :=
    .prim "__rt_async_scope" none
      [.lam [("s", scope0Ty)]
        (.letIn "t"
          (.prim "__rt_task_spawn" none
            [.var "s" scope0Ty, .lam [] performExpr innerAskEff (.arrow [] .int innerAskEff)]
            task0IntTy)
          task0IntTy
          (.prim "__rt_task_await" none [.var "t" task0IntTy] .int)
          .int)
        scopeWithAsk (.arrow [scope0Ty] .int scopeWithAsk)]
      .int
  let handledBody : DumpExpr :=
    if wrapInnerMask then
      .handle ["Ask"] scopeCall
        [{ eff := "Ask", op := "ask", tyVars := [], rowVars := [], params := [], ret := .int,
           body := .resume (.lit (.int 1)) .int }]
        askEff .int
    else
      scopeCall
  {
    enums := asyncScopeEnums
    effects := [askEffect]
    traits := []
    impls := []
    fns := [{
      isPub := true
      name := name
      tyVars := []
      rowVars := []
      constraints := []
      params := []
      ret := .int
      eff := .empty
      body := .handle ["Ask"] handledBody
        [{ eff := "Ask", op := "ask", tyVars := [], rowVars := [], params := [], ret := .int,
           body := outerClauseBody }]
        .empty .int
    }]
  }

private def fixtureSpawnTailHandlerOk : DumpProgram :=
  mkSpawnHandlerProg "spawnTailOk" (.resume (.lit (.int 7)) .int) false

private def fixtureSpawnControlEscape : DumpProgram :=
  mkSpawnHandlerProg "spawnAbortBad" (.lit (.int 0)) false

private def fixtureSpawnMaskedEscape : DumpProgram :=
  mkSpawnHandlerProg "spawnMaskedAbortBad" (.lit (.int 0)) true

/- Positive controls for Rank-2 `runSt`, `asyncScope`, and 1-shot tail-resumptive `handle` across
   `asyncSpawn`: a pure `runSt` lowers to `tyLam` + scoped `handle` with zero assumptions (tier A),
   while `refNew`/`refGet` and `asyncScope`/`asyncSpawn` use only primitive contracts (tier B). -/
#guard (certifyDumpProgram fixtureRunStPureOk).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (1, 0, 0)
#guard (certifyDumpProgram fixtureRunStRefOk).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (0, 1, 0)
#guard (certifyDumpProgram fixtureAsyncScopeOk).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (0, 1, 0)
#guard (certifyDumpProgram fixtureSpawnTailHandlerOk).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (0, 1, 0)

/-- Leaking a stateful `{ St<h> }` closure out of `runSt` (even under a stripped `/ {}` annotation)
    is rejected. -/
theorem tamper_runSt_region_escape_rejected :
    (certifyDumpProgram fixtureRunStClosureEscape).isOk = false :=
  rfl

/-- Leaking a region-scoped `Task<h, Int>` handle out of `asyncScope` is rejected. -/
theorem tamper_asyncScope_region_escape_rejected :
    (certifyDumpProgram fixtureAsyncScopeTaskEscape).isOk = false :=
  rfl

/-- Intercepting an operation across `asyncSpawn` with a non-tail-resumptive (0-shot aborting)
    handler is rejected by `Check/Spawn.lean`. -/
theorem tamper_spawn_control_escape_rejected :
    (certifyDumpProgram fixtureSpawnControlEscape).isOk = false :=
  rfl

/-- Tunneling past an inner tail-resumptive handler via `mask` to an outer aborting handler across
    `asyncSpawn` is rejected by `Check/Spawn.lean`. -/
theorem tamper_spawn_masked_escape_rejected :
    (certifyDumpProgram fixtureSpawnMaskedEscape).isOk = false :=
  rfl

/-! ### Controls for First-Class Phantom Rank-2 `forallTy`, `tyLam`, and `tyApp` -/

private def rank2TxEnum : DumpEnumInfo :=
  { name := "Tx", tyVars := [1], ctors := [{ name := "MkTx", fields := [.int] }] }

private def rank2SqlEff : DumpEffectInfo :=
  {
    name := "SqlTx"
    tyParams := [1]
    ops := [{ name := "exec", tyVars := [], rowVars := [], params := [.int], ret := .int }]
  }

private def mkRank2TxForallTy (skId : Int) (resTy : DumpTy) : DumpTy :=
  let hTy : DumpTy := .var skId
  let txTy : DumpTy := .enumTy "Tx" [hTy]
  let eff : DumpRow DumpTy := .extend "SqlTx" (.enumTy "$args" [hTy]) .empty
  .forallTy [skId] [txTy] resTy eff

private def rank2WithTxFn : DumpFnDecl :=
  let aTy : DumpTy := .var 2
  let cbForall : DumpTy := mkRank2TxForallTy (-101) aTy
  let txUnit : DumpTy := .enumTy "Tx" [.unit]
  let sqlUnitEff : DumpRow DumpTy := .extend "SqlTx" (.enumTy "$args" [.unit]) .empty
  let instArrow : DumpTy := .arrow [txUnit] aTy sqlUnitEff
  {
    isPub := true
    name := "withTx"
    tyVars := [2]
    rowVars := []
    constraints := []
    params := [("f", cbForall)]
    ret := aTy
    eff := .empty
    body := .handle ["SqlTx"]
      (.app (.tyApp (.var "f" cbForall) [.unit] instArrow)
        [.enumCtor "Tx" "MkTx" [.lit (.int 1)] txUnit] sqlUnitEff aTy)
      [{ eff := "SqlTx", op := "exec", tyVars := [], rowVars := [],
         params := [("q", .int)], ret := .int,
         body := .resume (.var "q" .int) aTy }]
      .empty aTy
  }

private def fixtureRank2TxOk : DumpProgram :=
  let sk : Int := -102
  let txSk : DumpTy := .enumTy "Tx" [.var sk]
  let sqlSkEff : DumpRow DumpTy := .extend "SqlTx" (.enumTy "$args" [.var sk]) .empty
  let cbForallInt : DumpTy := mkRank2TxForallTy sk .int
  let withTxArrow : DumpTy := .arrow [mkRank2TxForallTy (-101) .int] .int .empty
  {
    enums := [rank2TxEnum]
    effects := [rank2SqlEff]
    traits := []
    impls := []
    fns := [
      rank2WithTxFn,
      {
        isPub := true
        name := "runRank2TxOk"
        tyVars := []
        rowVars := []
        constraints := []
        params := []
        ret := .int
        eff := .empty
        body := .app (.topFn "withTx" [.int] [] withTxArrow)
          [.tyLam [sk]
            (.lam [("tx", txSk)]
              (.perform "SqlTx" "exec" [.lit (.int 42)] .int)
              sqlSkEff (.arrow [txSk] .int sqlSkEff))
            cbForallInt]
          .empty .int
      }
    ]
  }

/-- Forged Rank-2 callback attempting to return the scoped `Tx<h>` handle directly (`fn(tx) => tx`). -/
private def fixtureRank2HandleEscape : DumpProgram :=
  let sk : Int := -102
  let txSk : DumpTy := .enumTy "Tx" [.var sk]
  let sqlSkEff : DumpRow DumpTy := .extend "SqlTx" (.enumTy "$args" [.var sk]) .empty
  let cbForallLeak : DumpTy := mkRank2TxForallTy sk txSk
  let withTxArrow : DumpTy := .arrow [mkRank2TxForallTy (-101) txSk] txSk .empty
  {
    enums := [rank2TxEnum]
    effects := [rank2SqlEff]
    traits := []
    impls := []
    fns := [
      rank2WithTxFn,
      {
        isPub := true
        name := "badRank2HandleEscape"
        tyVars := []
        rowVars := []
        constraints := []
        params := []
        ret := .enumTy "Tx" [.unit]
        eff := .empty
        body := .letIn "_"
          (.app (.topFn "withTx" [txSk] [] withTxArrow)
            [.tyLam [sk]
              (.lam [("tx", txSk)] (.var "tx" txSk) sqlSkEff (.arrow [txSk] txSk sqlSkEff))
              cbForallLeak]
            .empty txSk)
          txSk
          (.enumCtor "Tx" "MkTx" [.lit (.int 0)] (.enumTy "Tx" [.unit]))
          (.enumTy "Tx" [.unit])
      }
    ]
  }

/-- Forged Rank-2 callback returning no `Tx<h>` value, but leaking a thunk `() -> Int / { SqlTx<h> }`
    whose effect row still carries the scoped capability `h`. -/
private def fixtureRank2EffectThunkEscape : DumpProgram :=
  let sk : Int := -102
  let txSk : DumpTy := .enumTy "Tx" [.var sk]
  let sqlSkEff : DumpRow DumpTy := .extend "SqlTx" (.enumTy "$args" [.var sk]) .empty
  let leakedThunkTy : DumpTy := .arrow [] .int sqlSkEff
  let cbForallLeak : DumpTy := mkRank2TxForallTy sk leakedThunkTy
  let withTxArrow : DumpTy := .arrow [mkRank2TxForallTy (-101) leakedThunkTy] leakedThunkTy .empty
  {
    enums := [rank2TxEnum]
    effects := [rank2SqlEff]
    traits := []
    impls := []
    fns := [
      rank2WithTxFn,
      {
        isPub := true
        name := "badRank2EffectThunkEscape"
        tyVars := []
        rowVars := []
        constraints := []
        params := []
        ret := .int
        eff := .empty
        body := .letIn "_"
          (.app (.topFn "withTx" [leakedThunkTy] [] withTxArrow)
            [.tyLam [sk]
              (.lam [("tx", txSk)]
                (.lam [] (.perform "SqlTx" "exec" [.lit (.int 7)] .int) sqlSkEff leakedThunkTy)
                sqlSkEff (.arrow [txSk] leakedThunkTy sqlSkEff))
              cbForallLeak]
            .empty leakedThunkTy)
          leakedThunkTy
          (.lit (.int 0))
          .int
      }
    ]
  }

/-- Forged non-phantom Rank-2 parameter `f: <t>(t) -> t` attempting to quantify over a runtime
    value-carrying type variable. -/
private def fixtureRank2NonPhantomBad : DumpProgram :=
  let polyIdTy : DumpTy := .forallTy [-101] [.var (-101)] (.var (-101)) .empty
  let instIntId : DumpTy := .arrow [.int] .int .empty
  mkSingleFnProg {
    isPub := true
    name := "badRank2NonPhantom"
    tyVars := []
    rowVars := []
    constraints := []
    params := [("f", polyIdTy)]
    ret := .int
    eff := .empty
    body := .app (.tyApp (.var "f" polyIdTy) [.int] instIntId) [.lit (.int 42)] .empty .int
  }

/- Positive control: `withTx` uses only `nominalIntro "Tx.MkTx"` and `runRank2TxOk` uses only
   `topFnRef "withTx"` (both tier B, zero gap). -/
#guard (certifyDumpProgram fixtureRank2TxOk).toOption.map (fun r => (r.tierA, r.tierB, r.tierC)) == some (0, 2, 0)

/-- Leaking a scoped Rank-2 handle `Tx<h>` out of its callback scope is rejected. -/
theorem tamper_rank2_handle_escape_rejected :
    (certifyDumpProgram fixtureRank2HandleEscape).isOk = false :=
  rfl

/-- Leaking an effect-only Rank-2 thunk `() -> Int / { SqlTx<h> }` out of its callback scope is rejected. -/
theorem tamper_rank2_effect_thunk_escape_rejected :
    (certifyDumpProgram fixtureRank2EffectThunkEscape).isOk = false :=
  rfl

/-- Non-phantom Rank-2 quantification over a value-carrying type (`<t>(t) -> t`) is rejected. -/
theorem tamper_rank2_non_phantom_rejected :
    (certifyDumpProgram fixtureRank2NonPhantomBad).isOk = false :=
  rfl

end Rowa.Boundary
