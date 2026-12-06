/-!
# Mechanized Core Soundness & Effect Safety of Rowa

This module formalizes Rowa's core direct-style row-effect calculus (including both
tail-resumptive handlers `handle ... => resume(...)` and aborting handlers `handle ... => abortVal`)
and proves **Progress**, **Preservation**, and **Multi-Step Pure Effect Safety** in Lean 4
with complete, kernel-checked proofs.
-/

namespace Rowa.Soundness

/-- Closed effect rows in the core operational semantics. -/
inductive EffRow where
  | empty
  | extend (eff : String) (tail : EffRow)
  deriving DecidableEq, Repr

/-- Membership of an effect label `e` in an effect row `ε`. -/
inductive InRow (e : String) : EffRow → Prop where
  | here  : InRow e (.extend e r)
  | there : InRow e r → InRow e (.extend e' r)

theorem not_in_empty {e : String} (h : InRow e .empty) : False := by
  cases h

/-- Row inclusion (sub-effecting): every effect in `ε₁` is permitted in `ε₂`. -/
def RowSub (ε₁ ε₂ : EffRow) : Prop :=
  ∀ ⦃e : String⦄, InRow e ε₁ → InRow e ε₂

theorem RowSub.refl (ε : EffRow) : RowSub ε ε :=
  fun _ h => h

theorem RowSub.trans {ε₁ ε₂ ε₃ : EffRow} (h₁ : RowSub ε₁ ε₂) (h₂ : RowSub ε₂ ε₃) : RowSub ε₁ ε₃ :=
  fun _ h => h₂ (h₁ h)

theorem RowSub.step (eff : String) (ε : EffRow) : RowSub ε (.extend eff ε) :=
  fun _ h => .there h

theorem RowSub.lift (eff : String) {ε₁ ε₂ : EffRow} (h : RowSub ε₁ ε₂) :
    RowSub (.extend eff ε₁) (.extend eff ε₂) := by
  intro e hin
  cases hin with
  | here => exact .here
  | there htail => exact .there (h htail)

def appendRow : EffRow → EffRow → EffRow
  | .empty, r₂       => r₂
  | .extend e tl, r₂ => .extend e (appendRow tl r₂)

theorem RowSub.append_left (ε₁ ε₂ : EffRow) : RowSub ε₁ (appendRow ε₁ ε₂) := by
  induction ε₁ with
  | empty => intro _ h; cases h
  | extend e tl ih =>
    intro x hx
    cases hx with
    | here => exact .here
    | there htl => exact .there (ih htl)

theorem RowSub.append_right (ε₁ ε₂ : EffRow) : RowSub ε₂ (appendRow ε₁ ε₂) := by
  induction ε₁ with
  | empty => exact RowSub.refl ε₂
  | extend _ _ ih => intro x hx; exact .there (ih hx)

theorem RowSub.append_lub {ε₁ ε₂ ε₃ : EffRow} (h₁ : RowSub ε₁ ε₃) (h₂ : RowSub ε₂ ε₃) :
    RowSub (appendRow ε₁ ε₂) ε₃ := by
  induction ε₁ with
  | empty => exact h₂
  | extend e tl ih =>
    intro x hx
    cases hx with
    | here => exact h₁ .here
    | there htl => exact ih (fun _ hm => h₁ (.there hm)) htl

theorem RowSub.append_mono_left {ε₁ ε₂ : EffRow} (h : RowSub ε₁ ε₂) (ε₃ : EffRow) :
    RowSub (appendRow ε₁ ε₃) (appendRow ε₂ ε₃) :=
  RowSub.append_lub (RowSub.trans h (RowSub.append_left ε₂ ε₃)) (RowSub.append_right ε₂ ε₃)

/-- Core types (primitives + effect-annotated functions). -/
inductive CoreTy where
  | int
  | arrow (dom cod : CoreTy) (eff : EffRow)
  deriving DecidableEq, Repr

/-- Effect signature table mapping each effect name to `(paramTy, retTy)`. -/
abbrev EffSig := String → CoreTy × CoreTy

/-- Core De Bruijn expressions of Rowa's direct-style effect calculus. -/
inductive CoreExpr where
  | lit          (n : Int)
  | var          (idx : Nat)
  | lam          (body : CoreExpr)
  | app          (fn arg : CoreExpr)
  | perform      (eff : String) (arg : CoreExpr)
  | handleResume (eff : String) (body : CoreExpr) (clause : CoreExpr)
  | handleAbort  (eff : String) (body : CoreExpr) (clause : CoreExpr)
  deriving Repr

/-- Syntactic values. -/
inductive IsValue : CoreExpr → Prop where
  | lit (n : Int)       : IsValue (.lit n)
  | lam (b : CoreExpr)  : IsValue (.lam b)

/-! ## De Bruijn Renaming & Capture-Avoiding Substitution -/

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => ρ n + 1

def rename (ρ : Nat → Nat) : CoreExpr → CoreExpr
  | .lit n                  => .lit n
  | .var i                  => .var (ρ i)
  | .lam b                  => .lam (rename (liftRen ρ) b)
  | .app f a                => .app (rename ρ f) (rename ρ a)
  | .perform eff a          => .perform eff (rename ρ a)
  | .handleResume eff b cl  => .handleResume eff (rename ρ b) (rename (liftRen ρ) cl)
  | .handleAbort eff b cl   => .handleAbort eff (rename ρ b) (rename (liftRen ρ) cl)

def liftSubst (σs : Nat → CoreExpr) : Nat → CoreExpr
  | 0     => .var 0
  | n + 1 => rename (· + 1) (σs n)

def subst (σs : Nat → CoreExpr) : CoreExpr → CoreExpr
  | .lit n                  => .lit n
  | .var i                  => σs i
  | .lam b                  => .lam (subst (liftSubst σs) b)
  | .app f a                => .app (subst σs f) (subst σs a)
  | .perform eff a          => .perform eff (subst σs a)
  | .handleResume eff b cl  => .handleResume eff (subst σs b) (subst (liftSubst σs) cl)
  | .handleAbort eff b cl   => .handleAbort eff (subst σs b) (subst (liftSubst σs) cl)

def singleSubst (v : CoreExpr) : Nat → CoreExpr
  | 0     => v
  | n + 1 => .var n

/-- Substitute `v` for De Bruijn index `0`. -/
def subst0 (v : CoreExpr) (body : CoreExpr) : CoreExpr :=
  subst (singleSubst v) body

/-! ## Delimited Evaluation Contexts & Small-Step Semantics -/

inductive EvalCtx where
  | hole
  | appL         (ctx : EvalCtx) (arg : CoreExpr)
  | appR         (fn : CoreExpr) (hv : IsValue fn) (ctx : EvalCtx)
  | performArg   (eff : String) (ctx : EvalCtx)
  | handleResCtx (eff : String) (ctx : EvalCtx) (clause : CoreExpr)
  | handleAbtCtx (eff : String) (ctx : EvalCtx) (clause : CoreExpr)

def EvalCtx.plug : EvalCtx → CoreExpr → CoreExpr
  | .hole, focus                    => focus
  | .appL c a, focus                => .app (c.plug focus) a
  | .appR f _ c, focus              => .app f (c.plug focus)
  | .performArg eff c, focus        => .perform eff (c.plug focus)
  | .handleResCtx eff c cl, focus   => .handleResume eff (c.plug focus) cl
  | .handleAbtCtx eff c cl, focus   => .handleAbort eff (c.plug focus) cl

/-- Whether `ctx` encloses a handler for `eff` between the root and the hole. -/
def EvalCtx.handles : EvalCtx → String → Bool
  | .hole, _                  => false
  | .appL c _, e              => c.handles e
  | .appR _ _ c, e            => c.handles e
  | .performArg _ c, e        => c.handles e
  | .handleResCtx hEff c _, e => (hEff == e) || c.handles e
  | .handleAbtCtx hEff c _, e => (hEff == e) || c.handles e

/-- Small-step operational semantics of Rowa's direct-style effects & handlers. -/
inductive Step : CoreExpr → CoreExpr → Prop where
  | beta {body v : CoreExpr} :
      IsValue v →
      Step (.app (.lam body) v) (subst0 v body)
  | handleResRet {eff : String} {v clause : CoreExpr} :
      IsValue v →
      Step (.handleResume eff v clause) v
  | handleAbtRet {eff : String} {v clause : CoreExpr} :
      IsValue v →
      Step (.handleAbort eff v clause) v
  | handleResPerform {eff : String} {ctx : EvalCtx} {v clause : CoreExpr} :
      IsValue v →
      ctx.handles eff = false →
      Step (.handleResume eff (ctx.plug (.perform eff v)) clause)
           (.handleResume eff (ctx.plug (subst0 v clause)) clause)
  | handleAbtPerform {eff : String} {ctx : EvalCtx} {v clause : CoreExpr} :
      IsValue v →
      ctx.handles eff = false →
      Step (.handleAbort eff (ctx.plug (.perform eff v)) clause)
           (subst0 v clause)
  | appL {f f' a : CoreExpr} :
      Step f f' →
      Step (.app f a) (.app f' a)
  | appR {f a a' : CoreExpr} :
      IsValue f →
      Step a a' →
      Step (.app f a) (.app f a')
  | performArg {eff : String} {a a' : CoreExpr} :
      Step a a' →
      Step (.perform eff a) (.perform eff a')
  | handleResStep {eff : String} {b b' cl : CoreExpr} :
      Step b b' →
      Step (.handleResume eff b cl) (.handleResume eff b' cl)
  | handleAbtStep {eff : String} {b b' cl : CoreExpr} :
      Step b b' →
      Step (.handleAbort eff b cl) (.handleAbort eff b' cl)

/-- Reflexive-transitive multi-step reduction. -/
inductive Steps : CoreExpr → CoreExpr → Prop where
  | refl (e : CoreExpr) : Steps e e
  | head {e₁ e₂ e₃ : CoreExpr} : Step e₁ e₂ → Steps e₂ e₃ → Steps e₁ e₃

/-! ## Core Row-Effect Typing Judgment -/

abbrev Ctx := List CoreTy

def lookupCtx : Ctx → Nat → Option CoreTy
  | [], _           => none
  | t :: _, 0       => some t
  | _ :: tl, n + 1  => lookupCtx tl n

inductive HasType (sig : EffSig) : Ctx → EffRow → CoreExpr → CoreTy → Prop where
  | lit {Γ ε n} :
      HasType sig Γ ε (.lit n) .int
  | var {Γ ε i τ} :
      lookupCtx Γ i = some τ →
      HasType sig Γ ε (.var i) τ
  | lam {Γ ε dom cod fnEff body} :
      HasType sig (dom :: Γ) fnEff body cod →
      HasType sig Γ ε (.lam body) (.arrow dom cod fnEff)
  | app {Γ ε fnEff dom cod f a} :
      RowSub fnEff ε →
      HasType sig Γ ε f (.arrow dom cod fnEff) →
      HasType sig Γ ε a dom →
      HasType sig Γ ε (.app f a) cod
  | perform {Γ ε eff arg} :
      InRow eff ε →
      HasType sig Γ ε arg (sig eff).1 →
      HasType sig Γ ε (.perform eff arg) (sig eff).2
  | handleResume {Γ ε eff body clause τ} :
      HasType sig Γ (.extend eff ε) body τ →
      HasType sig ((sig eff).1 :: Γ) ε clause (sig eff).2 →
      HasType sig Γ ε (.handleResume eff body clause) τ
  | handleAbort {Γ ε eff body clause τ} :
      HasType sig Γ (.extend eff ε) body τ →
      HasType sig ((sig eff).1 :: Γ) ε clause τ →
      HasType sig Γ ε (.handleAbort eff body clause) τ
  | subEff {Γ ε₁ ε₂ e τ} :
      RowSub ε₁ ε₂ →
      HasType sig Γ ε₁ e τ →
      HasType sig Γ ε₂ e τ

/-! ## Canonical Forms & Weakening / Substitution Lemmas -/

theorem value_any_eff {sig : EffSig} {Γ : Ctx} {ε ε' : EffRow} {v : CoreExpr} {τ : CoreTy}
    (hv : IsValue v) (ht : HasType sig Γ ε v τ) : HasType sig Γ ε' v τ := by
  induction ht with
  | lit => exact .lit
  | lam hbody => exact .lam hbody
  | subEff _ _ ih => exact ih hv
  | var _ | app _ _ _ | perform _ _ | handleResume _ _ | handleAbort _ _ =>
    cases hv

theorem canonical_arrow {sig : EffSig} {ε : EffRow} {v : CoreExpr} {dom cod : CoreTy} {fnEff : EffRow}
    (hv : IsValue v) (ht : HasType sig [] ε v (.arrow dom cod fnEff)) :
    ∃ body, v = .lam body ∧ HasType sig [dom] fnEff body cod := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.arrow dom cod fnEff = τ at ht
  induction ht with
  | lit => cases hτ
  | var hlk => subst hΓ; cases hlk
  | lam hbody =>
    subst hΓ
    injection hτ with h1 h2 h3
    subst h1; subst h2; subst h3
    exact ⟨_, rfl, hbody⟩
  | app _ _ _ | perform _ _ | handleResume _ _ | handleAbort _ _ =>
    cases hv
  | subEff _ _ ih =>
    exact ih hv hΓ hτ

theorem rename_typing {sig : EffSig} {Γ Γ' : Ctx} {ε : EffRow} {ρ : Nat → Nat} {e : CoreExpr} {τ : CoreTy}
    (ht : HasType sig Γ ε e τ)
    (hρ : ∀ i t, lookupCtx Γ i = some t → lookupCtx Γ' (ρ i) = some t) :
    HasType sig Γ' ε (rename ρ e) τ := by
  induction ht generalizing Γ' ρ with
  | lit => exact .lit
  | var hlk => exact .var (hρ _ _ hlk)
  | lam hbody ih =>
    apply HasType.lam
    apply ih
    intro i t hlk
    cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | app hfnSub hf ha ihf iha =>
    exact .app hfnSub (ihf hρ) (iha hρ)
  | perform hin ha iha =>
    exact .perform hin (iha hρ)
  | handleResume hb hcl ihb ihcl =>
    apply HasType.handleResume (ihb hρ)
    apply ihcl
    intro i t hlk
    cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | handleAbort hb hcl ihb ihcl =>
    apply HasType.handleAbort (ihb hρ)
    apply ihcl
    intro i t hlk
    cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | subEff hsub _ ih =>
    exact .subEff hsub (ih hρ)

theorem subst_typing {sig : EffSig} {Γ Γ' : Ctx} {ε : EffRow} {σs : Nat → CoreExpr} {e : CoreExpr} {τ : CoreTy}
    (ht : HasType sig Γ ε e τ)
    (hσ : ∀ i t, lookupCtx Γ i = some t → ∀ ε', HasType sig Γ' ε' (σs i) t) :
    HasType sig Γ' ε (subst σs e) τ := by
  induction ht generalizing Γ' σs with
  | lit => exact .lit
  | var hlk => exact hσ _ _ hlk _
  | lam hbody ih =>
    apply HasType.lam
    apply ih
    intro i t hlk ε'
    cases i with
    | zero =>
      simp only [lookupCtx] at hlk
      injection hlk with hEq
      subst hEq
      exact .var rfl
    | succ n =>
      simp only [lookupCtx] at hlk
      simp only [liftSubst]
      apply rename_typing (hσ n t hlk ε')
      intro j tj hlj
      exact hlj
  | app hfnSub hf ha ihf iha =>
    exact .app hfnSub (ihf hσ) (iha hσ)
  | perform hin ha iha =>
    exact .perform hin (iha hσ)
  | handleResume hb hcl ihb ihcl =>
    apply HasType.handleResume (ihb hσ)
    apply ihcl
    intro i t hlk ε'
    cases i with
    | zero =>
      simp only [lookupCtx] at hlk
      injection hlk with hEq
      subst hEq
      exact .var rfl
    | succ n =>
      simp only [lookupCtx] at hlk
      simp only [liftSubst]
      apply rename_typing (hσ n t hlk ε')
      intro j tj hlj
      exact hlj
  | handleAbort hb hcl ihb ihcl =>
    apply HasType.handleAbort (ihb hσ)
    apply ihcl
    intro i t hlk ε'
    cases i with
    | zero =>
      simp only [lookupCtx] at hlk
      injection hlk with hEq
      subst hEq
      exact .var rfl
    | succ n =>
      simp only [lookupCtx] at hlk
      simp only [liftSubst]
      apply rename_typing (hσ n t hlk ε')
      intro j tj hlj
      exact hlj
  | subEff hsub _ ih =>
    exact .subEff hsub (ih hσ)

theorem subst0_typing {sig : EffSig} {Γ : Ctx} {ε : EffRow} {dom τ : CoreTy} {v body : CoreExpr}
    (hv : IsValue v)
    (htv : HasType sig Γ ε v dom)
    (htb : HasType sig (dom :: Γ) ε body τ) :
    HasType sig Γ ε (subst0 v body) τ := by
  apply subst_typing htb
  intro i t hlk ε'
  cases i with
  | zero =>
    simp only [lookupCtx] at hlk
    injection hlk with hEq
    subst hEq
    exact value_any_eff hv htv
  | succ n =>
    simp only [lookupCtx] at hlk
    exact .var hlk

/-! ## Context Decomposition for Delimited `perform` Interception -/

theorem perform_inversion {sig : EffSig} {Γ : Ctx} {ε : EffRow} {eff : String} {v : CoreExpr} {τ : CoreTy}
    (ht : HasType sig Γ ε (.perform eff v) τ) :
    InRow eff ε ∧ HasType sig Γ ε v (sig eff).1 ∧ τ = (sig eff).2 := by
  generalize he : CoreExpr.perform eff v = e at ht
  induction ht with
  | perform hin harg =>
    injection he with h1 h2
    subst h1; subst h2
    exact ⟨hin, harg, rfl⟩
  | subEff hsub _ ih =>
    obtain ⟨hin, harg, hτ⟩ := ih he
    exact ⟨hsub hin, .subEff hsub harg, hτ⟩
  | _ => cases he

/-- Decompose `HasType sig Γ ε (ctx.plug (.perform eff v)) τ` when `ctx` does not shadow `eff`. -/
theorem plug_perform_decomp {sig : EffSig} {Γ : Ctx} {ctx : EvalCtx} {eff : String} {v : CoreExpr}
    {ε : EffRow} {τ : CoreTy}
    (hNoCapture : ctx.handles eff = false)
    (hv : IsValue v)
    (ht : HasType sig Γ ε (ctx.plug (.perform eff v)) τ) :
    HasType sig Γ ε v (sig eff).1 ∧
    (∀ {ε_r : EffRow} {r : CoreExpr}, HasType sig Γ ε_r r (sig eff).2 →
      HasType sig Γ (appendRow ε ε_r) (ctx.plug r) τ) := by
  induction ctx generalizing Γ ε τ with
  | hole =>
    obtain ⟨_, harg, hτ⟩ := perform_inversion ht
    subst hτ
    refine ⟨harg, fun hr => .subEff (RowSub.append_right ε _) hr⟩
  | appL c a ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .app (c.plug (.perform eff v)) a →
        HasType sig Γ₀ ε₀ v (sig eff).1 ∧
        (∀ {ε_r r}, HasType sig Γ₀ ε_r r (sig eff).2 → HasType sig Γ₀ (appendRow ε₀ ε_r) (.app (c.plug r) a) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | app hfnSub hf ha =>
        injection hEq0 with hfEq haEq
        subst hfEq; subst haEq
        simp only [EvalCtx.handles] at hNoCapture
        obtain ⟨hvTy, hPlug⟩ := ih hNoCapture hf
        refine ⟨hvTy, fun hr => .app (RowSub.trans hfnSub (RowSub.append_left _ _)) (hPlug hr) (.subEff (RowSub.append_left _ _) ha)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | appR f hvf c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .app f (c.plug (.perform eff v)) →
        HasType sig Γ₀ ε₀ v (sig eff).1 ∧
        (∀ {ε_r r}, HasType sig Γ₀ ε_r r (sig eff).2 → HasType sig Γ₀ (appendRow ε₀ ε_r) (.app f (c.plug r)) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | app hfnSub hf ha =>
        injection hEq0 with hfEq haEq
        subst hfEq; subst haEq
        simp only [EvalCtx.handles] at hNoCapture
        obtain ⟨hvTy, hPlug⟩ := ih hNoCapture ha
        refine ⟨hvTy, fun hr => .app (RowSub.trans hfnSub (RowSub.append_left _ _)) (.subEff (RowSub.append_left _ _) hf) (hPlug hr)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | performArg outerEff c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .perform outerEff (c.plug (.perform eff v)) →
        HasType sig Γ₀ ε₀ v (sig eff).1 ∧
        (∀ {ε_r r}, HasType sig Γ₀ ε_r r (sig eff).2 → HasType sig Γ₀ (appendRow ε₀ ε_r) (.perform outerEff (c.plug r)) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | perform hin ha =>
        injection hEq0 with heffEq haEq
        subst heffEq; subst haEq
        simp only [EvalCtx.handles] at hNoCapture
        obtain ⟨hvTy, hPlug⟩ := ih hNoCapture ha
        refine ⟨hvTy, fun hr => .perform (RowSub.append_left _ _ hin) (hPlug hr)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | handleResCtx hEff c cl ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff] at hNoCapture
    obtain ⟨_, hNoCapInner⟩ := hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleResume hEff (c.plug (.perform eff v)) cl →
        HasType sig Γ₀ ε₀ v (sig eff).1 ∧
        (∀ {ε_r r}, HasType sig Γ₀ ε_r r (sig eff).2 → HasType sig Γ₀ (appendRow ε₀ ε_r) (.handleResume hEff (c.plug r) cl) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | @handleResume _ εInner _ _ _ _ hb hcl =>
        injection hEq0 with h1 hbEq hclEq
        subst h1; subst hbEq; subst hclEq
        obtain ⟨hvTyExt, hPlug⟩ := ih hNoCapInner hb
        have hvTy : HasType sig _ εInner v (sig eff).1 := value_any_eff hv hvTyExt
        refine ⟨hvTy, fun hr => .handleResume (hPlug hr) (.subEff (RowSub.append_left _ _) hcl)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | handleAbtCtx hEff c cl ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff] at hNoCapture
    obtain ⟨_, hNoCapInner⟩ := hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleAbort hEff (c.plug (.perform eff v)) cl →
        HasType sig Γ₀ ε₀ v (sig eff).1 ∧
        (∀ {ε_r r}, HasType sig Γ₀ ε_r r (sig eff).2 → HasType sig Γ₀ (appendRow ε₀ ε_r) (.handleAbort hEff (c.plug r) cl) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | @handleAbort _ εInner _ _ _ _ hb hcl =>
        injection hEq0 with h1 hbEq hclEq
        subst h1; subst hbEq; subst hclEq
        obtain ⟨hvTyExt, hPlug⟩ := ih hNoCapInner hb
        have hvTy : HasType sig _ εInner v (sig eff).1 := value_any_eff hv hvTyExt
        refine ⟨hvTy, fun hr => .handleAbort (hPlug hr) (.subEff (RowSub.append_left _ _) hcl)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl

/-! ## Theorem 1: Preservation (Subject Reduction) -/

theorem preservation {sig : EffSig} {ε : EffRow} {e e' : CoreExpr} {τ : CoreTy}
    (ht : HasType sig [] ε e τ) (hs : Step e e') :
    HasType sig [] ε e' τ := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht generalizing e' with
  | lit => cases hs
  | var hlk => subst hΓ; cases hlk
  | lam _ => cases hs
  | subEff hsub _ ih =>
    exact .subEff hsub (ih hs hΓ)
  | app hfnSub hf ha ihf iha =>
    subst hΓ
    cases hs with
    | beta hv =>
      obtain ⟨body, hLamEq, hbody⟩ := canonical_arrow (.lam _) hf
      injection hLamEq with hbEq
      subst hbEq
      exact subst0_typing hv ha (.subEff hfnSub hbody)
    | appL hsf =>
      exact .app hfnSub (ihf hsf rfl) ha
    | appR _ hsa =>
      exact .app hfnSub hf (iha hsa rfl)
  | perform hin ha iha =>
    subst hΓ
    cases hs with
    | performArg hsa =>
      exact .perform hin (iha hsa rfl)
  | handleResume hb hcl ihb _ =>
    subst hΓ
    cases hs with
    | handleResRet hv =>
      exact value_any_eff hv hb
    | handleResStep hsb =>
      exact .handleResume (ihb hsb rfl) hcl
    | handleResPerform hv hNoCap =>
      obtain ⟨hvExt, hPlug⟩ := plug_perform_decomp hNoCap hv hb
      have hSubRes := subst0_typing hv (value_any_eff hv hvExt) hcl
      apply HasType.handleResume _ hcl
      exact .subEff (RowSub.append_lub (RowSub.refl _) (RowSub.step _ _)) (hPlug hSubRes)
  | handleAbort hb hcl ihb _ =>
    subst hΓ
    cases hs with
    | handleAbtRet hv =>
      exact value_any_eff hv hb
    | handleAbtStep hsb =>
      exact .handleAbort (ihb hsb rfl) hcl
    | handleAbtPerform hv hNoCap =>
      obtain ⟨hvExt, _⟩ := plug_perform_decomp hNoCap hv hb
      exact subst0_typing hv (value_any_eff hv hvExt) hcl

/-! ## Theorem 2: Progress with Exact Row-Effect Tracking -/

inductive ProgressResult (ε : EffRow) (e : CoreExpr) : Prop where
  | val  : IsValue e → ProgressResult ε e
  | step : (∃ e', Step e e') → ProgressResult ε e
  | performActive :
      (∃ (eff : String) (v : CoreExpr) (ctx : EvalCtx),
        IsValue v ∧
        ctx.handles eff = false ∧
        e = ctx.plug (.perform eff v) ∧
        InRow eff ε) →
      ProgressResult ε e

theorem progress_with_effects {sig : EffSig} {ε : EffRow} {e : CoreExpr} {τ : CoreTy}
    (ht : HasType sig [] ε e τ) :
    ProgressResult ε e := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | lit =>
    exact .val (.lit _)
  | var hlk =>
    subst hΓ; cases hlk
  | lam _ =>
    exact .val (.lam _)
  | subEff hsub _ ih =>
    rcases ih hΓ with hv | hs | ⟨eff, v, ctx, hv, hnc, heq, hin⟩
    · exact .val hv
    · exact .step hs
    · exact .performActive ⟨eff, v, ctx, hv, hnc, heq, hsub hin⟩
  | app _ hf ha ihf iha =>
    subst hΓ
    rcases ihf rfl with hvf | ⟨f', hsf⟩ | ⟨eff, v, ctx, hv, hnc, hfeq, hin⟩
    · rcases iha rfl with hva | ⟨a', hsa⟩ | ⟨eff, v, ctx, hv, hnc, haeq, hin⟩
      · obtain ⟨body, hLam, _⟩ := canonical_arrow hvf hf
        subst hLam
        exact .step ⟨_, .beta hva⟩
      · exact .step ⟨_, .appR hvf hsa⟩
      · subst haeq
        exact .performActive ⟨eff, v, .appR _ hvf ctx, hv, hnc, rfl, hin⟩
    · exact .step ⟨_, .appL hsf⟩
    · subst hfeq
      exact .performActive ⟨eff, v, .appL ctx _, hv, hnc, rfl, hin⟩
  | perform hin ha iha =>
    subst hΓ
    rcases iha rfl with hva | ⟨a', hsa⟩ | ⟨eff', v, ctx, hv, hnc, haeq, hin'⟩
    · exact .performActive ⟨_, _, .hole, hva, rfl, rfl, hin⟩
    · exact .step ⟨_, .performArg hsa⟩
    · subst haeq
      exact .performActive ⟨eff', v, .performArg _ ctx, hv, hnc, rfl, hin'⟩
  | @handleResume _ ε₀ hEff body clause _ hb _ ihb _ =>
    subst hΓ
    rcases ihb rfl with hvb | ⟨b', hsb⟩ | ⟨eff, v, ctx, hv, hnc, hbeq, hin⟩
    · exact .step ⟨_, .handleResRet hvb⟩
    · exact .step ⟨_, .handleResStep hsb⟩
    · subst hbeq
      by_cases hEq : hEff = eff
      · subst hEq
        exact .step ⟨_, .handleResPerform hv hnc⟩
      · cases hin with
        | here => exact False.elim (hEq rfl)
        | there hinOuter =>
          have hnc' : (EvalCtx.handleResCtx hEff ctx clause).handles eff = false := by
            simp [EvalCtx.handles, beq_eq_false_iff_ne.mpr hEq, hnc]
          exact .performActive ⟨eff, v, .handleResCtx hEff ctx clause, hv, hnc', rfl, hinOuter⟩
  | @handleAbort _ ε₀ hEff body clause _ hb _ ihb _ =>
    subst hΓ
    rcases ihb rfl with hvb | ⟨b', hsb⟩ | ⟨eff, v, ctx, hv, hnc, hbeq, hin⟩
    · exact .step ⟨_, .handleAbtRet hvb⟩
    · exact .step ⟨_, .handleAbtStep hsb⟩
    · subst hbeq
      by_cases hEq : hEff = eff
      · subst hEq
        exact .step ⟨_, .handleAbtPerform hv hnc⟩
      · cases hin with
        | here => exact False.elim (hEq rfl)
        | there hinOuter =>
          have hnc' : (EvalCtx.handleAbtCtx hEff ctx clause).handles eff = false := by
            simp [EvalCtx.handles, beq_eq_false_iff_ne.mpr hEq, hnc]
          exact .performActive ⟨eff, v, .handleAbtCtx hEff ctx clause, hv, hnc', rfl, hinOuter⟩

/-! ## Theorem 3: Pure Effect Safety & Multi-Step Type Soundness -/

/-- Any closed expression typed with empty effect row `/ {}` either is a value or steps —
    it can NEVER get stuck on an unhandled effect! -/
theorem pure_effect_safety {sig : EffSig} {e : CoreExpr} {τ : CoreTy}
    (ht : HasType sig [] .empty e τ) :
    IsValue e ∨ ∃ e', Step e e' := by
  rcases progress_with_effects ht with hv | hs | ⟨_, _, _, _, _, _, hin⟩
  · exact .inl hv
  · exact .inr hs
  · exact False.elim (not_in_empty hin)

/-- Multi-step preservation. -/
theorem steps_preservation {sig : EffSig} {ε : EffRow} {e₁ e₂ : CoreExpr} {τ : CoreTy}
    (ht : HasType sig [] ε e₁ τ) (hsteps : Steps e₁ e₂) :
    HasType sig [] ε e₂ τ := by
  induction hsteps with
  | refl => exact ht
  | head hs _ ih => exact ih (preservation ht hs)

/-- **Main Soundness Theorem**: A well-typed pure (`/ {}`) Rowa program never gets stuck
    or performs an unhandled effect after any number of reduction steps. -/
theorem effect_soundness {sig : EffSig} {e e' : CoreExpr} {τ : CoreTy}
    (ht : HasType sig [] .empty e τ) (hsteps : Steps e e') :
    IsValue e' ∨ ∃ e'', Step e' e'' :=
  pure_effect_safety (steps_preservation ht hsteps)

end Rowa.Soundness
