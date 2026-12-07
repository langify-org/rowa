/-!
# Mechanized Core Soundness, Structured Concurrency & 1-Shot/Multi-Shot Effect Safety of Rowa

This module formalizes Rowa's core direct-style row-effect and structured concurrency calculus,
including:
1. **1-Shot Tail-Resumptive Handlers** (`handleResume`: `handle ... => resume(...)`),
2. **0-Shot Aborting Handlers** (`handleAbort`: `handle ... => abortVal`),
3. **2-Shot Multi-Shot Handlers** (`handleMulti`: duplicating the delimited continuation twice
   and combining both branches via a binary combiner, e.g. `Amb.flip() => combine(resume(r₁), resume(r₂))`),
4. **Rank-2 Region-Scoped Structured Concurrency** (`asyncScope`, `AsyncScope<h>`, `Task<h, τ>`,
   `spawn`, `awaitTask`), and
5. **Static `SpawnSafe` Fiber Linearity & Region Non-Escape**:
   - `control_effect_never_crosses_spawn`: non-linear `.control` effects (`handleAbort`, `handleMulti`)
     can **never** intercept operations across a `spawn` fiber boundary,
   - `asyncScope_region_non_escape`: Rank-2 region-scoped `AsyncScope<h>` and `Task<h, τ>` handles
     can **never** leak into the observable result value of `asyncScope`,
   - `preservation`, `progress_with_effects`, and `effect_soundness`: full mechanized type & effect
     soundness in Lean 4 with complete, kernel-checked proofs.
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

/-! ## Core Types, Region Non-Escape Predicates & Effect Linearity Modes -/

/-- Core types: primitives, pairs, effect-annotated arrows, and region-indexed `AsyncScope<h>` / `Task<h, τ>`. -/
inductive CoreTy where
  | int
  | pair  (fst snd : CoreTy)
  | arrow (dom cod : CoreTy) (eff : EffRow)
  | scope (h : Nat)
  | task  (h : Nat) (valTy : CoreTy)
  deriving DecidableEq, Repr

/-- Region non-escape predicate on types: region `h` does not appear in any `AsyncScope<h>` or `Task<h, _>`. -/
def RegionFreeTy (h : Nat) : CoreTy → Bool
  | .int         => true
  | .pair t₁ t₂  => RegionFreeTy h t₁ && RegionFreeTy h t₂
  | .arrow d c _ => RegionFreeTy h d && RegionFreeTy h c
  | .scope h'    => h != h'
  | .task h' t   => (h != h') && RegionFreeTy h t

/-- Resumption linearity discipline of an algebraic effect:
    - `oneShotTail`: strictly 1-shot tail-resumptive (`handleResume`), safe across `spawn` fiber boundaries.
    - `control`: non-linear control effect (`handleAbort` or `handleMulti`), forbidden across `spawn` boundaries. -/
inductive EffMode where
  | oneShotTail
  | control
  deriving DecidableEq, Repr

/-- Effect signature entry `(paramTy, retTy, mode)`. -/
structure EffEntry where
  paramTy : CoreTy
  retTy   : CoreTy
  mode    : EffMode
  deriving DecidableEq, Repr

abbrev EffSig := String → EffEntry

/-- An effect row `ε` is `SpawnSafe` iff every effect in `ε` is strictly 1-shot tail-resumptive. -/
def SpawnSafe (sig : EffSig) (ε : EffRow) : Prop :=
  ∀ ⦃e : String⦄, InRow e ε → (sig e).mode = .oneShotTail

theorem SpawnSafe.empty (sig : EffSig) : SpawnSafe sig .empty := by
  intro _ h
  cases h

theorem SpawnSafe.mono {sig : EffSig} {ε₁ ε₂ : EffRow} (hsub : RowSub ε₁ ε₂) (hs : SpawnSafe sig ε₂) :
    SpawnSafe sig ε₁ :=
  fun _ hin => hs (hsub hin)

theorem SpawnSafe.append {sig : EffSig} {ε₁ ε₂ : EffRow}
    (h₁ : SpawnSafe sig ε₁) (h₂ : SpawnSafe sig ε₂) :
    SpawnSafe sig (appendRow ε₁ ε₂) := by
  induction ε₁ with
  | empty => exact h₂
  | extend e tl ih =>
    intro x hx
    cases hx with
    | here => exact h₁ .here
    | there htl => exact ih (fun _ hm => h₁ (.there hm)) htl

/-! ## Core Expressions & Values -/

/-- Core De Bruijn expressions with Rank-2 region-parametric `asyncScope` (`∀ r. AsyncScope<r> → τ`),
    concurrent `spawn`/`awaitTask`, and 1-shot / 0-shot / 2-shot effect handlers. -/
inductive CoreExpr where
  | lit          (n : Int)
  | var          (idx : Nat)
  | pair         (fst snd : CoreExpr)
  | lam          (body : CoreExpr)
  | app          (fn arg : CoreExpr)
  | perform      (eff : String) (arg : CoreExpr)
  | handleResume (eff : String) (body : CoreExpr) (clause : CoreExpr)
  | handleAbort  (eff : String) (body : CoreExpr) (clause : CoreExpr)
  | handleMulti  (eff : String) (body : CoreExpr) (res1 res2 comb : CoreExpr)
  | scopeToken   (h : Nat)
  | taskDone     (h : Nat) (val : CoreExpr)
  | asyncScope   (h : Nat) (body : Nat → CoreExpr)
  | spawn        (sc thunk : CoreExpr)
  | awaitTask    (tk : CoreExpr)

/-- Syntactic values. -/
inductive IsValue : CoreExpr → Prop where
  | lit        (n : Int)     : IsValue (.lit n)
  | pair       {v₁ v₂}       : IsValue v₁ → IsValue v₂ → IsValue (.pair v₁ v₂)
  | lam        (b)           : IsValue (.lam b)
  | scopeToken (h : Nat)     : IsValue (.scopeToken h)
  | taskDone   (h : Nat) {v} : IsValue v → IsValue (.taskDone h v)

/-- Observable absence of leaked region-`h` capability handles (`scopeToken h`, `taskDone h _`) in a value. -/
def NoLeakedRegionHandle (h : Nat) : CoreExpr → Bool
  | .scopeToken h' => h != h'
  | .taskDone h' v => (h != h') && NoLeakedRegionHandle h v
  | .pair e₁ e₂    => NoLeakedRegionHandle h e₁ && NoLeakedRegionHandle h e₂
  | _              => true

/-! ## De Bruijn Renaming & Capture-Avoiding Substitution -/

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => ρ n + 1

def rename (ρ : Nat → Nat) : CoreExpr → CoreExpr
  | .lit n                          => .lit n
  | .var i                          => .var (ρ i)
  | .pair e₁ e₂                     => .pair (rename ρ e₁) (rename ρ e₂)
  | .lam b                          => .lam (rename (liftRen ρ) b)
  | .app f a                        => .app (rename ρ f) (rename ρ a)
  | .perform eff a                  => .perform eff (rename ρ a)
  | .handleResume eff b cl          => .handleResume eff (rename ρ b) (rename (liftRen ρ) cl)
  | .handleAbort eff b cl           => .handleAbort eff (rename ρ b) (rename (liftRen ρ) cl)
  | .handleMulti eff b r₁ r₂ comb   =>
      .handleMulti eff (rename ρ b) (rename (liftRen ρ) r₁) (rename (liftRen ρ) r₂) (rename ρ comb)
  | .scopeToken h                   => .scopeToken h
  | .taskDone h v                   => .taskDone h (rename ρ v)
  | .asyncScope h b                 => .asyncScope h (fun r => rename (liftRen ρ) (b r))
  | .spawn sc th                    => .spawn (rename ρ sc) (rename ρ th)
  | .awaitTask tk                   => .awaitTask (rename ρ tk)

def liftSubst (σs : Nat → CoreExpr) : Nat → CoreExpr
  | 0     => .var 0
  | n + 1 => rename (· + 1) (σs n)

def subst (σs : Nat → CoreExpr) : CoreExpr → CoreExpr
  | .lit n                          => .lit n
  | .var i                          => σs i
  | .pair e₁ e₂                     => .pair (subst σs e₁) (subst σs e₂)
  | .lam b                          => .lam (subst (liftSubst σs) b)
  | .app f a                        => .app (subst σs f) (subst σs a)
  | .perform eff a                  => .perform eff (subst σs a)
  | .handleResume eff b cl          => .handleResume eff (subst σs b) (subst (liftSubst σs) cl)
  | .handleAbort eff b cl           => .handleAbort eff (subst σs b) (subst (liftSubst σs) cl)
  | .handleMulti eff b r₁ r₂ comb   =>
      .handleMulti eff (subst σs b) (subst (liftSubst σs) r₁) (subst (liftSubst σs) r₂) (subst σs comb)
  | .scopeToken h                   => .scopeToken h
  | .taskDone h v                   => .taskDone h (subst σs v)
  | .asyncScope h b                 => .asyncScope h (fun r => subst (liftSubst σs) (b r))
  | .spawn sc th                    => .spawn (subst σs sc) (subst σs th)
  | .awaitTask tk                   => .awaitTask (subst σs tk)

def singleSubst (v : CoreExpr) : Nat → CoreExpr
  | 0     => v
  | n + 1 => .var n

/-- Substitute `v` for De Bruijn index `0`. -/
def subst0 (v : CoreExpr) (body : CoreExpr) : CoreExpr :=
  subst (singleSubst v) body

/-! ## Delimited Evaluation Contexts & Small-Step Semantics -/

inductive EvalCtx where
  | hole
  | pairL          (ctx : EvalCtx) (snd : CoreExpr)
  | pairR          (fst : CoreExpr) (hv : IsValue fst) (ctx : EvalCtx)
  | appL           (ctx : EvalCtx) (arg : CoreExpr)
  | appR           (fn : CoreExpr) (hv : IsValue fn) (ctx : EvalCtx)
  | performArg     (eff : String) (ctx : EvalCtx)
  | handleResCtx   (eff : String) (ctx : EvalCtx) (clause : CoreExpr)
  | handleAbtCtx   (eff : String) (ctx : EvalCtx) (clause : CoreExpr)
  | handleMultiCtx (eff : String) (ctx : EvalCtx) (res1 res2 comb : CoreExpr)
  | spawnL         (ctx : EvalCtx) (thunk : CoreExpr)
  | spawnFiber     (h : Nat) (ctx : EvalCtx)
  | awaitCtx       (ctx : EvalCtx)

def EvalCtx.plug : EvalCtx → CoreExpr → CoreExpr
  | .hole, focus                              => focus
  | .pairL c e₂, focus                        => .pair (c.plug focus) e₂
  | .pairR v₁ _ c, focus                      => .pair v₁ (c.plug focus)
  | .appL c a, focus                          => .app (c.plug focus) a
  | .appR f _ c, focus                        => .app f (c.plug focus)
  | .performArg eff c, focus                  => .perform eff (c.plug focus)
  | .handleResCtx eff c cl, focus             => .handleResume eff (c.plug focus) cl
  | .handleAbtCtx eff c cl, focus             => .handleAbort eff (c.plug focus) cl
  | .handleMultiCtx eff c r₁ r₂ comb, focus   => .handleMulti eff (c.plug focus) r₁ r₂ comb
  | .spawnL c th, focus                       => .spawn (c.plug focus) th
  | .spawnFiber h c, focus                    => .spawn (.scopeToken h) (c.plug focus)
  | .awaitCtx c, focus                        => .awaitTask (c.plug focus)

/-- Whether `ctx` encloses a handler for `eff` between the root and the hole. -/
def EvalCtx.handles : EvalCtx → String → Bool
  | .hole, _                            => false
  | .pairL c _, e                       => c.handles e
  | .pairR _ _ c, e                     => c.handles e
  | .appL c _, e                        => c.handles e
  | .appR _ _ c, e                      => c.handles e
  | .performArg _ c, e                  => c.handles e
  | .handleResCtx hEff c _, e           => (hEff == e) || c.handles e
  | .handleAbtCtx hEff c _, e           => (hEff == e) || c.handles e
  | .handleMultiCtx hEff c _ _ _, e     => (hEff == e) || c.handles e
  | .spawnL c _, e                      => c.handles e
  | .spawnFiber _ c, e                  => c.handles e
  | .awaitCtx c, e                      => c.handles e

/-- Whether `ctx` crosses a concurrent `spawnFiber` boundary between the root and the hole. -/
def EvalCtx.crossesSpawn : EvalCtx → Bool
  | .hole                         => false
  | .pairL c _                    => c.crossesSpawn
  | .pairR _ _ c                  => c.crossesSpawn
  | .appL c _                     => c.crossesSpawn
  | .appR _ _ c                   => c.crossesSpawn
  | .performArg _ c               => c.crossesSpawn
  | .handleResCtx _ c _           => c.crossesSpawn
  | .handleAbtCtx _ c _           => c.crossesSpawn
  | .handleMultiCtx _ c _ _ _     => c.crossesSpawn
  | .spawnL c _                   => c.crossesSpawn
  | .spawnFiber _ _               => true
  | .awaitCtx c                   => c.crossesSpawn

/-- Small-step operational semantics of Rowa's direct-style effects, multi-shot handlers,
    and structured concurrency (`asyncScope`, `spawn`, `awaitTask`). -/
inductive Step : CoreExpr → CoreExpr → Prop where
  | beta {body v : CoreExpr} :
      IsValue v →
      Step (.app (.lam body) v) (subst0 v body)
  | asyncScopeEnter {h : Nat} {body : Nat → CoreExpr} :
      Step (.asyncScope h body) (subst0 (.scopeToken h) (body h))
  | spawnDone {h : Nat} {v : CoreExpr} :
      IsValue v →
      Step (.spawn (.scopeToken h) v) (.taskDone h v)
  | awaitDone {h : Nat} {v : CoreExpr} :
      IsValue v →
      Step (.awaitTask (.taskDone h v)) v
  | handleResRet {eff : String} {v clause : CoreExpr} :
      IsValue v →
      Step (.handleResume eff v clause) v
  | handleAbtRet {eff : String} {v clause : CoreExpr} :
      IsValue v →
      Step (.handleAbort eff v clause) v
  | handleMultiRet {eff : String} {v r₁ r₂ comb : CoreExpr} :
      IsValue v →
      Step (.handleMulti eff v r₁ r₂ comb) v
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
  | handleMultiPerform {eff : String} {ctx : EvalCtx} {v r₁ r₂ comb : CoreExpr} :
      IsValue v →
      ctx.handles eff = false →
      Step (.handleMulti eff (ctx.plug (.perform eff v)) r₁ r₂ comb)
           (.app (.app comb (.handleMulti eff (ctx.plug (subst0 v r₁)) r₁ r₂ comb))
                 (.handleMulti eff (ctx.plug (subst0 v r₂)) r₁ r₂ comb))
  | pairL {e₁ e₁' e₂ : CoreExpr} :
      Step e₁ e₁' →
      Step (.pair e₁ e₂) (.pair e₁' e₂)
  | pairR {v₁ e₂ e₂' : CoreExpr} :
      IsValue v₁ →
      Step e₂ e₂' →
      Step (.pair v₁ e₂) (.pair v₁ e₂')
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
  | handleMultiStep {eff : String} {b b' r₁ r₂ comb : CoreExpr} :
      Step b b' →
      Step (.handleMulti eff b r₁ r₂ comb) (.handleMulti eff b' r₁ r₂ comb)
  | spawnL {sc sc' th : CoreExpr} :
      Step sc sc' →
      Step (.spawn sc th) (.spawn sc' th)
  | spawnFiberStep {h : Nat} {th th' : CoreExpr} :
      Step th th' →
      Step (.spawn (.scopeToken h) th) (.spawn (.scopeToken h) th')
  | awaitStep {tk tk' : CoreExpr} :
      Step tk tk' →
      Step (.awaitTask tk) (.awaitTask tk')

/-- Reflexive-transitive multi-step reduction. -/
inductive Steps : CoreExpr → CoreExpr → Prop where
  | refl (e : CoreExpr) : Steps e e
  | head {e₁ e₂ e₃ : CoreExpr} : Step e₁ e₂ → Steps e₂ e₃ → Steps e₁ e₃

/-! ## Core Row-Effect & Rank-2 Region-Safe Typing Judgment -/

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
  | pair {Γ ε e₁ e₂ τ₁ τ₂} :
      HasType sig Γ ε e₁ τ₁ →
      HasType sig Γ ε e₂ τ₂ →
      HasType sig Γ ε (.pair e₁ e₂) (.pair τ₁ τ₂)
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
      HasType sig Γ ε arg (sig eff).paramTy →
      HasType sig Γ ε (.perform eff arg) (sig eff).retTy
  | handleResume {Γ ε ε_cl eff body clause τ} :
      (sig eff).mode = .oneShotTail →
      SpawnSafe sig ε_cl →
      RowSub ε_cl ε →
      HasType sig Γ (.extend eff ε) body τ →
      HasType sig ((sig eff).paramTy :: Γ) ε_cl clause (sig eff).retTy →
      HasType sig Γ ε (.handleResume eff body clause) τ
  | handleAbort {Γ ε eff body clause τ} :
      (sig eff).mode = .control →
      HasType sig Γ (.extend eff ε) body τ →
      HasType sig ((sig eff).paramTy :: Γ) ε clause τ →
      HasType sig Γ ε (.handleAbort eff body clause) τ
  | handleMulti {Γ ε ε_comb eff body res1 res2 comb τ} :
      (sig eff).mode = .control →
      RowSub ε_comb ε →
      HasType sig Γ (.extend eff ε) body τ →
      HasType sig ((sig eff).paramTy :: Γ) ε res1 (sig eff).retTy →
      HasType sig ((sig eff).paramTy :: Γ) ε res2 (sig eff).retTy →
      HasType sig Γ ε comb (.arrow τ (.arrow τ τ ε_comb) ε_comb) →
      HasType sig Γ ε (.handleMulti eff body res1 res2 comb) τ
  | scopeToken {Γ ε h} :
      HasType sig Γ ε (.scopeToken h) (.scope h)
  | taskDone {Γ ε h v τ} :
      IsValue v →
      HasType sig Γ ε v τ →
      HasType sig Γ ε (.taskDone h v) (.task h τ)
  | asyncScope {Γ ε h body τ} :
      RegionFreeTy h τ = true →
      (∀ r : Nat, HasType sig (.scope r :: Γ) ε (body r) τ) →
      HasType sig Γ ε (.asyncScope h body) τ
  | spawn {Γ ε ε_th h sc thunk τ} :
      SpawnSafe sig ε_th →
      RowSub ε_th ε →
      HasType sig Γ ε sc (.scope h) →
      HasType sig Γ ε_th thunk τ →
      HasType sig Γ ε (.spawn sc thunk) (.task h τ)
  | awaitTask {Γ ε h tk τ} :
      HasType sig Γ ε tk (.task h τ) →
      HasType sig Γ ε (.awaitTask tk) τ
  | subEff {Γ ε₁ ε₂ e τ} :
      RowSub ε₁ ε₂ →
      HasType sig Γ ε₁ e τ →
      HasType sig Γ ε₂ e τ

/-! ## Canonical Forms, Renaming & Capture-Avoiding Substitution Lemmas -/

theorem value_any_eff {sig : EffSig} {Γ : Ctx} {ε ε' : EffRow} {v : CoreExpr} {τ : CoreTy}
    (hv : IsValue v) (ht : HasType sig Γ ε v τ) : HasType sig Γ ε' v τ := by
  induction ht with
  | lit => exact .lit
  | pair _ _ ih₁ ih₂ =>
    cases hv with
    | pair hv₁ hv₂ => exact .pair (ih₁ hv₁) (ih₂ hv₂)
  | lam hbody => exact .lam hbody
  | scopeToken => exact .scopeToken
  | taskDone hvInner _ ih =>
    exact .taskDone hvInner (ih hvInner)
  | subEff _ _ ih => exact ih hv
  | var _ | app _ _ _ | perform _ _ | handleResume _ _ _ _ _ | handleAbort _ _ _
  | handleMulti _ _ _ _ _ _ | asyncScope _ _ | spawn _ _ _ _ | awaitTask _ =>
    cases hv

theorem canonical_arrow {sig : EffSig} {ε : EffRow} {v : CoreExpr} {dom cod : CoreTy} {fnEff : EffRow}
    (hv : IsValue v) (ht : HasType sig [] ε v (.arrow dom cod fnEff)) :
    ∃ body, v = .lam body ∧ HasType sig [dom] fnEff body cod := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.arrow dom cod fnEff = τ at ht
  induction ht with
  | lit | pair _ _ | scopeToken | taskDone _ _ => cases hτ
  | var hlk => subst hΓ; cases hlk
  | lam hbody =>
    subst hΓ
    injection hτ with h1 h2 h3
    subst h1; subst h2; subst h3
    exact ⟨_, rfl, hbody⟩
  | app _ _ _ | perform _ _ | handleResume _ _ _ _ _ | handleAbort _ _ _
  | handleMulti _ _ _ _ _ _ | asyncScope _ _ | spawn _ _ _ _ | awaitTask _ =>
    cases hv
  | subEff _ _ ih =>
    exact ih hv hΓ hτ

theorem canonical_scope {sig : EffSig} {ε : EffRow} {v : CoreExpr} {h : Nat}
    (hv : IsValue v) (ht : HasType sig [] ε v (.scope h)) :
    v = .scopeToken h := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.scope h = τ at ht
  induction ht with
  | lit | pair _ _ | lam _ | taskDone _ _ => cases hτ
  | var hlk => subst hΓ; cases hlk
  | scopeToken =>
    injection hτ with hh
    subst hh
    rfl
  | app _ _ _ | perform _ _ | handleResume _ _ _ _ _ | handleAbort _ _ _
  | handleMulti _ _ _ _ _ _ | asyncScope _ _ | spawn _ _ _ _ | awaitTask _ =>
    cases hv
  | subEff _ _ ih =>
    exact ih hv hΓ hτ

theorem canonical_task {sig : EffSig} {ε : EffRow} {v : CoreExpr} {h : Nat} {valTy : CoreTy}
    (hv : IsValue v) (ht : HasType sig [] ε v (.task h valTy)) :
    ∃ w, IsValue w ∧ v = .taskDone h w ∧ HasType sig [] ε w valTy := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hτ : CoreTy.task h valTy = τ at ht
  induction ht with
  | lit | pair _ _ | lam _ | scopeToken => cases hτ
  | var hlk => subst hΓ; cases hlk
  | taskDone hvw htw =>
    subst hΓ
    injection hτ with hh hvt
    subst hh; subst hvt
    exact ⟨_, hvw, rfl, htw⟩
  | app _ _ _ | perform _ _ | handleResume _ _ _ _ _ | handleAbort _ _ _
  | handleMulti _ _ _ _ _ _ | asyncScope _ _ | spawn _ _ _ _ | awaitTask _ =>
    cases hv
  | subEff hsub _ ih =>
    obtain ⟨w, hvw, hEq, htw⟩ := ih hv hΓ hτ
    exact ⟨w, hvw, hEq, .subEff hsub htw⟩

theorem isValue_rename {v : CoreExpr} (ρ : Nat → Nat) (hv : IsValue v) : IsValue (rename ρ v) := by
  induction hv generalizing ρ with
  | lit n => exact .lit n
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ ρ) (ih₂ ρ)
  | lam _ => exact .lam _
  | scopeToken h => exact .scopeToken h
  | taskDone h _ ih => exact .taskDone h (ih ρ)

theorem isValue_subst {v : CoreExpr} (σs : Nat → CoreExpr) (hv : IsValue v) : IsValue (subst σs v) := by
  induction hv generalizing σs with
  | lit n => exact .lit n
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ σs) (ih₂ σs)
  | lam _ => exact .lam _
  | scopeToken h => exact .scopeToken h
  | taskDone h _ ih => exact .taskDone h (ih σs)

theorem rename_typing {sig : EffSig} {Γ Γ' : Ctx} {ε : EffRow} {ρ : Nat → Nat} {e : CoreExpr} {τ : CoreTy}
    (ht : HasType sig Γ ε e τ)
    (hρ : ∀ i t, lookupCtx Γ i = some t → lookupCtx Γ' (ρ i) = some t) :
    HasType sig Γ' ε (rename ρ e) τ := by
  induction ht generalizing Γ' ρ with
  | lit => exact .lit
  | var hlk => exact .var (hρ _ _ hlk)
  | pair h₁ h₂ ih₁ ih₂ => exact .pair (ih₁ hρ) (ih₂ hρ)
  | lam _ ih =>
    apply HasType.lam
    apply ih
    intro i t hlk
    cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | app hfnSub _ _ ihf iha =>
    exact .app hfnSub (ihf hρ) (iha hρ)
  | perform hin _ iha =>
    exact .perform hin (iha hρ)
  | handleResume hMode hSafe hSubCl _ _ ihb ihcl =>
    apply HasType.handleResume hMode hSafe hSubCl (ihb hρ)
    apply ihcl
    intro i t hlk
    cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | handleAbort hMode _ _ ihb ihcl =>
    apply HasType.handleAbort hMode (ihb hρ)
    apply ihcl
    intro i t hlk
    cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | handleMulti hMode hSubComb _ _ _ _ ihb ihr₁ ihr₂ ihcomb =>
    refine .handleMulti hMode hSubComb (ihb hρ) ?_ ?_ (ihcomb hρ)
    · apply ihr₁
      intro i t hlk
      cases i with
      | zero => exact hlk
      | succ n => exact hρ n t hlk
    · apply ihr₂
      intro i t hlk
      cases i with
      | zero => exact hlk
      | succ n => exact hρ n t hlk
  | scopeToken => exact .scopeToken
  | taskDone hv _ ih =>
    exact .taskDone (isValue_rename ρ hv) (ih hρ)
  | asyncScope hRfTy _ ih =>
    apply HasType.asyncScope hRfTy
    intro r
    apply ih r
    intro i t hlk
    cases i with
    | zero => exact hlk
    | succ n => exact hρ n t hlk
  | spawn hSafe hSubTh _ _ ihsc ihth =>
    exact .spawn hSafe hSubTh (ihsc hρ) (ihth hρ)
  | awaitTask _ ihtk =>
    exact .awaitTask (ihtk hρ)
  | subEff hsub _ ih =>
    exact .subEff hsub (ih hρ)

theorem subst_typing {sig : EffSig} {Γ Γ' : Ctx} {ε : EffRow} {σs : Nat → CoreExpr} {e : CoreExpr} {τ : CoreTy}
    (ht : HasType sig Γ ε e τ)
    (hσ : ∀ i t, lookupCtx Γ i = some t → ∀ ε', HasType sig Γ' ε' (σs i) t) :
    HasType sig Γ' ε (subst σs e) τ := by
  induction ht generalizing Γ' σs with
  | lit => exact .lit
  | var hlk => exact hσ _ _ hlk _
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hσ) (ih₂ hσ)
  | lam _ ih =>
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
      exact rename_typing (hσ n t hlk ε') (fun _ _ hlj => hlj)
  | app hfnSub _ _ ihf iha =>
    exact .app hfnSub (ihf hσ) (iha hσ)
  | perform hin _ iha =>
    exact .perform hin (iha hσ)
  | handleResume hMode hSafe hSubCl _ _ ihb ihcl =>
    apply HasType.handleResume hMode hSafe hSubCl (ihb hσ)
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
      exact rename_typing (hσ n t hlk ε') (fun _ _ hlj => hlj)
  | handleAbort hMode _ _ ihb ihcl =>
    apply HasType.handleAbort hMode (ihb hσ)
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
      exact rename_typing (hσ n t hlk ε') (fun _ _ hlj => hlj)
  | handleMulti hMode hSubComb _ _ _ _ ihb ihr₁ ihr₂ ihcomb =>
    refine .handleMulti hMode hSubComb (ihb hσ) ?_ ?_ (ihcomb hσ)
    · apply ihr₁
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
        exact rename_typing (hσ n t hlk ε') (fun _ _ hlj => hlj)
    · apply ihr₂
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
        exact rename_typing (hσ n t hlk ε') (fun _ _ hlj => hlj)
  | scopeToken => exact .scopeToken
  | taskDone hv _ ih =>
    exact .taskDone (isValue_subst σs hv) (ih hσ)
  | asyncScope hRfTy _ ih =>
    apply HasType.asyncScope hRfTy
    intro r
    apply ih r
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
      exact rename_typing (hσ n t hlk ε') (fun _ _ hlj => hlj)
  | spawn hSafe hSubTh _ _ ihsc ihth =>
    exact .spawn hSafe hSubTh (ihsc hσ) (ihth hσ)
  | awaitTask _ ihtk =>
    exact .awaitTask (ihtk hσ)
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

/-! ## Theorem A: Static Fiber Linearity (`SpawnSafe` Excludes Control Effects Across `spawn`) -/

theorem perform_inversion {sig : EffSig} {Γ : Ctx} {ε : EffRow} {eff : String} {v : CoreExpr} {τ : CoreTy}
    (ht : HasType sig Γ ε (.perform eff v) τ) :
    InRow eff ε ∧ HasType sig Γ ε v (sig eff).paramTy ∧ τ = (sig eff).retTy := by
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

/-- Every unhandled `perform eff v` inside `ctx.plug (.perform eff v)` must belong to the enclosing row `ε`. -/
theorem plug_unhandled_in_row {sig : EffSig} {Γ : Ctx} {ctx : EvalCtx} {eff : String} {v : CoreExpr}
    {ε : EffRow} {τ : CoreTy}
    (hNoCapture : ctx.handles eff = false)
    (ht : HasType sig Γ ε (ctx.plug (.perform eff v)) τ) :
    InRow eff ε := by
  induction ctx generalizing Γ ε τ with
  | hole =>
    exact (perform_inversion ht).1
  | pairL c e₂ ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .pair (c.plug (.perform eff v)) e₂ → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | pair h₁ _ => injection hEq with hEq1 _; subst hEq1; exact ih hNoCapture h₁
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl
  | pairR v₁ _ c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .pair v₁ (c.plug (.perform eff v)) → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | pair _ h₂ => injection hEq with _ hEq2; subst hEq2; exact ih hNoCapture h₂
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl
  | appL c a ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .app (c.plug (.perform eff v)) a → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | app _ hf _ => injection hEq with hEq1 _; subst hEq1; exact ih hNoCapture hf
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl
  | appR f _ c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .app f (c.plug (.perform eff v)) → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | app _ _ ha => injection hEq with _ hEq2; subst hEq2; exact ih hNoCapture ha
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl
  | performArg outerEff c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .perform outerEff (c.plug (.perform eff v)) → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | perform _ ha => injection hEq with _ hEq2; subst hEq2; exact ih hNoCapture ha
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl
  | handleResCtx hEff c cl ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNoCapture
    obtain ⟨hNe, hInner⟩ := hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleResume hEff (c.plug (.perform eff v)) cl → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | handleResume _ _ _ hb _ =>
        injection hEq with h1 hbEq _
        subst h1; subst hbEq
        cases ih hInner hb with
        | here => exact False.elim (hNe rfl)
        | there htl => exact htl
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl
  | handleAbtCtx hEff c cl ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNoCapture
    obtain ⟨hNe, hInner⟩ := hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleAbort hEff (c.plug (.perform eff v)) cl → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | handleAbort _ hb _ =>
        injection hEq with h1 hbEq _
        subst h1; subst hbEq
        cases ih hInner hb with
        | here => exact False.elim (hNe rfl)
        | there htl => exact htl
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl
  | handleMultiCtx hEff c r₁ r₂ comb ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNoCapture
    obtain ⟨hNe, hInner⟩ := hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleMulti hEff (c.plug (.perform eff v)) r₁ r₂ comb → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | handleMulti _ _ hb _ _ _ =>
        injection hEq with h1 hbEq _ _ _
        subst h1; subst hbEq
        cases ih hInner hb with
        | here => exact False.elim (hNe rfl)
        | there htl => exact htl
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl
  | spawnL c th ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .spawn (c.plug (.perform eff v)) th → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | spawn _ _ hsc _ => injection hEq with hEq1 _; subst hEq1; exact ih hNoCapture hsc
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl
  | spawnFiber h c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .spawn (.scopeToken h) (c.plug (.perform eff v)) → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | spawn _ hSubTh _ hth => injection hEq with _ hEq2; subst hEq2; exact hSubTh (ih hNoCapture hth)
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl
  | awaitCtx c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .awaitTask (c.plug (.perform eff v)) → InRow eff ε₀ := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | awaitTask htk => injection hEq with hEq1; subst hEq1; exact ih hNoCapture htk
      | subEff hsub _ ihS => exact hsub (ihS hEq)
      | _ => cases hEq
    exact hSub ht rfl

/-- **Spawn Fiber Linearity Theorem**: No non-linear `.control` effect (0-shot `handleAbort` or
    multi-shot `handleMulti`) can ever intercept a `perform` across a concurrent `spawnFiber` boundary! -/
theorem control_effect_never_crosses_spawn {sig : EffSig} {Γ : Ctx} {ctx : EvalCtx} {eff : String} {v : CoreExpr}
    {ε : EffRow} {τ : CoreTy}
    (hMode : (sig eff).mode = .control)
    (hNoCapture : ctx.handles eff = false)
    (ht : HasType sig Γ ε (ctx.plug (.perform eff v)) τ) :
    ctx.crossesSpawn = false := by
  induction ctx generalizing Γ ε τ with
  | hole => rfl
  | pairL c e₂ ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .pair (c.plug (.perform eff v)) e₂ → c.crossesSpawn = false := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | pair h₁ _ => injection hEq with hEq1 _; subst hEq1; exact ih hNoCapture h₁
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact hSub ht rfl
  | pairR v₁ _ c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .pair v₁ (c.plug (.perform eff v)) → c.crossesSpawn = false := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | pair _ h₂ => injection hEq with _ hEq2; subst hEq2; exact ih hNoCapture h₂
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact hSub ht rfl
  | appL c a ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .app (c.plug (.perform eff v)) a → c.crossesSpawn = false := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | app _ hf _ => injection hEq with hEq1 _; subst hEq1; exact ih hNoCapture hf
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact hSub ht rfl
  | appR f _ c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .app f (c.plug (.perform eff v)) → c.crossesSpawn = false := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | app _ _ ha => injection hEq with _ hEq2; subst hEq2; exact ih hNoCapture ha
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact hSub ht rfl
  | performArg outerEff c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .perform outerEff (c.plug (.perform eff v)) → c.crossesSpawn = false := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | perform _ ha => injection hEq with _ hEq2; subst hEq2; exact ih hNoCapture ha
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact hSub ht rfl
  | handleResCtx hEff c cl ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff] at hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleResume hEff (c.plug (.perform eff v)) cl → c.crossesSpawn = false := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | handleResume _ _ _ hb _ => injection hEq with _ hbEq _; subst hbEq; exact ih hNoCapture.2 hb
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact hSub ht rfl
  | handleAbtCtx hEff c cl ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff] at hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleAbort hEff (c.plug (.perform eff v)) cl → c.crossesSpawn = false := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | handleAbort _ hb _ => injection hEq with _ hbEq _; subst hbEq; exact ih hNoCapture.2 hb
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact hSub ht rfl
  | handleMultiCtx hEff c r₁ r₂ comb ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff] at hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleMulti hEff (c.plug (.perform eff v)) r₁ r₂ comb → c.crossesSpawn = false := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | handleMulti _ _ hb _ _ _ => injection hEq with _ hbEq _ _ _; subst hbEq; exact ih hNoCapture.2 hb
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact hSub ht rfl
  | spawnL c th ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .spawn (c.plug (.perform eff v)) th → c.crossesSpawn = false := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | spawn _ _ hsc _ => injection hEq with hEq1 _; subst hEq1; exact ih hNoCapture hsc
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact hSub ht rfl
  | spawnFiber h c _ =>
    have hFalse : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .spawn (.scopeToken h) (c.plug (.perform eff v)) → False := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | spawn hSafe _ _ hth =>
        injection hEq with _ hEq2
        subst hEq2
        have hInner : c.handles eff = false := hNoCapture
        have hinTh : InRow eff _ := plug_unhandled_in_row hInner hth
        have hOne : (sig eff).mode = .oneShotTail := hSafe hinTh
        rw [hMode] at hOne
        cases hOne
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact False.elim (hFalse ht rfl)
  | awaitCtx c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .awaitTask (c.plug (.perform eff v)) → c.crossesSpawn = false := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq
      induction ht0 with
      | awaitTask htk => injection hEq with hEq1; subst hEq1; exact ih hNoCapture htk
      | subEff _ _ ihS => exact ihS hEq
      | _ => cases hEq
    exact hSub ht rfl

/-! ## Context Decomposition for Delimited `perform` Interception -/

/-- Decompose `HasType sig Γ ε (ctx.plug (.perform eff v)) τ` when `ctx` does not shadow `eff`. -/
theorem plug_perform_decomp {sig : EffSig} {Γ : Ctx} {ctx : EvalCtx} {eff : String} {v : CoreExpr}
    {ε : EffRow} {τ : CoreTy}
    (hNoCapture : ctx.handles eff = false)
    (hv : IsValue v)
    (ht : HasType sig Γ ε (ctx.plug (.perform eff v)) τ) :
    HasType sig Γ ε v (sig eff).paramTy ∧
    (∀ {ε_r : EffRow} {r : CoreExpr},
      (ctx.crossesSpawn = true → SpawnSafe sig ε_r) →
      HasType sig Γ ε_r r (sig eff).retTy →
      HasType sig Γ (appendRow ε ε_r) (ctx.plug r) τ) := by
  induction ctx generalizing Γ ε τ with
  | hole =>
    obtain ⟨_, harg, hτ⟩ := perform_inversion ht
    subst hτ
    refine ⟨harg, fun _ hr => .subEff (RowSub.append_right ε _) hr⟩
  | pairL c e₂ ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .pair (c.plug (.perform eff v)) e₂ →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (c.crossesSpawn = true → SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.pair (c.plug r) e₂) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | pair h₁ h₂ =>
        injection hEq0 with hEq1 hEq2
        subst hEq1; subst hEq2
        obtain ⟨hvTy, hPlug⟩ := ih hNoCapture h₁
        refine ⟨hvTy, fun hSafeR hr => .pair (hPlug hSafeR hr) (.subEff (RowSub.append_left _ _) h₂)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | pairR v₁ _ c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .pair v₁ (c.plug (.perform eff v)) →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (c.crossesSpawn = true → SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.pair v₁ (c.plug r)) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | pair h₁ h₂ =>
        injection hEq0 with hEq1 hEq2
        subst hEq1; subst hEq2
        obtain ⟨hvTy, hPlug⟩ := ih hNoCapture h₂
        refine ⟨hvTy, fun hSafeR hr => .pair (.subEff (RowSub.append_left _ _) h₁) (hPlug hSafeR hr)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | appL c a ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .app (c.plug (.perform eff v)) a →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (c.crossesSpawn = true → SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.app (c.plug r) a) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | app hfnSub hf ha =>
        injection hEq0 with hfEq haEq
        subst hfEq; subst haEq
        obtain ⟨hvTy, hPlug⟩ := ih hNoCapture hf
        refine ⟨hvTy, fun hSafeR hr => .app (RowSub.trans hfnSub (RowSub.append_left _ _)) (hPlug hSafeR hr) (.subEff (RowSub.append_left _ _) ha)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | appR f _ c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .app f (c.plug (.perform eff v)) →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (c.crossesSpawn = true → SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.app f (c.plug r)) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | app hfnSub hf ha =>
        injection hEq0 with hfEq haEq
        subst hfEq; subst haEq
        obtain ⟨hvTy, hPlug⟩ := ih hNoCapture ha
        refine ⟨hvTy, fun hSafeR hr => .app (RowSub.trans hfnSub (RowSub.append_left _ _)) (.subEff (RowSub.append_left _ _) hf) (hPlug hSafeR hr)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | performArg outerEff c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .perform outerEff (c.plug (.perform eff v)) →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (c.crossesSpawn = true → SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.perform outerEff (c.plug r)) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | perform hin ha =>
        injection hEq0 with heffEq haEq
        subst heffEq; subst haEq
        obtain ⟨hvTy, hPlug⟩ := ih hNoCapture ha
        refine ⟨hvTy, fun hSafeR hr => .perform (RowSub.append_left _ _ hin) (hPlug hSafeR hr)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | handleResCtx hEff c cl ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff] at hNoCapture
    obtain ⟨_, hNoCapInner⟩ := hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleResume hEff (c.plug (.perform eff v)) cl →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (c.crossesSpawn = true → SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.handleResume hEff (c.plug r) cl) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | @handleResume _ εInner _ _ _ _ _ hMode hSafeCl hSubCl hb hcl =>
        injection hEq0 with h1 hbEq hclEq
        subst h1; subst hbEq; subst hclEq
        obtain ⟨hvTyExt, hPlug⟩ := ih hNoCapInner hb
        have hvTy : HasType sig _ εInner v (sig eff).paramTy := value_any_eff hv hvTyExt
        refine ⟨hvTy, fun hSafeR hr => .handleResume hMode hSafeCl (RowSub.trans hSubCl (RowSub.append_left _ _)) (hPlug hSafeR hr) hcl⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | handleAbtCtx hEff c cl ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff] at hNoCapture
    obtain ⟨_, hNoCapInner⟩ := hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleAbort hEff (c.plug (.perform eff v)) cl →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (c.crossesSpawn = true → SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.handleAbort hEff (c.plug r) cl) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | @handleAbort _ εInner _ _ _ _ hMode hb hcl =>
        injection hEq0 with h1 hbEq hclEq
        subst h1; subst hbEq; subst hclEq
        obtain ⟨hvTyExt, hPlug⟩ := ih hNoCapInner hb
        have hvTy : HasType sig _ εInner v (sig eff).paramTy := value_any_eff hv hvTyExt
        refine ⟨hvTy, fun hSafeR hr => .handleAbort hMode (hPlug hSafeR hr) (.subEff (RowSub.append_left _ _) hcl)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | handleMultiCtx hEff c r₁ r₂ comb ih =>
    simp only [EvalCtx.handles, Bool.or_eq_false_iff] at hNoCapture
    obtain ⟨_, hNoCapInner⟩ := hNoCapture
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .handleMulti hEff (c.plug (.perform eff v)) r₁ r₂ comb →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (c.crossesSpawn = true → SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.handleMulti hEff (c.plug r) r₁ r₂ comb) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | @handleMulti _ εInner _ _ _ _ _ _ _ hMode hSubComb hb hr₁ hr₂ hcomb =>
        injection hEq0 with h1 hbEq hr1Eq hr2Eq hcombEq
        subst h1; subst hbEq; subst hr1Eq; subst hr2Eq; subst hcombEq
        obtain ⟨hvTyExt, hPlug⟩ := ih hNoCapInner hb
        have hvTy : HasType sig _ εInner v (sig eff).paramTy := value_any_eff hv hvTyExt
        refine ⟨hvTy, fun hSafeR hr => .handleMulti hMode (RowSub.trans hSubComb (RowSub.append_left _ _))
          (hPlug hSafeR hr)
          (.subEff (RowSub.append_left _ _) hr₁)
          (.subEff (RowSub.append_left _ _) hr₂)
          (.subEff (RowSub.append_left _ _) hcomb)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | spawnL c th ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .spawn (c.plug (.perform eff v)) th →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (c.crossesSpawn = true → SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.spawn (c.plug r) th) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | spawn hSafeTh hSubTh hsc hth =>
        injection hEq0 with hscEq hthEq
        subst hscEq; subst hthEq
        obtain ⟨hvTy, hPlug⟩ := ih hNoCapture hsc
        refine ⟨hvTy, fun hSafeR hr => .spawn hSafeTh (RowSub.trans hSubTh (RowSub.append_left _ _)) (hPlug hSafeR hr) hth⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl
  | spawnFiber h c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .spawn (.scopeToken h) (c.plug (.perform eff v)) →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.spawn (.scopeToken h) (c.plug r)) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | spawn hSafeTh hSubTh hsc hth =>
        injection hEq0 with hscEq hthEq
        subst hscEq; subst hthEq
        obtain ⟨hvTyTh, hPlugTh⟩ := ih hNoCapture hth
        refine ⟨.subEff hSubTh hvTyTh, fun hSafeR hr =>
          .spawn (SpawnSafe.append hSafeTh hSafeR)
            (RowSub.append_mono_left hSubTh _)
            (.subEff (RowSub.append_left _ _) hsc)
            (hPlugTh (fun _ => hSafeR) hr)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    obtain ⟨hvTy, hPlug⟩ := hSub ht rfl
    exact ⟨hvTy, fun hSafeImp hr => hPlug (hSafeImp rfl) hr⟩
  | awaitCtx c ih =>
    have hSub : ∀ {Γ₀ ε₀ τ₀ full}, HasType sig Γ₀ ε₀ full τ₀ → full = .awaitTask (c.plug (.perform eff v)) →
        HasType sig Γ₀ ε₀ v (sig eff).paramTy ∧
        (∀ {ε_r r}, (c.crossesSpawn = true → SpawnSafe sig ε_r) → HasType sig Γ₀ ε_r r (sig eff).retTy →
          HasType sig Γ₀ (appendRow ε₀ ε_r) (.awaitTask (c.plug r)) τ₀) := by
      intro Γ₀ ε₀ τ₀ full ht0 hEq0
      induction ht0 with
      | awaitTask htk =>
        injection hEq0 with htkEq
        subst htkEq
        obtain ⟨hvTy, hPlug⟩ := ih hNoCapture htk
        refine ⟨hvTy, fun hSafeR hr => .awaitTask (hPlug hSafeR hr)⟩
      | subEff hsub _ ihSub =>
        obtain ⟨hvTy, hPlug⟩ := ihSub hEq0
        refine ⟨.subEff hsub hvTy, fun hSafeR hr => .subEff (RowSub.append_mono_left hsub _) (hPlug hSafeR hr)⟩
      | _ => cases hEq0
    exact hSub ht rfl

/-! ## Theorem 1: Preservation (Subject Reduction) -/

theorem preservation {sig : EffSig} {ε : EffRow} {e e' : CoreExpr} {τ : CoreTy}
    (ht : HasType sig [] ε e τ) (hs : Step e e') :
    HasType sig [] ε e' τ := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht generalizing e' with
  | lit | lam _ | scopeToken | taskDone _ _ => cases hs
  | var hlk => subst hΓ; cases hlk
  | subEff hsub _ ih =>
    exact .subEff hsub (ih hs hΓ)
  | pair h₁ h₂ ih₁ ih₂ =>
    subst hΓ
    cases hs with
    | pairL hs₁ => exact .pair (ih₁ hs₁ rfl) h₂
    | pairR _ hs₂ => exact .pair h₁ (ih₂ hs₂ rfl)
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
  | perform hin _ iha =>
    subst hΓ
    cases hs with
    | performArg hsa =>
      exact .perform hin (iha hsa rfl)
  | handleResume hMode hSafeCl hSubCl hb hcl ihb _ =>
    subst hΓ
    cases hs with
    | handleResRet hv =>
      exact value_any_eff hv hb
    | handleResStep hsb =>
      exact .handleResume hMode hSafeCl hSubCl (ihb hsb rfl) hcl
    | handleResPerform hv hNoCap =>
      obtain ⟨hvExt, hPlug⟩ := plug_perform_decomp hNoCap hv hb
      have hSubRes := subst0_typing hv (value_any_eff hv hvExt) hcl
      apply HasType.handleResume hMode hSafeCl hSubCl _ hcl
      exact .subEff (RowSub.append_lub (RowSub.refl _) (RowSub.trans hSubCl (RowSub.step _ _)))
        (hPlug (fun _ => hSafeCl) hSubRes)
  | handleAbort hMode hb hcl ihb _ =>
    subst hΓ
    cases hs with
    | handleAbtRet hv =>
      exact value_any_eff hv hb
    | handleAbtStep hsb =>
      exact .handleAbort hMode (ihb hsb rfl) hcl
    | handleAbtPerform hv hNoCap =>
      obtain ⟨hvExt, _⟩ := plug_perform_decomp hNoCap hv hb
      exact subst0_typing hv (value_any_eff hv hvExt) hcl
  | @handleMulti _ ε₀ _ eff₀ _ _ _ _ _ hMode hSubComb hb hr₁ hr₂ hcomb ihb _ _ _ =>
    subst hΓ
    cases hs with
    | handleMultiRet hv =>
      exact value_any_eff hv hb
    | handleMultiStep hsb =>
      exact .handleMulti hMode hSubComb (ihb hsb rfl) hr₁ hr₂ hcomb
    | @handleMultiPerform _ ctx _ _ _ _ hv hNoCap =>
      have hNoCross : ctx.crossesSpawn = false :=
        control_effect_never_crosses_spawn hMode hNoCap hb
      have hVacuous : ∀ {ε_r : EffRow}, ctx.crossesSpawn = true → SpawnSafe sig ε_r := by
        intro _ hTrue
        rw [hNoCross] at hTrue
        cases hTrue
      obtain ⟨hvExt, hPlug⟩ := plug_perform_decomp hNoCap hv hb
      have hRowLub : RowSub (appendRow (.extend eff₀ ε₀) ε₀) (.extend eff₀ ε₀) :=
        RowSub.append_lub (RowSub.refl (.extend eff₀ ε₀)) (RowSub.step eff₀ ε₀)
      have hBr₁ := HasType.handleMulti hMode hSubComb
        (.subEff hRowLub (hPlug hVacuous (subst0_typing hv (value_any_eff hv hvExt) hr₁))) hr₁ hr₂ hcomb
      have hBr₂ := HasType.handleMulti hMode hSubComb
        (.subEff hRowLub (hPlug hVacuous (subst0_typing hv (value_any_eff hv hvExt) hr₂))) hr₁ hr₂ hcomb
      exact .app hSubComb (.app hSubComb hcomb hBr₁) hBr₂
  | @asyncScope _ _ h body _ _ hBody _ =>
    subst hΓ
    cases hs with
    | asyncScopeEnter =>
      exact subst0_typing (.scopeToken h) .scopeToken (hBody h)
  | spawn hSafeTh hSubTh hsc hth ihsc ihth =>
    subst hΓ
    cases hs with
    | spawnDone hv =>
      have hTokEq := canonical_scope (.scopeToken _) hsc
      injection hTokEq with hhEq
      subst hhEq
      exact .taskDone hv (.subEff hSubTh hth)
    | spawnL hssc =>
      exact .spawn hSafeTh hSubTh (ihsc hssc rfl) hth
    | spawnFiberStep hsth =>
      exact .spawn hSafeTh hSubTh hsc (ihth hsth rfl)
  | awaitTask htk ihtk =>
    subst hΓ
    cases hs with
    | awaitDone hv =>
      obtain ⟨w, _, hEq, htw⟩ := canonical_task (.taskDone _ hv) htk
      injection hEq with _ hwEq
      subst hwEq
      exact htw
    | awaitStep hstk =>
      exact .awaitTask (ihtk hstk rfl)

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
  | lit => exact .val (.lit _)
  | var hlk => subst hΓ; cases hlk
  | lam _ => exact .val (.lam _)
  | scopeToken => exact .val (.scopeToken _)
  | taskDone hv _ => exact .val (.taskDone _ hv)
  | subEff hsub _ ih =>
    rcases ih hΓ with hv | hs | ⟨eff, v, ctx, hv, hnc, heq, hin⟩
    · exact .val hv
    · exact .step hs
    · exact .performActive ⟨eff, v, ctx, hv, hnc, heq, hsub hin⟩
  | pair _ _ ih₁ ih₂ =>
    subst hΓ
    rcases ih₁ rfl with hv₁ | ⟨e₁', hs₁⟩ | ⟨eff, v, ctx, hv, hnc, heq₁, hin⟩
    · rcases ih₂ rfl with hv₂ | ⟨e₂', hs₂⟩ | ⟨eff, v, ctx, hv, hnc, heq₂, hin⟩
      · exact .val (.pair hv₁ hv₂)
      · exact .step ⟨_, .pairR hv₁ hs₂⟩
      · subst heq₂
        exact .performActive ⟨eff, v, .pairR _ hv₁ ctx, hv, hnc, rfl, hin⟩
    · exact .step ⟨_, .pairL hs₁⟩
    · subst heq₁
      exact .performActive ⟨eff, v, .pairL ctx _, hv, hnc, rfl, hin⟩
  | app _ hf _ ihf iha =>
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
  | perform hin _ iha =>
    subst hΓ
    rcases iha rfl with hva | ⟨a', hsa⟩ | ⟨eff', v, ctx, hv, hnc, haeq, hin'⟩
    · exact .performActive ⟨_, _, .hole, hva, rfl, rfl, hin⟩
    · exact .step ⟨_, .performArg hsa⟩
    · subst haeq
      exact .performActive ⟨eff', v, .performArg _ ctx, hv, hnc, rfl, hin'⟩
  | @handleResume _ ε₀ _ hEff body clause _ _ _ _ _ _ ihb _ =>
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
  | @handleAbort _ ε₀ hEff body clause _ _ _ _ ihb _ =>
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
  | @handleMulti _ ε₀ _ hEff body r₁ r₂ comb _ _ _ _ _ _ _ ihb _ _ _ =>
    subst hΓ
    rcases ihb rfl with hvb | ⟨b', hsb⟩ | ⟨eff, v, ctx, hv, hnc, hbeq, hin⟩
    · exact .step ⟨_, .handleMultiRet hvb⟩
    · exact .step ⟨_, .handleMultiStep hsb⟩
    · subst hbeq
      by_cases hEq : hEff = eff
      · subst hEq
        exact .step ⟨_, .handleMultiPerform hv hnc⟩
      · cases hin with
        | here => exact False.elim (hEq rfl)
        | there hinOuter =>
          have hnc' : (EvalCtx.handleMultiCtx hEff ctx r₁ r₂ comb).handles eff = false := by
            simp [EvalCtx.handles, beq_eq_false_iff_ne.mpr hEq, hnc]
          exact .performActive ⟨eff, v, .handleMultiCtx hEff ctx r₁ r₂ comb, hv, hnc', rfl, hinOuter⟩
  | asyncScope _ _ _ =>
    exact .step ⟨_, .asyncScopeEnter⟩
  | spawn _ hSubTh hsc _ ihsc ihth =>
    subst hΓ
    rcases ihsc rfl with hvsc | ⟨sc', hssc⟩ | ⟨eff, v, ctx, hv, hnc, hsceq, hin⟩
    · have hTok := canonical_scope hvsc hsc
      subst hTok
      rcases ihth rfl with hvth | ⟨th', hsth⟩ | ⟨eff, v, ctx, hv, hnc, htheq, hinTh⟩
      · exact .step ⟨_, .spawnDone hvth⟩
      · exact .step ⟨_, .spawnFiberStep hsth⟩
      · subst htheq
        exact .performActive ⟨eff, v, .spawnFiber _ ctx, hv, hnc, rfl, hSubTh hinTh⟩
    · exact .step ⟨_, .spawnL hssc⟩
    · subst hsceq
      exact .performActive ⟨eff, v, .spawnL ctx _, hv, hnc, rfl, hin⟩
  | awaitTask htk ihtk =>
    subst hΓ
    rcases ihtk rfl with hvtk | ⟨tk', hstk⟩ | ⟨eff, v, ctx, hv, hnc, htkeq, hin⟩
    · obtain ⟨w, hvw, hEq, _⟩ := canonical_task hvtk htk
      subst hEq
      exact .step ⟨_, .awaitDone hvw⟩
    · exact .step ⟨_, .awaitStep hstk⟩
    · subst htkeq
      exact .performActive ⟨eff, v, .awaitCtx ctx, hv, hnc, rfl, hin⟩

/-! ## Theorem 3: Pure Effect Safety, Multi-Step Soundness & Rank-2 Region Non-Escape -/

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

/-- **Main Soundness Theorem**: A well-typed pure (`/ {}`) Rowa program (including concurrent
    `asyncScope`/`spawn`/`awaitTask` and 1-shot/0-shot/2-shot handlers) never gets stuck
    or performs an unhandled effect after any number of reduction steps. -/
theorem effect_soundness {sig : EffSig} {e e' : CoreExpr} {τ : CoreTy}
    (ht : HasType sig [] .empty e τ) (hsteps : Steps e e') :
    IsValue e' ∨ ∃ e'', Step e' e'' :=
  pure_effect_safety (steps_preservation ht hsteps)

/-- Any well-typed value of a `RegionFreeTy h τ` type contains zero leaked `scopeToken h` or `taskDone h _` handles. -/
theorem value_no_leaked_region {sig : EffSig} {ε : EffRow} {h : Nat} {v : CoreExpr} {τ : CoreTy}
    (hv : IsValue v) (ht : HasType sig [] ε v τ) (hRf : RegionFreeTy h τ = true) :
    NoLeakedRegionHandle h v = true := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | lit => rfl
  | lam _ => rfl
  | var hlk => subst hΓ; cases hlk
  | scopeToken =>
    exact hRf
  | taskDone hvInner _ ih =>
    simp only [RegionFreeTy, Bool.and_eq_true] at hRf
    simp only [NoLeakedRegionHandle, Bool.and_eq_true]
    exact ⟨hRf.1, ih hvInner hRf.2 hΓ⟩
  | pair _ _ ih₁ ih₂ =>
    cases hv with
    | pair hv₁ hv₂ =>
      simp only [RegionFreeTy, Bool.and_eq_true] at hRf
      simp only [NoLeakedRegionHandle, Bool.and_eq_true]
      exact ⟨ih₁ hv₁ hRf.1 hΓ, ih₂ hv₂ hRf.2 hΓ⟩
  | subEff _ _ ih =>
    exact ih hv hRf hΓ
  | app _ _ _ | perform _ _ | handleResume _ _ _ _ _ | handleAbort _ _ _
  | handleMulti _ _ _ _ _ _ | asyncScope _ _ | spawn _ _ _ _ | awaitTask _ =>
    cases hv

theorem asyncScope_inversion_region_free {sig : EffSig} {Γ : Ctx} {ε : EffRow} {h : Nat}
    {body : Nat → CoreExpr} {τ : CoreTy}
    (ht : HasType sig Γ ε (.asyncScope h body) τ) :
    RegionFreeTy h τ = true := by
  generalize he : CoreExpr.asyncScope h body = e at ht
  induction ht with
  | asyncScope hRf _ =>
    injection he with hhEq _
    subst hhEq
    exact hRf
  | subEff _ _ ih =>
    exact ih he
  | _ => cases he

/-- **Rank-2 Region Non-Escape Theorem**: For any well-typed `asyncScope h body`, if it reduces in
    any number of concurrent/effectful steps to a value `v`, `v` can **never** contain a leaked
    `AsyncScope<h>` (`scopeToken h`) or `Task<h, _>` (`taskDone h _`) capability handle! -/
theorem asyncScope_region_non_escape {sig : EffSig} {ε : EffRow} {h : Nat}
    {body : Nat → CoreExpr} {v : CoreExpr} {τ : CoreTy}
    (ht : HasType sig [] ε (.asyncScope h body) τ)
    (hsteps : Steps (.asyncScope h body) v)
    (hv : IsValue v) :
    NoLeakedRegionHandle h v = true :=
  value_no_leaked_region hv (steps_preservation ht hsteps) (asyncScope_inversion_region_free ht)

end Rowa.Soundness
