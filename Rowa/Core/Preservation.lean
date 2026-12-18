import Rowa.Core.Reduction
import Rowa.Core.Substitution
import Rowa.Core.Typing

/-! Renaming first gives weakening. Weakening then lets a typed substitution
cross a binder without capturing any variable of its images. -/

namespace Rowa.Core

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {t a : Term n}

def Ren.Respects (ρ : Ren n m) (Γ : Context n) (Δ : Context m) : Prop :=
  ∀ i, Δ.lookup (ρ i) = (Γ.lookup i).rename ρ

theorem Ren.Respects.lift {ρ : Ren n m} (h : ρ.Respects Γ Δ) (b : Term n) :
    ρ.lift.Respects (Γ.extend b) (Δ.extend (b.rename ρ)) := by
  intro i
  cases i using Fin.cases with
  | zero => exact (b.rename_weaken ρ).symm
  | succ i =>
    change (Δ.lookup (ρ i)).weaken = (Γ.lookup i).weaken.rename ρ.lift
    rw [h, Term.rename_weaken]

theorem HasType.rename (h : HasType Γ t a) {ρ : Ren n m} (v : Valid Δ)
    (r : ρ.Respects Γ Δ) : HasType Δ (t.rename ρ) (a.rename ρ) := by
  induction h using HasType.rec (motive_1 := fun _ _ => True) generalizing m with
  | empty | extend => trivial
  | var i _ _ =>
    rw [← r i]
    exact .var (ρ i) v
  | univ u _ _ => exact .univ u v
  | pi _ _ iha ihb =>
    have ha := iha v r
    exact .pi ha (ihb (.extend ha) (r.lift _))
  | lam _ _ iha iht =>
    have ha := iha v r
    exact .lam ha (iht (.extend ha) (r.lift _))
  | app _ _ ihf ihx =>
    rw [Term.rename_instantiate]
    exact .app (ihf v r) (ihx v r)

theorem HasType.weaken (h : HasType Γ t a) {b : Term n} (hb : HasType Γ b (.univ u)) :
    HasType (Γ.extend b) t.weaken a.weaken :=
  h.rename (ρ := Fin.succ) (.extend hb) (fun _ => rfl)

def Subst.Respects (σ : Subst n m) (Γ : Context n) (Δ : Context m) : Prop :=
  ∀ i, HasType Δ (σ i) ((Γ.lookup i).subst σ)

theorem Subst.Respects.lift {σ : Subst n m} (h : σ.Respects Γ Δ) {b : Term n}
    (hb : HasType Δ (b.subst σ) (.univ u)) :
    σ.lift.Respects (Γ.extend b) (Δ.extend (b.subst σ)) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change HasType _ (.var 0) (b.weaken.subst σ.lift)
    rw [Term.subst_weaken]
    exact .var 0 (.extend hb)
  | succ i =>
    change HasType _ (σ i).weaken ((Γ.lookup i).weaken.subst σ.lift)
    rw [Term.subst_weaken]
    exact (h i).weaken hb

theorem HasType.subst (h : HasType Γ t a) {σ : Subst n m} (v : Valid Δ)
    (s : σ.Respects Γ Δ) : HasType Δ (t.subst σ) (a.subst σ) := by
  induction h using HasType.rec (motive_1 := fun _ _ => True) generalizing m with
  | empty | extend => trivial
  | var i _ _ => exact s i
  | univ u _ _ => exact .univ u v
  | pi _ _ iha ihb =>
    have ha := iha v s
    exact .pi ha (ihb (.extend ha) (s.lift ha))
  | lam _ _ iha iht =>
    have ha := iha v s
    exact .lam ha (iht (.extend ha) (s.lift ha))
  | app _ _ ihf ihx =>
    rw [Term.subst_instantiate]
    exact .app (ihf v s) (ihx v s)

theorem HasType.instantiate {body b : Term (n + 1)} (h : HasType (Γ.extend a) body b)
    (hx : HasType Γ t a) : HasType Γ (body.instantiate t) (b.instantiate t) := by
  apply h.subst hx.valid
  intro i
  cases i using Fin.cases with
  | zero =>
    change HasType Γ t (a.weaken.instantiate t)
    rwa [Term.instantiate_weaken]
  | succ i =>
    change HasType Γ (.var i) ((Γ.lookup i).weaken.instantiate t)
    rw [Term.instantiate_weaken]
    exact .var i hx.valid

/-- One weak-head step preserves the exact type, including in open contexts. -/
theorem HasType.preservation {t' : Term n} (h : HasType Γ t a) (step : Step t t') :
    HasType Γ t' a := by
  induction step generalizing a with
  | beta =>
    cases h with
    | app hf hx =>
      cases hf with
      | lam _ ht => exact ht.instantiate hx
  | app _ ih =>
    cases h with
    | app hf hx => exact .app (ih hf) hx

/-- Without conversion, reducing the type argument of polymorphic identity
can change its result type from `X → X` to `Y → Y` even when `X` steps to `Y`. -/
theorem argument_counterexample :
    ∃ f x y a b : Term 0, Step x y ∧ HasType .empty (.app f x) a ∧
      HasType .empty (.app f y) b ∧ ¬ HasType .empty (.app f y) a := by
  have hy := HasType.univ 0 .empty
  have hu := HasType.univ 1 .empty
  have hx := HasType.app (.lam hu (.var 0 (.extend hu))) hy
  have before := HasType.app (identity_typed 1) hx
  have after := HasType.app (identity_typed 1) hy
  refine ⟨_, _, _, _, _, ?_, before, after, ?_⟩
  · exact .beta
  · intro h
    have eq := after.unique h
    cases eq

end Rowa.Core
