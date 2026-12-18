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
  | conv _ e _ iht ihb => exact .conv (iht v r) (e.rename ρ) (ihb v r)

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
  | conv _ e _ iht ihb => exact .conv (iht v s) (e.subst σ) (ihb v s)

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

/-- Replacing a binder's domain by a convertible one preserves the body judgment. -/
theorem HasType.changeDomain {body b : Term (n+1)} (h : HasType (Γ.extend a) body b)
    (ha : HasType Γ a (.univ u)) (ht : HasType Γ t (.univ v)) (e : Conv a t) :
    HasType (Γ.extend t) body b := by
  have s : Subst.Respects Term.var (Γ.extend a) (Γ.extend t) := by
    intro i
    rw [Term.subst_id]
    cases i using Fin.cases with
    | zero =>
      exact .conv (.var 0 (.extend ht)) (e.symm.rename Fin.succ) (ha.weaken ht)
    | succ i => exact .var i.succ (.extend ht)
  simpa only [Term.subst_id] using h.subst (.extend ht) s

theorem Valid.lookup (v : Valid Γ) (i : Fin n) : ∃ u, HasType Γ (Γ.lookup i) (.univ u) := by
  induction Γ with
  | empty => exact Fin.elim0 i
  | extend _ _ ih =>
    cases v with
    | extend ha =>
      cases i using Fin.cases with
      | zero => exact ⟨_, ha.weaken ha⟩
      | succ i =>
        obtain ⟨_, hi⟩ := ih ha.valid i
        exact ⟨_, hi.weaken ha⟩

/-- Every type occurring on the right of a judgment inhabits a universe. -/
theorem HasType.regular (h : HasType Γ t a) : ∃ u, HasType Γ a (.univ u) := by
  induction h using HasType.rec (motive_1 := fun _ _ => True) with
  | empty | extend => trivial
  | var i v _ => exact v.lookup i
  | univ _ h => exact ⟨_, .univ _ h⟩
  | pi h _ _ _ => exact ⟨_, .univ _ h.valid⟩
  | lam ha _ _ iht =>
    obtain ⟨_, hb⟩ := iht
    exact ⟨_, .pi ha hb⟩
  | app _ hx ihf _ =>
    obtain ⟨_, hp⟩ := ihf
    obtain ⟨_, _, _, hb, _⟩ := hp.generation
    exact ⟨_, hb.instantiate hx⟩
  | conv _ _ hb _ _ => exact ⟨_, hb⟩

end Rowa.Core
