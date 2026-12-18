import Rowa.Core.Syntax

/-! Substitution on open terms. Each composition law follows from its action
on variables under one additional binder. -/

namespace Rowa.Core.Term

variable {n m k : Nat}

@[simp] theorem rename_id (t : Term n) : t.rename id = t := by
  have h (n) : Ren.lift (id : Ren n n) = id := by
    funext i
    cases i using Fin.cases <;> rfl
  induction t <;> simp_all [rename, replace]

@[simp] theorem subst_id (t : Term n) : t.subst var = t := by
  have h (n) : Subst.lift (var : Subst n n) = var := by
    funext i
    cases i using Fin.cases <;> rfl
  induction t <;> simp_all [subst, replace]

theorem rename_comp (t : Term n) (ρ : Ren n m) (τ : Ren m k) :
    (t.rename ρ).rename τ = t.rename (τ ∘ ρ) := by
  have h {n m k} (ρ : Ren n m) (τ : Ren m k) :
      τ.lift ∘ ρ.lift = Ren.lift (τ ∘ ρ) := by
    funext i
    cases i using Fin.cases <;> rfl
  induction t generalizing m k <;> simp_all [rename, replace]

theorem subst_rename (t : Term n) (ρ : Ren n m) (σ : Subst m k) :
    (t.rename ρ).subst σ = t.subst (σ ∘ ρ) := by
  have h {n m k} (ρ : Ren n m) (σ : Subst m k) :
      σ.lift ∘ ρ.lift = Subst.lift (σ ∘ ρ) := by
    funext i
    cases i using Fin.cases <;> rfl
  induction t generalizing m k <;> simp_all [rename, subst, replace]

theorem rename_weaken (t : Term n) (ρ : Ren n m) :
    t.weaken.rename ρ.lift = (t.rename ρ).weaken := by
  simp only [weaken, rename_comp]
  rfl

theorem rename_subst (t : Term n) (σ : Subst n m) (ρ : Ren m k) :
    (t.subst σ).rename ρ = t.subst (rename ρ ∘ σ) := by
  have h {n m k} (σ : Subst n m) (ρ : Ren m k) :
      rename ρ.lift ∘ σ.lift = Subst.lift (rename ρ ∘ σ) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact rename_weaken (σ i) ρ
  induction t generalizing m k <;> simp_all [rename, subst, replace]

theorem subst_weaken (t : Term n) (σ : Subst n m) :
    t.weaken.subst σ.lift = (t.subst σ).weaken := by
  simp only [weaken, subst_rename, rename_subst]
  rfl

theorem subst_comp (t : Term n) (σ : Subst n m) (τ : Subst m k) :
    (t.subst σ).subst τ = t.subst (subst τ ∘ σ) := by
  have h {n m k} (σ : Subst n m) (τ : Subst m k) :
      subst τ.lift ∘ σ.lift = Subst.lift (subst τ ∘ σ) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact subst_weaken (σ i) τ
  induction t generalizing m k <;> simp_all [subst, replace]

@[simp] theorem instantiate_weaken (t x : Term n) :
    t.weaken.instantiate x = t := by
  rw [instantiate, weaken, subst_rename]
  exact subst_id t

theorem rename_instantiate (b : Term (n + 1)) (x : Term n) (ρ : Ren n m) :
    (b.instantiate x).rename ρ = (b.rename ρ.lift).instantiate (x.rename ρ) := by
  rw [instantiate, instantiate, rename_subst, subst_rename]
  apply congrArg (fun σ => b.subst σ)
  funext i
  cases i using Fin.cases <;> rfl

theorem subst_instantiate (b : Term (n + 1)) (x : Term n) (σ : Subst n m) :
    (b.instantiate x).subst σ = (b.subst σ.lift).instantiate (x.subst σ) := by
  rw [instantiate, instantiate, subst_comp, subst_comp]
  apply congrArg (fun τ => b.subst τ)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (instantiate_weaken (σ i) (x.subst σ)).symm

end Rowa.Core.Term
