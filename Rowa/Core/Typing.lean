import Rowa.Core.Syntax

/-!
A first syntax-directed fragment with a predicative universe hierarchy.
There is no conversion or cumulativity rule yet.
-/

namespace Rowa.Core

/-- A declaration can mention only the variables introduced before it. -/
inductive Context : Nat → Type where
  | empty : Context 0
  | extend (Γ : Context n) (domain : Term n) : Context (n + 1)

def Context.lookup {n : Nat} : Context n → Fin n → Term n
  | .empty => Fin.elim0
  | .extend Γ a => Fin.cases a.weaken (fun i => (Γ.lookup i).weaken)

mutual
  inductive Valid : {n : Nat} → Context n → Prop where
    | empty : Valid .empty
    | extend : HasType Γ a (.univ u) → Valid (.extend Γ a)

  inductive HasType : {n : Nat} → Context n → Term n → Term n → Prop where
    | var (i) : Valid Γ → HasType Γ (.var i) (Γ.lookup i)
    | univ (u) : Valid Γ → HasType Γ (.univ u) (.univ (u + 1))
    | pi : HasType Γ a (.univ u) → HasType (.extend Γ a) b (.univ v) →
        HasType Γ (.pi a b) (.univ (max u v))
    | lam : HasType Γ a (.univ u) → HasType (.extend Γ a) t b →
        HasType Γ (.lam a t) (.pi a b)
    | app : HasType Γ f (.pi a b) → HasType Γ x a →
        HasType Γ (.app f x) (b.instantiate x)
end

theorem HasType.valid (h : HasType Γ t a) : Valid Γ := by
  induction h using HasType.rec (motive_1 := fun Γ _ => Valid Γ) with
  | empty => exact .empty
  | extend ha _ => exact .extend ha
  | var _ _ ih | univ _ _ ih => exact ih
  | pi _ _ ih _ | lam _ _ ih _ | app _ _ ih _ => exact ih

/-- With no conversion rule the syntax determines an exact result type. -/
theorem HasType.unique (h : HasType Γ t a) (h' : HasType Γ t a') : a = a' := by
  induction h using HasType.rec (motive_1 := fun _ _ => True) with
  | empty | extend => trivial
  | var | univ => cases h'; rfl
  | pi _ _ iha ihb =>
    cases h' with
    | pi ha hb =>
      cases iha ha
      cases ihb hb
      rfl
  | lam _ _ _ iht =>
    cases h' with
    | lam _ ht => rw [iht ht]
  | app _ _ ihf _ =>
    cases h' with
    | app hf _ =>
      cases ihf hf
      rfl

/-- At every universe level, `λ A. λ x. x` inhabits `Π A : Type u, A → A`. -/
theorem identity_typed (u : Nat) :
    HasType .empty (.lam (.univ u) (.lam (.var 0) (.var 0)))
      (.pi (.univ u) (.pi (.var 0) (.var 1))) := by
  have h := HasType.univ u .empty
  have a := HasType.var 0 (.extend h)
  exact .lam h (.lam a (.var 0 (.extend a)))

end Rowa.Core
