import Rowa.Core.Conversion

/-!
Syntax-directed rules plus conversion to a well-formed β-equivalent type.
Universe levels remain non-cumulative.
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
    | conv : HasType Γ t a → Conv a b → HasType Γ b (.univ u) → HasType Γ t b
end

theorem HasType.valid (h : HasType Γ t a) : Valid Γ := by
  induction h using HasType.rec (motive_1 := fun Γ _ => Valid Γ) with
  | empty => exact .empty
  | extend ha _ => exact .extend ha
  | var _ _ ih | univ _ _ ih => exact ih
  | pi _ _ ih _ | lam _ _ ih _ | app _ _ ih _ => exact ih
  | conv _ _ _ ih _ => exact ih

/-- At every universe level, `λ A. λ x. x` inhabits `Π A : Type u, A → A`. -/
theorem identity_typed (u : Nat) :
    HasType .empty (.lam (.univ u) (.lam (.var 0) (.var 0)))
      (.pi (.univ u) (.pi (.var 0) (.var 1))) := by
  have h := HasType.univ u .empty
  have a := HasType.var 0 (.extend h)
  exact .lam h (.lam a (.var 0 (.extend a)))

/-- Inversion retains the result type chosen before any final conversions. -/
def Generation {n : Nat} (Γ : Context n) (t a : Term n) : Prop :=
  match t with
  | .var i => Conv (Γ.lookup i) a
  | .univ u => Conv (.univ (u + 1)) a
  | .pi d b => ∃ u v, HasType Γ d (.univ u) ∧ HasType (.extend Γ d) b (.univ v) ∧
      Conv (.univ (max u v)) a
  | .lam d t => ∃ u b, HasType Γ d (.univ u) ∧ HasType (.extend Γ d) t b ∧ Conv (.pi d b) a
  | .app f x => ∃ d b, HasType Γ f (.pi d b) ∧ HasType Γ x d ∧ Conv (b.instantiate x) a

theorem HasType.generation (h : HasType Γ t a) : Generation Γ t a := by
  induction h using HasType.rec (motive_1 := fun _ _ => True) with
  | empty | extend => trivial
  | var | univ => exact Conv.refl
  | pi hd hb _ _ => exact ⟨_, _, hd, hb, .refl⟩
  | lam hd ht _ _ => exact ⟨_, _, hd, ht, .refl⟩
  | app hf hx _ _ => exact ⟨_, _, hf, hx, .refl⟩
  | @conv _ _ t _ _ _ _ e _ ih _ =>
    cases t <;> simp only [Generation] at ih ⊢
    · exact ih.trans e
    · exact ih.trans e
    all_goals
      obtain ⟨_, _, h, k, p⟩ := ih
      exact ⟨_, _, h, k, p.trans e⟩

/-- Types are unique up to conversion. -/
theorem HasType.unique {n} {Γ : Context n} {t a a' : Term n}
    (h : HasType Γ t a) (h' : HasType Γ t a') : Conv a a' := by
  induction t with
  | var | univ => exact Conv.trans (Conv.symm h.generation) h'.generation
  | pi _ _ ihd ihb =>
    obtain ⟨_, _, d, b, e⟩ := h.generation
    obtain ⟨_, _, d', b', e'⟩ := h'.generation
    cases (ihd d d').univ_inj
    cases (ihb b b').univ_inj
    exact e.symm.trans e'
  | lam _ _ _ iht =>
    obtain ⟨_, _, _, t, e⟩ := h.generation
    obtain ⟨_, _, _, t', e'⟩ := h'.generation
    exact e.symm.trans ((Conv.pi .refl (iht t t')).trans e')
  | app _ _ ihf _ =>
    obtain ⟨_, _, f, _, e⟩ := h.generation
    obtain ⟨_, _, f', _, e'⟩ := h'.generation
    exact e.symm.trans (((ihf f f').pi_inj.2.instantiate .refl).trans e')

end Rowa.Core
