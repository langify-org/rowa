import Rowa.Core.Reduction
import Rowa.Core.Substitution

/-! Parallel β-reduction and complete development on open terms. A single
parallel step may contract any subset of the redexes of its source. -/

namespace Rowa.Core

inductive Parallel : Term n → Term n → Prop where
  | var : Parallel (.var i) (.var i)
  | univ : Parallel (.univ u) (.univ u)
  | pi : Parallel a a' → Parallel b b' → Parallel (.pi a b) (.pi a' b')
  | lam : Parallel a a' → Parallel t t' → Parallel (.lam a t) (.lam a' t')
  | app : Parallel f f' → Parallel x x' → Parallel (.app f x) (.app f' x')
  | beta : Parallel t t' → Parallel x x' →
      Parallel (.app (.lam a t) x) (t'.instantiate x')

namespace Parallel

variable {n m : Nat} {t t' : Term n}

theorem refl (t : Term n) : Parallel t t := by
  induction t <;> constructor <;> assumption

theorem rename (h : Parallel t t') (ρ : Ren n m) :
    Parallel (t.rename ρ) (t'.rename ρ) := by
  induction h generalizing m with
  | var => exact .var
  | univ => exact .univ
  | pi _ _ ha hb => exact .pi (ha ρ) (hb ρ.lift)
  | lam _ _ ha ht => exact .lam (ha ρ) (ht ρ.lift)
  | app _ _ hf hx => exact .app (hf ρ) (hx ρ)
  | beta _ _ ht hx =>
    rw [Term.rename_instantiate]
    exact .beta (ht ρ.lift) (hx ρ)

theorem subst (h : Parallel t t') {σ τ : Subst n m}
    (s : ∀ i, Parallel (σ i) (τ i)) : Parallel (t.subst σ) (t'.subst τ) := by
  have lift {n m} {σ τ : Subst n m} (s : ∀ i, Parallel (σ i) (τ i)) :
      ∀ i, Parallel (σ.lift i) (τ.lift i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact .var
    | succ i => exact (s i).rename Fin.succ
  induction h generalizing m with
  | var => exact s _
  | univ => exact .univ
  | pi _ _ ha hb => exact .pi (ha s) (hb (lift s))
  | lam _ _ ha ht => exact .lam (ha s) (ht (lift s))
  | app _ _ hf hx => exact .app (hf s) (hx s)
  | beta _ _ ht hx =>
    rw [Term.subst_instantiate]
    exact .beta (ht (lift s)) (hx s)

theorem instantiate {b b' : Term (n+1)} (h : Parallel b b') (hx : Parallel t t') :
    Parallel (b.instantiate t) (b'.instantiate t') := by
  apply h.subst
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ => exact .var

theorem of_beta (h : Beta t t') : Parallel t t' := by
  induction h with
  | beta => exact .beta (refl _) (refl _)
  | fn _ ih => exact .app ih (refl _)
  | arg _ ih => exact .app (refl _) ih
  | piDom _ ih => exact .pi ih (refl _)
  | piCod _ ih => exact .pi (refl _) ih
  | lamDom _ ih => exact .lam ih (refl _)
  | lamBody _ ih => exact .lam (refl _) ih

theorem sequential (h : Parallel t t') : Star Beta t t' := by
  induction h with
  | var | univ => exact .refl
  | pi _ _ ha hb =>
    exact (ha.map (fun a => Term.pi a _) Beta.piDom).trans (hb.map (Term.pi _) Beta.piCod)
  | lam _ _ ha ht =>
    exact (ha.map (fun a => Term.lam a _) Beta.lamDom).trans (ht.map (Term.lam _) Beta.lamBody)
  | app _ _ hf hx =>
    exact (hf.map (fun f => Term.app f _) Beta.fn).trans (hx.map (Term.app _) Beta.arg)
  | beta _ _ ht hx =>
    exact .tail ((ht.map (fun t => Term.app (Term.lam _ t) _) (fun e => Beta.fn (Beta.lamBody e))).trans
      (hx.map (Term.app _) Beta.arg)) .beta

end Parallel

/-- Contract exactly the redexes already present, leaving newly exposed ones alone. -/
def Term.develop {n : Nat} : Term n → Term n
  | .var i => .var i
  | .univ u => .univ u
  | .pi a b => .pi a.develop b.develop
  | .lam a t => .lam a.develop t.develop
  | .app (.lam _ t) x => t.develop.instantiate x.develop
  | .app f x => .app f.develop x.develop

theorem Parallel.triangle (h : Parallel t t') : Parallel t' t.develop := by
  induction h with
  | var => exact .var
  | univ => exact .univ
  | pi _ _ ha hb => exact .pi ha hb
  | lam _ _ ha ht => exact .lam ha ht
  | beta _ _ ht hx => exact ht.instantiate hx
  | @app n f f' x x' hf _ ihf ihx =>
    cases f with
    | lam =>
      cases hf
      cases ihf with
      | lam _ h => exact .beta h ihx
    | _ => exact .app ihf ihx

theorem Parallel.diamond (h : Parallel t a) (k : Parallel t b) :
    ∃ c, Parallel a c ∧ Parallel b c :=
  ⟨t.develop, h.triangle, k.triangle⟩

end Rowa.Core
