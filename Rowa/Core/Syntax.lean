/-!
Types and terms share a syntax. `Term n` may refer to the `n` surrounding binders,
with index zero denoting the nearest one. Only the body sees the new binder.
-/

namespace Rowa.Core

inductive Term : Nat → Type where
  | var (index : Fin n) : Term n
  | univ (level : Nat) : Term n
  | pi (domain : Term n) (codomain : Term (n + 1)) : Term n
  | lam (domain : Term n) (body : Term (n + 1)) : Term n
  | app (fn arg : Term n) : Term n

abbrev Ren (n m : Nat) := Fin n → Fin m
abbrev Subst (n m : Nat) := Fin n → Term m

variable {n m : Nat}

/-- Crossing a binder fixes its new variable and shifts the others. -/
def Ren.lift (ρ : Ren n m) : Ren (n + 1) (m + 1) :=
  Fin.cases 0 (Fin.succ ∘ ρ)

/-- Renaming and substitution traverse the same binding sites. -/
def Term.replace {V : Nat → Type} (embed : ∀ {m}, V m → Term m)
    (lift : ∀ {n m}, (Fin n → V m) → Fin (n + 1) → V (m + 1))
    {n m : Nat} (σ : Fin n → V m) : Term n → Term m
  | .var i => embed (σ i)
  | .univ u => .univ u
  | .pi a b => .pi (replace embed lift σ a) (replace embed lift (lift σ) b)
  | .lam a t => .lam (replace embed lift σ a) (replace embed lift (lift σ) t)
  | .app f x => .app (replace embed lift σ f) (replace embed lift σ x)

def Term.rename (ρ : Ren n m) : Term n → Term m :=
  replace (V := Fin) var Ren.lift ρ

def Term.weaken (t : Term n) : Term (n + 1) := t.rename Fin.succ

def Subst.lift (σ : Subst n m) : Subst (n + 1) (m + 1) :=
  Fin.cases (.var 0) (Term.weaken ∘ σ)

def Term.subst (σ : Subst n m) : Term n → Term m :=
  replace (V := Term) id Subst.lift σ

def Subst.single (arg : Term n) : Subst (n + 1) n :=
  Fin.cases arg Term.var

def Term.instantiate (body : Term (n + 1)) (arg : Term n) : Term n :=
  body.subst (Subst.single arg)

end Rowa.Core
