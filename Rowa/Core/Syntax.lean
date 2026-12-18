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

namespace Term

variable {n m : Nat}

/-- Renaming and substitution traverse exactly the same binding sites.
The image of a variable is either an index or a term. -/
private def replace {V : Nat → Type}
    (embed : ∀ {m}, V m → Term m) (zero : ∀ {m}, V (m + 1))
    (shift : ∀ {m}, V m → V (m + 1)) {n m : Nat}
    (σ : Fin n → V m) : Term n → Term m
  | .var i => embed (σ i)
  | .univ u => .univ u
  | .pi a b => .pi (replace embed zero shift σ a)
      (replace embed zero shift (Fin.cases zero (shift ∘ σ)) b)
  | .lam a t => .lam (replace embed zero shift σ a)
      (replace embed zero shift (Fin.cases zero (shift ∘ σ)) t)
  | .app f x => .app (replace embed zero shift σ f) (replace embed zero shift σ x)

def rename (ρ : Fin n → Fin m) : Term n → Term m :=
  replace (V := Fin) var 0 Fin.succ ρ

def weaken (t : Term n) : Term (n + 1) := t.rename Fin.succ

def subst (σ : Fin n → Term m) : Term n → Term m :=
  replace (V := Term) id (.var 0) weaken σ

def instantiate (body : Term (n + 1)) (arg : Term n) : Term n :=
  body.subst (Fin.cases arg var)

end Term
end Rowa.Core
