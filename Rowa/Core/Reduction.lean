import Rowa.Core.Syntax

/-! Weak-head β-reduction. A function is exposed before its argument is substituted.
Full reduction also enters arguments, annotations and bodies. -/

namespace Rowa.Core

inductive Step : Term n → Term n → Prop where
  | beta : Step (.app (.lam a body) x) (body.instantiate x)
  | app : Step f g → Step (.app f x) (.app g x)

/-- Compatible closure of a single β contraction. -/
inductive Beta : Term n → Term n → Prop where
  | beta : Beta (.app (.lam a body) x) (body.instantiate x)
  | fn : Beta f g → Beta (.app f x) (.app g x)
  | arg : Beta x y → Beta (.app f x) (.app f y)
  | piDom : Beta a a' → Beta (.pi a b) (.pi a' b)
  | piCod : Beta b b' → Beta (.pi a b) (.pi a b')
  | lamDom : Beta a a' → Beta (.lam a t) (.lam a' t)
  | lamBody : Beta t t' → Beta (.lam a t) (.lam a t')

theorem Step.full (h : Step t t') : Beta t t' := by
  induction h with
  | beta => exact .beta
  | app _ ih => exact .fn ih

/-- Zero or more steps. -/
inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl : Star R a a
  | tail : Star R a b → R b c → Star R a c

namespace Star
variable {α δ : Type} {R : α → α → Prop} {S : δ → δ → Prop} {a b c : α}

theorem single (h : R a b) : Star R a b := .tail .refl h

theorem trans (h : Star R a b) (k : Star R b c) : Star R a c := by
  induction k with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

theorem map (h : Star R a b) (f : α → δ) (step : ∀ {x y}, R x y → S (f x) (f y)) :
    Star S (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (step e)

theorem extend {T : α → α → Prop} (h : Star R a b)
    (step : ∀ {x y}, R x y → Star T x y) : Star T a b := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (step e)

end Star
end Rowa.Core
