import Rowa.Algebra.RelativeMonad
import Rowa.Core.Substitution
import Rowa.Effect.Free

/-! The same extension laws act on free variables and on returned values.
No translation between the two kinds of trees is assumed. -/

namespace Rowa

def Core.Term.relative : RelativeMonad Fin Core.Term where
  unit := var
  extend := subst
  left := fun _ _ => rfl
  right := subst_id
  assoc := fun f g t => subst_comp t f g

theorem Core.Term.map_eq_rename (ρ : Core.Ren n m) (t : Core.Term n) :
    relative.map ρ t = t.rename ρ := by
  change t.subst (var ∘ ρ) = _
  rw [← subst_rename, subst_id]

variable {Label : Type u} {E : Row Label Signature}

theorem Computation.map_eq (f : A → B) (t : Computation E A) :
    (RelativeMonad.ofMonad (Computation E)).map f t = f <$> t := rfl

end Rowa
