/-!
Relative monads in extension form. Objects are indices `i`, maps are functions
`J i → J j`. For syntax, indices are scope sizes and `J` is `Fin`.
-/

namespace Rowa

structure RelativeMonad {I : Type u} (J : I → Type v) (T : I → Type w) where
  unit : ∀ {i}, J i → T i
  extend : ∀ {i j}, (J i → T j) → T i → T j
  left : ∀ {i j} (f : J i → T j) x, extend f (unit x) = f x
  right : ∀ {i} (t : T i), extend unit t = t
  assoc : ∀ {i j k} (f : J i → T j) (g : J j → T k) t,
    extend g (extend f t) = extend (extend g ∘ f) t

namespace RelativeMonad

variable {I : Type u} {J : I → Type v} {T : I → Type w}
  (R : RelativeMonad J T) {i j k : I}

def map (f : J i → J j) : T i → T j :=
  R.extend (R.unit ∘ f)

@[simp] theorem map_id (t : T i) : R.map id t = t := R.right t

theorem map_comp (f : J i → J j) (g : J j → J k) (t : T i) :
    R.map g (R.map f t) = R.map (g ∘ f) t := by
  unfold map
  rw [R.assoc]
  exact congrArg (fun h => R.extend h t) (funext fun x => R.left _ (f x))

/-- An ordinary monad takes its leaves directly from the result type. -/
def ofMonad (M : Type v → Type w) [Monad M] [LawfulMonad M] : RelativeMonad id M where
  unit := pure
  extend f t := t >>= f
  left := fun f x => pure_bind x f
  right := bind_pure
  assoc := fun f g t => bind_assoc t f g

end RelativeMonad
end Rowa
