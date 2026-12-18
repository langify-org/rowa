import Rowa.Effect

/-!
For a fixed row, a computation is a tree of requests with no equations on operations.
Its fold determines both sequencing and the unique extension of a request interpreter.
-/

namespace Rowa.Computation

universe l p r u v w

variable {Label : Type l} {E : Row Label Signature.{p, r}}

/-- The equations on leaves and calls completely determine a fold. -/
theorem fold_unique {A : Type u} {B : Type v}
    (ret : A → B) (ops : ∀ {S : Signature}, E.Slot S → S.Clause B)
    (f : Computation E A → B)
    (leaf : ∀ x, f (.pure x) = ret x)
    (node : ∀ {S : Signature} (i : E.Slot S) p k,
      f (.call i p k) = ops i p (fun x => f (k x))) :
    f = fold ret ops := by
  funext c
  induction c with
  | pure x => exact leaf x
  | call i p k ih => exact (node i p k).trans (congrArg (ops i p) (funext ih))

instance : Monad (Computation E) where
  pure := pure
  bind c f := fold f (fun i => call i) c

/-- Folding after substitution needs no intermediate tree. -/
theorem fold_bind {A B : Type u} {C : Type w}
    (ret : B → C) (ops : ∀ {S : Signature}, E.Slot S → S.Clause C)
    (c : Computation E A) (f : A → Computation E B) :
    fold ret ops (c >>= f) = fold (fun x => fold ret ops (f x)) ops c := by
  exact congrFun (fold_unique _ ops (fun t => fold ret ops (t >>= f))
    (fun _ => rfl) (fun _ _ _ => rfl)) c

private theorem right_unit {A : Type u} (c : Computation E A) : c >>= pure = c := by
  exact congrFun (fold_unique pure (fun i => call i) id
    (fun _ => rfl) (fun _ _ _ => rfl)).symm c

instance : LawfulMonad (Computation E) := LawfulMonad.mk' _
  (id_map := fun c => right_unit c)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun c f g => fold_bind g (fun i => call i) c f)

variable {A B : Type r} {S : Signature.{p, r}}

/-- The generator for a single request at a specific scope depth. -/
def request (i : E.Slot S) (p : S.Request) : Computation E (S.Response p) :=
  .call i p pure

theorem request_bind (i : E.Slot S) (p : S.Request) (k : S.Response p → Computation E A) :
    request i p >>= k = call i p k := rfl

variable {M : Type r → Type w} [Monad M]
  (send : ∀ {S : Signature}, E.Slot S → (p : S.Request) → M (S.Response p))

/-- Extend an interpretation of requests to arbitrary computations. -/
def interpret : Computation E A → M A :=
  fold Pure.pure (fun i p k => send i p >>= k)

@[simp] theorem interpret_pure (x : A) :
    interpret send (.pure x) = Pure.pure x := rfl

@[simp] theorem interpret_request [LawfulMonad M] (i : E.Slot S) (p : S.Request) :
    interpret send (request i p) = send i p := by
  exact bind_pure (send i p)

theorem interpret_bind [LawfulMonad M] (c : Computation E A) (f : A → Computation E B) :
    interpret send (c >>= f) = (interpret send c >>= fun x => interpret send (f x)) := by
  induction c with
  | pure x => exact (pure_bind x (fun y => interpret send (f y))).symm
  | call i p k ih =>
    change (send i p >>= fun x => interpret send (k x >>= f)) =
      ((send i p >>= fun x => interpret send (k x)) >>= _)
    rw [bind_assoc]
    exact congrArg (fun g => send i p >>= g) (funext ih)

/-- Any monad morphism agreeing on individual requests agrees on every tree. -/
theorem interpret_unique (φ : ∀ {X : Type r}, Computation E X → M X)
    (unit : ∀ {X : Type r} (x : X), φ (.pure x) = Pure.pure x)
    (seq : ∀ {X Y : Type r} (c : Computation E X) (f : X → Computation E Y),
      φ (c >>= f) = (φ c >>= fun x => φ (f x)))
    (gen : ∀ {T : Signature} (i : E.Slot T) p, φ (request i p) = send i p) :
    @φ A = interpret send := by
  apply fold_unique
  · exact unit
  · intro T i p k
    rw [← request_bind, seq, gen]

end Rowa.Computation
