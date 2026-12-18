import Rowa.Row.Slot

/-!
An operation and its argument form a single request, with a response type of its own.
A computation is a well-founded tree whose branches are indexed by legal responses.
-/

namespace Rowa

structure Signature where
  Request : Type u
  Response : Request → Type v

/-- Package a family of parameterised operations as one signature. -/
abbrev Signature.ofOperations (Op : Type u) (Param : Op → Type v)
    (Result : (op : Op) → Param op → Type w) : Signature :=
  ⟨Σ op, Param op, fun ⟨op, p⟩ => Result op p⟩

/-- A clause may resume zero, one or many times, always with a response to this request. -/
def Signature.Clause (S : Signature) (B : Type w) :=
  (p : S.Request) → (S.Response p → B) → B

variable {Label : Type u}

inductive Computation (E : Row Label Signature) (A : Type v) where
  | pure (value : A)
  | call {S : Signature} (i : E.Slot S) (p : S.Request)
      (resume : S.Response p → Computation E A)

namespace Computation

variable {E : Row Label Signature} {A : Type v} {B : Type w}

def fold (ret : A → B) (ops : ∀ {S : Signature}, E.Slot S → S.Clause B) :
    Computation E A → B
  | .pure x => ret x
  | .call i p k => ops i p (fun x => fold ret ops (k x))

def run : Computation (Row.empty (Label := Label)) A → A :=
  fold id fun i => nomatch i.valid

variable [DecidableEq Label] (l : Label) (S : Signature)

/-- Skip the new handler, preserving the identity of every request in the outer row. -/
def mask : Computation E A → Computation (E.extend l S) A :=
  fold pure fun i => call (i.shift l S)

private def dispatch (op : S.Clause (Computation E B)) {T : Signature}
    (i : (E.extend l S).Slot T) : T.Clause (Computation E B) :=
  match i.split with
  | .here => op
  | .outer j => call j

/-- A deep handler interprets the innermost occurrence and forwards all other calls. -/
def handle (ret : A → Computation E B) (op : S.Clause (Computation E B)) :
    Computation (E.extend l S) A → Computation E B :=
  fold ret (dispatch l S op)

variable (ret : A → Computation E B) (op : S.Clause (Computation E B))

@[simp] theorem handle_pure (x : A) :
    handle l S ret op (.pure x) = ret x := rfl

theorem handle_here (p : S.Request) (k : S.Response p → Computation (E.extend l S) A) :
    handle l S ret op (.call (.here l S) p k) =
      op p (fun x => handle l S ret op (k x)) := by
  simp [handle, fold, dispatch]

theorem handle_shift {T : Signature} (i : E.Slot T) (p : T.Request)
    (k : T.Response p → Computation (E.extend l S) A) :
    handle l S ret op (.call (i.shift l S) p k) =
      .call i p (fun x => handle l S ret op (k x)) := by
  simp [handle, fold, dispatch]

/-- With an identity return clause, a masked computation passes through unchanged. -/
@[simp] theorem handle_mask (clause : S.Clause (Computation E A)) (c : Computation E A) :
    handle l S pure clause (mask l S c) = c := by
  induction c with
  | pure => rfl
  | call i p k ih =>
    change handle l S pure clause (.call (i.shift l S) p (fun x => mask l S (k x))) = _
    rw [handle_shift]
    simp [ih]

end Computation
end Rowa
