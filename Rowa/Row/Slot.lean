import Rowa.Row

/-!
A slot identifies an occurrence, even when two entries have the same label and value.
Depth counts only entries with the given label, so exchanging distinct labels is invisible.
-/

namespace Rowa.Row

variable {Label : Type u} {α : Type v}

/-- Evidence that a particular occurrence of `a` belongs to `r`. -/
structure Slot (r : Row Label α) (a : α) where
  label : Label
  depth : Nat
  valid : (r.stack label)[depth]? = some a

namespace Slot

variable {r : Row Label α} {a b : α} [DecidableEq Label] {l : Label}

def here (l : Label) (a : α) : Slot (extend l a r) a :=
  ⟨l, 0, by simp⟩

/-- Crossing a new scope adds one level exactly at its label. -/
def shift (l : Label) (a : α) (i : Slot r b) : Slot (extend l a r) b :=
  ⟨i.label, if i.label = l then i.depth + 1 else i.depth, by
    by_cases e : i.label = l <;> simpa [e] using i.valid⟩

/-- A hit identifies the payload. A miss retains its slot in the outer row. -/
inductive View (r : Row Label α) (a : α) : α → Type (max u v) where
  | here : View r a a
  | outer {b : α} : Slot r b → View r a b

def split (i : Slot (extend l a r) b) : View r a b :=
  if e : i.label = l then
    match h : i.depth with
    | 0 =>
      have eq : a = b := by simpa [e, h] using i.valid
      eq ▸ View.here
    | d + 1 => .outer ⟨l, d, by simpa [e, h] using i.valid⟩
  else
    .outer ⟨i.label, i.depth, by simpa [e] using i.valid⟩

@[simp] theorem split_here :
    (here (r := r) l a).split = .here := by
  simp [here, split]

@[simp] theorem split_shift (i : Slot r b) :
    (i.shift l a).split = .outer i := by
  by_cases e : i.label = l
  · subst l
    simp [shift]
    simp [split]
  · simp [split, shift, e]

end Slot
end Rowa.Row
