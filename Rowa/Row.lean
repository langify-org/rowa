/-!
A closed scoped row is a finitely supported family of stacks.
The head is visible. The tail remembers shadowed entries.
-/

namespace Rowa

@[ext] structure Row (Label : Type u) (α : Type v) where
  stack : Label → List α
  finite : ∃ labels : List Label, ∀ l ∉ labels, stack l = []

namespace Row

variable {Label : Type u} {α : Type v} {r : Row Label α}

def empty : Row Label α where
  stack _ := []
  finite := ⟨[], by simp⟩

@[simp] theorem stack_empty (l : Label) : (empty : Row Label α).stack l = [] := rfl

variable [DecidableEq Label]

def extend (l : Label) (a : α) (r : Row Label α) : Row Label α where
  stack k := if k = l then a :: r.stack k else r.stack k
  finite := by
    obtain ⟨labels, h⟩ := r.finite
    refine ⟨l :: labels, fun k hk => ?_⟩
    simp only [List.mem_cons, not_or] at hk
    simp [hk.1, h k hk.2]

@[simp] theorem stack_extend (l : Label) (a : α) :
    (extend l a r).stack l = a :: r.stack l := by
  simp [extend]

@[simp] theorem stack_extend_of_ne {k l : Label} (h : k ≠ l) (a : α) :
    (extend l a r).stack k = r.stack k := by
  simp [extend, h]

/-- Exactly when two adjacent extensions can trade places. -/
theorem extend_comm_iff {l k : Label} {a b : α} :
    extend l a (extend k b r) = extend k b (extend l a r) ↔ l ≠ k ∨ a = b := by
  by_cases h : l = k
  · subst k
    simp
    constructor
    · intro e
      simpa using congrArg (fun t => (t.stack l).head?) e
    · rintro rfl
      rfl
  · simp [h]
    ext i
    by_cases hi : i = l
    · subst i
      simp [extend, h]
    · simp [extend, hi]

end Row
end Rowa
