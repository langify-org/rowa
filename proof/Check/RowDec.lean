import Config

/-!
# Decidable Row and Type Relations (`Check/RowDec.lean`)

Executable equalities and the decision procedures `checkTyEquiv` (Leijen scoped row
permutation) and `checkRowSub` (effect sub-row inclusion), each with a soundness proof against
the relation of the calculus. Proved kernel: this module imports `Config` only.
-/

namespace Rowa.Check

open Rowa.Soundness

mutual
  def coreTyEq : CoreTy → CoreTy → Bool
    | .unit, .unit => true
    | .int, .int => true
    | .int64, .int64 => true
    | .float, .float => true
    | .bool, .bool => true
    | .str, .str => true
    | .bytes, .bytes => true
    | .tvar a₁, .tvar a₂ => a₁ == a₂
    | .region h₁, .region h₂ => h₁ == h₂
    | .nominal n₁, .nominal n₂ => n₁ == n₂
    | .pair a₁ b₁, .pair a₂ b₂ => coreTyEq a₁ a₂ && coreTyEq b₁ b₂
    | .arrow d₁ c₁ e₁, .arrow d₂ c₂ e₂ => coreTyEq d₁ d₂ && coreTyEq c₁ c₂ && rowCoreTyEq e₁ e₂
    | .record r₁, .record r₂ => rowCoreTyEq r₁ r₂
    | .variant r₁, .variant r₂ => rowCoreTyEq r₁ r₂
    | .array e₁, .array e₂ => coreTyEq e₁ e₂
    | .chanR e₁, .chanR e₂ => coreTyEq e₁ e₂
    | .chanW e₁, .chanW e₂ => coreTyEq e₁ e₂
    | .stCap h₁, .stCap h₂ => h₁ == h₂
    | .ref h₁ t₁, .ref h₂ t₂ => (h₁ == h₂) && coreTyEq t₁ t₂
    | .scope h₁, .scope h₂ => h₁ == h₂
    | .task h₁ t₁, .task h₂ t₂ => (h₁ == h₂) && coreTyEq t₁ t₂
    | .forallTy b₁, .forallTy b₂ => coreTyEq b₁ b₂
    | .forallRow b₁, .forallRow b₂ => coreTyEq b₁ b₂
    | _, _ => false

  def rowCoreTyEq : Row CoreTy → Row CoreTy → Bool
    | .empty, .empty => true
    | .var v₁, .var v₂ => v₁ == v₂
    | .extend l₁ p₁ t₁, .extend l₂ p₂ t₂ => (l₁ == l₂) && coreTyEq p₁ p₂ && rowCoreTyEq t₁ t₂
    | _, _ => false
end

mutual
  theorem coreTyEq_sound : ∀ {t₁ t₂ : CoreTy}, coreTyEq t₁ t₂ = true → t₁ = t₂
    | .unit, .unit, _ => rfl
    | .int, .int, _ => rfl
    | .int64, .int64, _ => rfl
    | .float, .float, _ => rfl
    | .bool, .bool, _ => rfl
    | .str, .str, _ => rfl
    | .bytes, .bytes, _ => rfl
    | .tvar a₁, .tvar a₂, h => by
        simp only [coreTyEq, beq_iff_eq] at h; rw [h]
    | .region h₁, .region h₂, h => by
        simp only [coreTyEq, beq_iff_eq] at h; rw [h]
    | .nominal n₁, .nominal n₂, h => by
        simp only [coreTyEq, beq_iff_eq] at h; rw [h]
    | .pair a₁ b₁, .pair a₂ b₂, h => by
        simp only [coreTyEq, Bool.and_eq_true] at h
        rw [coreTyEq_sound h.1, coreTyEq_sound h.2]
    | .arrow d₁ c₁ e₁, .arrow d₂ c₂ e₂, h => by
        simp only [coreTyEq, Bool.and_eq_true] at h
        rw [coreTyEq_sound h.1.1, coreTyEq_sound h.1.2, rowCoreTyEq_sound h.2]
    | .record r₁, .record r₂, h => by
        simp only [coreTyEq] at h
        rw [rowCoreTyEq_sound h]
    | .variant r₁, .variant r₂, h => by
        simp only [coreTyEq] at h
        rw [rowCoreTyEq_sound h]
    | .array e₁, .array e₂, h => by
        simp only [coreTyEq] at h
        rw [coreTyEq_sound h]
    | .chanR e₁, .chanR e₂, h => by
        simp only [coreTyEq] at h
        rw [coreTyEq_sound h]
    | .chanW e₁, .chanW e₂, h => by
        simp only [coreTyEq] at h
        rw [coreTyEq_sound h]
    | .stCap h₁, .stCap h₂, h => by
        simp only [coreTyEq, beq_iff_eq] at h; rw [h]
    | .ref h₁ t₁, .ref h₂ t₂, h => by
        simp only [coreTyEq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, coreTyEq_sound h.2]
    | .scope h₁, .scope h₂, h => by
        simp only [coreTyEq, beq_iff_eq] at h; rw [h]
    | .task h₁ t₁, .task h₂ t₂, h => by
        simp only [coreTyEq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, coreTyEq_sound h.2]
    | .forallTy b₁, .forallTy b₂, h => by
        simp only [coreTyEq] at h
        rw [coreTyEq_sound h]
    | .forallRow b₁, .forallRow b₂, h => by
        simp only [coreTyEq] at h
        rw [coreTyEq_sound h]

  theorem rowCoreTyEq_sound : ∀ {r₁ r₂ : Row CoreTy}, rowCoreTyEq r₁ r₂ = true → r₁ = r₂
    | .empty, .empty, _ => rfl
    | .var v₁, .var v₂, h => by
        simp only [rowCoreTyEq, beq_iff_eq] at h; rw [h]
    | .extend l₁ p₁ t₁, .extend l₂ p₂ t₂, h => by
        simp only [rowCoreTyEq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, coreTyEq_sound h.1.2, rowCoreTyEq_sound h.2]
end

mutual
  theorem coreTyEq_refl (t : CoreTy) : coreTyEq t t = true := by
    cases t with
    | pair a b => simp [coreTyEq, coreTyEq_refl a, coreTyEq_refl b]
    | arrow d c e => simp [coreTyEq, coreTyEq_refl d, coreTyEq_refl c, rowCoreTyEq_refl e]
    | record r | variant r => exact rowCoreTyEq_refl r
    | array a | chanR a | chanW a | ref _ a | task _ a | forallTy a | forallRow a =>
      simp [coreTyEq, coreTyEq_refl a]
    | _ => simp [coreTyEq]

  theorem rowCoreTyEq_refl (r : Row CoreTy) : rowCoreTyEq r r = true := by
    cases r with
    | empty | var _ => simp [rowCoreTyEq]
    | extend _ v tl => simp [rowCoreTyEq, coreTyEq_refl v, rowCoreTyEq_refl tl]
end

def lookupRowDec (l : String) : Row CoreTy → Option CoreTy
  | .empty => none
  | .var _ => none
  | .extend l' v tl => if l = l' then some v else lookupRowDec l tl

theorem lookupRowDec_sound {l : String} {r : Row CoreTy} {v : CoreTy}
    (h : lookupRowDec l r = some v) : LookupRow l r v := by
  induction r with
  | empty => cases h
  | var _ => cases h
  | extend l' v' tl ih =>
      simp only [lookupRowDec] at h
      by_cases hEq : l = l'
      · subst hEq
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        exact .here
      · simp only [hEq, ↓reduceIte] at h
        exact .there hEq (ih h)

/-- Decidable Leijen scoped row permutation checker (`RowEquiv`). -/
def checkRowEquiv : Row CoreTy → Row CoreTy → Bool
  | .empty, .empty => true
  | .var v₁, .var v₂ => v₁ == v₂
  | .extend l v tl, r₂ =>
      match deleteFirst l r₂ with
      | some (v₂, r₂') => coreTyEq v v₂ && checkRowEquiv tl r₂'
      | none => false
  | _, _ => false

theorem checkRowEquiv_sound {r₁ r₂ : Row CoreTy}
    (h : checkRowEquiv r₁ r₂ = true) : RowEquiv r₁ r₂ := by
  induction r₁ generalizing r₂ with
  | empty =>
      cases r₂ <;> try cases h
      exact .refl _
  | var v₁ =>
      cases r₂ <;> try cases h
      simp only [checkRowEquiv, beq_iff_eq] at h
      subst h
      exact .refl _
  | extend l v tl ih =>
      simp only [checkRowEquiv] at h
      cases hd : deleteFirst l r₂ with
      | none => simp [hd] at h
      | some pair =>
          rcases pair with ⟨v₂, r₂'⟩
          simp only [hd, Bool.and_eq_true] at h
          have hvEq : v = v₂ := coreTyEq_sound h.1
          subst hvEq
          have hRem : RemoveRow l r₂ v r₂' := RemoveRow.iff_deleteFirst.mpr hd
          exact .trans (.cong (ih h.2)) (.symm (RowEquiv.from_remove hRem))

/-- Removing the head from an equivalent row exposes exactly its payload,
    leaving equivalent tails. No permutation search or backtracking is needed. -/
theorem checkRowEquiv_iff {a b : Row CoreTy} : checkRowEquiv a b = true ↔ RowEquiv a b := by
  refine ⟨checkRowEquiv_sound, ?_⟩
  intro h
  induction a generalizing b with
  | empty =>
    have hb : b = .empty := (h.terminal_iff (fun _ _ _ => by intro e; cases e)).mp rfl
    rw [hb]; rfl
  | var v =>
    have hb : b = .var v := (h.terminal_iff (fun _ _ _ => by intro e; cases e)).mp rfl
    simp [hb, checkRowEquiv]
  | extend l v tl ih =>
    obtain ⟨rest, removed, equiv⟩ := h.remove RemoveRow.here
    simp [checkRowEquiv, RemoveRow.iff_deleteFirst.mp removed, coreTyEq_refl, ih equiv]

/-- Decidable type equivalence checker (`TyEquiv`) modulo Leijen scoped row permutations. -/
def checkTyEquiv : CoreTy → CoreTy → Bool
  | .unit, .unit => true
  | .int, .int => true
  | .int64, .int64 => true
  | .float, .float => true
  | .bool, .bool => true
  | .str, .str => true
  | .bytes, .bytes => true
  | .tvar a₁, .tvar a₂ => a₁ == a₂
  | .region h₁, .region h₂ => h₁ == h₂
  | .nominal n₁, .nominal n₂ => n₁ == n₂
  | .pair a₁ b₁, .pair a₂ b₂ => checkTyEquiv a₁ a₂ && checkTyEquiv b₁ b₂
  | .arrow d₁ c₁ e₁, .arrow d₂ c₂ e₂ => checkTyEquiv d₁ d₂ && checkTyEquiv c₁ c₂ && checkRowEquiv e₁ e₂
  | .record r₁, .record r₂ => checkRowEquiv r₁ r₂
  | .variant r₁, .variant r₂ => checkRowEquiv r₁ r₂
  | .array e₁, .array e₂ => checkTyEquiv e₁ e₂
  | .chanR e₁, .chanR e₂ => checkTyEquiv e₁ e₂
  | .chanW e₁, .chanW e₂ => checkTyEquiv e₁ e₂
  | .stCap h₁, .stCap h₂ => h₁ == h₂
  | .ref h₁ t₁, .ref h₂ t₂ => (h₁ == h₂) && checkTyEquiv t₁ t₂
  | .scope h₁, .scope h₂ => h₁ == h₂
  | .task h₁ t₁, .task h₂ t₂ => (h₁ == h₂) && checkTyEquiv t₁ t₂
  | .forallTy b₁, .forallTy b₂ => checkTyEquiv b₁ b₂
  | .forallRow b₁, .forallRow b₂ => checkTyEquiv b₁ b₂
  | _, _ => false

theorem checkTyEquiv_sound : ∀ {t₁ t₂ : CoreTy}, checkTyEquiv t₁ t₂ = true → TyEquiv t₁ t₂
  | .unit, .unit, _ => .refl _
  | .int, .int, _ => .refl _
  | .int64, .int64, _ => .refl _
  | .float, .float, _ => .refl _
  | .bool, .bool, _ => .refl _
  | .str, .str, _ => .refl _
  | .bytes, .bytes, _ => .refl _
  | .tvar a₁, .tvar a₂, h => by
      simp only [checkTyEquiv, beq_iff_eq] at h; subst h; exact .refl _
  | .region h₁, .region h₂, h => by
      simp only [checkTyEquiv, beq_iff_eq] at h; subst h; exact .refl _
  | .nominal n₁, .nominal n₂, h => by
      simp only [checkTyEquiv, beq_iff_eq] at h; subst h; exact .refl _
  | .pair a₁ b₁, .pair a₂ b₂, h => by
      simp only [checkTyEquiv, Bool.and_eq_true] at h
      exact .pair (checkTyEquiv_sound h.1) (checkTyEquiv_sound h.2)
  | .arrow d₁ c₁ e₁, .arrow d₂ c₂ e₂, h => by
      simp only [checkTyEquiv, Bool.and_eq_true] at h
      exact .arrow (checkTyEquiv_sound h.1.1) (checkTyEquiv_sound h.1.2) (checkRowEquiv_sound h.2)
  | .record r₁, .record r₂, h => by
      simp only [checkTyEquiv] at h
      exact .record (checkRowEquiv_sound h)
  | .variant r₁, .variant r₂, h => by
      simp only [checkTyEquiv] at h
      exact .variant (checkRowEquiv_sound h)
  | .array e₁, .array e₂, h => by
      simp only [checkTyEquiv] at h
      exact .array (checkTyEquiv_sound h)
  | .chanR e₁, .chanR e₂, h => by
      simp only [checkTyEquiv] at h
      exact .chanR (checkTyEquiv_sound h)
  | .chanW e₁, .chanW e₂, h => by
      simp only [checkTyEquiv] at h
      exact .chanW (checkTyEquiv_sound h)
  | .stCap h₁, .stCap h₂, h => by
      simp only [checkTyEquiv, beq_iff_eq] at h; subst h; exact .refl _
  | .ref h₁ t₁, .ref h₂ t₂, h => by
      simp only [checkTyEquiv, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1]
      exact .ref (checkTyEquiv_sound h.2)
  | .scope h₁, .scope h₂, h => by
      simp only [checkTyEquiv, beq_iff_eq] at h; subst h; exact .refl _
  | .task h₁ t₁, .task h₂ t₂, h => by
      simp only [checkTyEquiv, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1]
      exact .task (checkTyEquiv_sound h.2)
  | .forallTy b₁, .forallTy b₂, h => by
      simp only [checkTyEquiv] at h
      exact .forallTy (checkTyEquiv_sound h)
  | .forallRow b₁, .forallRow b₂, h => by
      simp only [checkTyEquiv] at h
      exact .forallRow (checkTyEquiv_sound h)

/-- User effect labels are matched as a multiset: each occurrence on the left consumes one on the
    right, because a duplicate is one more handler frame to cross (`mask`). The last alternative
    keeps `l` in `r₂` (`RowSub.drop_dup`) and applies to built-in region labels only. It can
    succeed where the deleting alternative fails only if `l` occurs again in `tl`, so it is tried
    only then: trying both unconditionally makes a failing check exponential in the number of
    labels. -/
def checkRowSub : Row CoreTy → Row CoreTy → Bool
  | .empty, _ => true
  | .var rv, r₂ => rowCoreTyEq (.var rv) r₂
  | .extend l v tl, r₂ =>
      rowCoreTyEq (.extend l v tl) r₂ ||
      (match deleteFirst l r₂ with
       | some (v₂, r₂') => coreTyEq v v₂ && checkRowSub tl r₂'
       | none => false) ||
      (!IsUserEff l && (lookupRowDec l tl).isSome &&
       (match lookupRowDec l r₂ with
        | some v₂ => coreTyEq v v₂ && checkRowSub tl r₂
        | none => false))

theorem checkRowSub_sound {r₁ r₂ : Row CoreTy} (h : checkRowSub r₁ r₂ = true) : RowSub r₁ r₂ := by
  induction r₁ generalizing r₂ with
  | empty => exact .empty r₂
  | var rv =>
      simp only [checkRowSub] at h
      rw [← rowCoreTyEq_sound h]
      exact .refl _
  | extend l v tl ih =>
      simp only [checkRowSub, Bool.or_eq_true] at h
      rcases h with (hEq | hDel) | hDup
      · rw [← rowCoreTyEq_sound hEq]
        exact .refl _
      · cases hd : deleteFirst l r₂ with
        | none => simp [hd] at hDel
        | some pair =>
            rcases pair with ⟨v₂, r₂'⟩
            simp only [hd, Bool.and_eq_true] at hDel
            have hvEq : v = v₂ := coreTyEq_sound hDel.1
            subst hvEq
            have hRem : RemoveRow l r₂ v r₂' := RemoveRow.iff_deleteFirst.mpr hd
            have hEquiv : RowEquiv (.extend l v r₂') r₂ := .symm (RowEquiv.from_remove hRem)
            exact .trans (.lift (ih hDel.2)) (.equiv hEquiv)
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDup
        have hnu : IsUserEff l = false := hDup.1.1
        replace hDup := hDup.2
        cases hlk : lookupRowDec l r₂ with
        | none => simp [hlk] at hDup
        | some v₂ =>
            simp only [hlk, Bool.and_eq_true] at hDup
            have hvEq : v = v₂ := coreTyEq_sound hDup.1
            subst hvEq
            exact .trans (.lift (ih hDup.2)) (.drop_dup hnu (lookupRowDec_sound hlk))

def checkFiberHandlerSafe (sig : EffSig) : Row CoreTy → Bool
  | .empty => true
  | .var _ => false
  | .extend l p tl =>
      IsUserEff l && ((sig l).mode == .oneShotTail) && coreTyEq p .unit && checkFiberHandlerSafe sig tl

theorem checkFiberHandlerSafe_sound {sig : EffSig} {r : Row CoreTy}
    (h : checkFiberHandlerSafe sig r = true) : FiberHandlerSafe sig r := by
  induction r with
  | empty => exact .empty
  | var _ => cases h
  | extend l p tl ih =>
      simp only [checkFiberHandlerSafe, Bool.and_eq_true, beq_iff_eq] at h
      have hp : p = .unit := coreTyEq_sound h.1.2
      subst hp
      exact .extend h.1.1.1 h.1.1.2 (ih h.2)

end Rowa.Check
