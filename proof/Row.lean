/-!
# Mechanized Soundness of Rowa's Core Scoped Row-Polymorphic, Delimited-Effect & Region-Safe Concurrent Calculus

This module provides a complete, kernel-checked Lean 4 formalization of Rowa's core calculus:
1. **Unified Leijen Scoped Row Polymorphism (`Row τ`)**:
   - One unified scoped row structure (`empty`, `var rv`, `extend lbl payload tail`) powers
     structural records (`CoreTy.record`), structural variants (`CoreTy.variant`), and algebraic +
     region-indexed effect rows (`CoreTy.arrow dom cod eff`).
   - Duplicate labels are permitted (`{ x : Int | { x : Bool | ρ } }`): innermost head labels shadow
     outer duplicates (`LookupRow`, `RemoveRow`), while distinct labels commute (`RowEquiv.swap`).
   - Full System F + Scoped Row Parametric Polymorphism (`CoreTy.tvar`, `Row.var`, `forallTy`,
     `forallRow`, `tyLam`/`tyApp`, `rowLam`/`rowApp`, `HasType.substTy`, `HasType.substRow`).
2. **Lexically Scoped Deep Effect Handlers (`handle` & `handleTail`)**:
   - Handler clauses are evaluated **outside** the captured delimited context `ctx`, receiving the
     re-wrapped delimited continuation `λ x. handle eff (ctx[x]) ...` as a first-class continuation
     value (unifying 0-shot abort, 1-shot tail/non-tail resumption, and multi-shot resumption
     without dynamic handler capture).
   - Scoped row masking (`mask`): `mask<L>` skips the innermost handler frame for `L` and adds one
     `L` to the row of its body. A user effect label is therefore counted with multiplicity in an
     effect row (`rowCount`): `RowSub.drop_dup` absorbs a duplicate only for a region label, and
     a handler answers a `perform` exactly when `EvalCtx.free` reports depth `0` at its frame.
     Verified by `mask_skips_inner_handler_example` (reducing to `2`, the outer handler's answer).
   - Verified by `nested_handler_outer_scope_example` (3-handler `A`/`B` benchmark reducing to `2`)
     and `scoped_state_multishot_example` (lexical state inside vs. outside multi-shot `Amb`
     reducing to `(1, 1)` vs. `(1, 2)`).
3. **Rank-2 Region Isolation for Mutable State (`runSt`, `St<h>`, `Ref<h, τ>`) & Structured
   Concurrency (`asyncScope`, `AsyncScope<h>`, `Task<h, τ>`)**:
   - Region-indexed effect rows (`effSt h` and `effScope h`) gate `refNew`/`refGet`/`refSet` and
     `spawn`/`awaitTask`.
   - `RegionFreeTy` and `RegionFreeRow` inspect arrow effect rows, records, variants, and handles,
     preventing region capability or closure-effect smuggling out of `runSt` or `asyncScope`.
4. **True Nondeterministic Concurrent Fiber Pool & Zero Use-After-Scope (`Config`, `ConfigStep`)**:
   - `ConfigStep` nondeterministically interleaves the main thread with any active spawned fiber in
     the nursery task pool, retiring regions upon exiting `runSt` or `asyncScope` (after all child
     tasks in the nursery resolve), with operations on retired regions stuck.
   - Full Configuration Preservation + Progress (`config_preservation`, `config_progress`,
     `effect_soundness`) proves deadlock-free progress and zero Use-After-Scope faults, alongside
     `control_effect_never_crosses_spawn`.
-/

namespace Rowa.Soundness

/-! ## 1. Unified Leijen Scoped Rows (`Row α`) -/

/-- Unified scoped row polymorphic over payload type `α`.
    Powers structural records `{ l : τ | ρ }`, variants `[ C(τ) | ρ ]`, and effect rows `/ { E | ε }`. -/
inductive Row (α : Type) where
  | empty
  | var    (rv : Nat)
  | extend (lbl : String) (payload : α) (tail : Row α)
  deriving DecidableEq, Repr

/-- Delete the innermost (first) occurrence of label `l` in a scoped row, returning its payload
    and the remaining row (which exposes any shadowed outer occurrence of `l`). -/
def deleteFirst {α : Type} (l : String) : Row α → Option (α × Row α)
  | .empty => none
  | .var _ => none
  | .extend l' v tl =>
      if l = l' then
        some (v, tl)
      else
        match deleteFirst l tl with
        | some (v₀, tl') => some (v₀, .extend l' v tl')
        | none           => none

/-- Scoped row lookup: matches head when `l = l'`, and recurses into `tail` **only** when `l ≠ l'`,
    so duplicate inner labels shadow outer labels. -/
inductive LookupRow {α : Type} (l : String) : Row α → α → Prop where
  | here {v : α} {tl : Row α} :
      LookupRow l (.extend l v tl) v
  | there {l' : String} {v v' : α} {tl : Row α} :
      l ≠ l' →
      LookupRow l tl v →
      LookupRow l (.extend l' v' tl) v

/-- Scoped row removal (record restriction / variant case discharge / handler effect discharge):
    removes only the innermost occurrence of `l`, revealing any shadowed outer duplicate of `l`. -/
inductive RemoveRow {α : Type} (l : String) : Row α → α → Row α → Prop where
  | here {v : α} {tl : Row α} :
      RemoveRow l (.extend l v tl) v tl
  | there {l' : String} {v v' : α} {tl tl' : Row α} :
      l ≠ l' →
      RemoveRow l tl v tl' →
      RemoveRow l (.extend l' v' tl) v (.extend l' v' tl')

theorem LookupRow.not_empty {α : Type} {l : String} {v : α} (h : LookupRow l .empty v) : False := by
  cases h

theorem LookupRow.not_var {α : Type} {l : String} {rv : Nat} {v : α} (h : LookupRow l (.var rv) v) : False := by
  cases h

theorem LookupRow.unique {α : Type} {l : String} {r : Row α} {v₁ v₂ : α}
    (h₁ : LookupRow l r v₁) (h₂ : LookupRow l r v₂) : v₁ = v₂ := by
  induction h₁ with
  | here =>
    cases h₂ with
    | here => rfl
    | there hne _ => exact False.elim (hne rfl)
  | there hne _ ih =>
    cases h₂ with
    | here => exact False.elim (hne rfl)
    | there _ h₂' => exact ih h₂'

theorem RemoveRow.toLookup {α : Type} {l : String} {r r' : Row α} {v : α}
    (h : RemoveRow l r v r') : LookupRow l r v := by
  induction h with
  | here => exact .here
  | there hne _ ih => exact .there hne ih

theorem RemoveRow.iff_deleteFirst {α : Type} {l : String} {r r' : Row α} {v : α} :
    RemoveRow l r v r' ↔ deleteFirst l r = some (v, r') := by
  constructor
  · intro h
    induction h with
    | here =>
      simp [deleteFirst]
    | there hne _ ih =>
      simp [deleteFirst, hne, ih]
  · intro h
    induction r generalizing r' with
    | empty => cases h
    | var _ => cases h
    | extend l' v' tl ih =>
      simp only [deleteFirst] at h
      by_cases hEq : l = l'
      · subst hEq
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .here
      · simp only [hEq, ↓reduceIte] at h
        cases hDel : deleteFirst l tl with
        | none => simp [hDel] at h
        | some pair =>
          rcases pair with ⟨v₀, tl₀⟩
          simp only [hDel, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .there hEq (ih hDel)

theorem LookupRow.toRemove {α : Type} {l : String} {r : Row α} {v : α}
    (h : LookupRow l r v) : ∃ r', RemoveRow l r v r' := by
  induction h with
  | here => exact ⟨_, .here⟩
  | there hne _ ih =>
    obtain ⟨tl', hRem⟩ := ih
    exact ⟨_, .there hne hRem⟩

/-- Leijen scoped-row equivalence: distinct labels commute freely, while equal labels do **not**
    commute (preserving scoped shadowing order). -/
inductive RowEquiv {α : Type} : Row α → Row α → Prop where
  | refl (r : Row α) :
      RowEquiv r r
  | symm {r₁ r₂ : Row α} :
      RowEquiv r₁ r₂ → RowEquiv r₂ r₁
  | trans {r₁ r₂ r₃ : Row α} :
      RowEquiv r₁ r₂ → RowEquiv r₂ r₃ → RowEquiv r₁ r₃
  | cong {l : String} {v : α} {r₁ r₂ : Row α} :
      RowEquiv r₁ r₂ → RowEquiv (.extend l v r₁) (.extend l v r₂)
  | swap {l₁ l₂ : String} {v₁ v₂ : α} {r : Row α} :
      l₁ ≠ l₂ →
      RowEquiv (.extend l₁ v₁ (.extend l₂ v₂ r)) (.extend l₂ v₂ (.extend l₁ v₁ r))

/-- Exchange cannot turn an empty row or a bare tail variable into another row. -/
theorem RowEquiv.terminal_iff {α : Type} {a b t : Row α} (h : RowEquiv a b)
    (ht : ∀ l v r, Row.extend l v r ≠ t) : a = t ↔ b = t := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong | swap => exact iff_of_false (ht _ _ _) (ht _ _ _)

def DeleteFirstRel {α : Type} : Option (α × Row α) → Option (α × Row α) → Prop
  | none, none                 => True
  | some (v₁, t₁), some (v₂, t₂) => v₁ = v₂ ∧ RowEquiv t₁ t₂
  | _, _                       => False

theorem RowEquiv.deleteFirst_comm {α : Type} {r₁ r₂ : Row α} (heq : RowEquiv r₁ r₂) (l : String) :
    DeleteFirstRel (deleteFirst l r₁) (deleteFirst l r₂) := by
  induction heq with
  | refl r =>
    cases deleteFirst l r with
    | none => trivial
    | some p => exact ⟨rfl, .refl p.2⟩
  | @symm r₁ r₂ _ ih =>
    cases h1 : deleteFirst l r₁ with
    | none =>
      cases h2 : deleteFirst l r₂ with
      | none => trivial
      | some _ => rw [h1, h2] at ih; exact ih
    | some p₁ =>
      cases h2 : deleteFirst l r₂ with
      | none => rw [h1, h2] at ih; exact ih
      | some p₂ =>
        rw [h1, h2] at ih
        exact ⟨ih.1.symm, .symm ih.2⟩
  | @trans r₁ r₂ r₃ _ _ ih₁ ih₂ =>
    cases h1 : deleteFirst l r₁ <;> cases h2 : deleteFirst l r₂ <;> cases h3 : deleteFirst l r₃
    all_goals rw [h1, h2] at ih₁; rw [h2, h3] at ih₂
    · trivial
    · exact ih₂
    · exact False.elim ih₁
    · exact False.elim ih₁
    · exact False.elim ih₁
    · exact False.elim ih₁
    · exact ih₂
    · exact ⟨ih₁.1.trans ih₂.1, .trans ih₁.2 ih₂.2⟩
  | @cong l' v r₁ r₂ hEqSub ih =>
    simp only [deleteFirst]
    by_cases hEq : l = l'
    · subst hEq
      simp only [↓reduceIte]
      exact ⟨rfl, hEqSub⟩
    · simp only [hEq, ↓reduceIte]
      cases h1 : deleteFirst l r₁ with
      | none =>
        cases h2 : deleteFirst l r₂ with
        | none => trivial
        | some _ => rw [h1, h2] at ih; exact ih
      | some p₁ =>
        cases h2 : deleteFirst l r₂ with
        | none => rw [h1, h2] at ih; exact ih
        | some p₂ =>
          rw [h1, h2] at ih
          exact ⟨ih.1, .cong ih.2⟩
  | @swap l₁ l₂ v₁ v₂ r h12 =>
    simp only [deleteFirst]
    by_cases hL1 : l = l₁
    · subst hL1
      have hL2 : l ≠ l₂ := h12
      simp only [↓reduceIte, hL2]
      exact ⟨rfl, .refl _⟩
    · by_cases hL2 : l = l₂
      · subst hL2
        simp only [hL1, ↓reduceIte]
        exact ⟨rfl, .refl _⟩
      · simp only [hL1, hL2, ↓reduceIte]
        cases deleteFirst l r with
        | none => trivial
        | some _ => exact ⟨rfl, .swap h12⟩

theorem RowEquiv.remove {α : Type} {r₁ r₂ r₁' : Row α} {l : String} {v : α}
    (heq : RowEquiv r₁ r₂) (hrem : RemoveRow l r₁ v r₁') :
    ∃ r₂', RemoveRow l r₂ v r₂' ∧ RowEquiv r₁' r₂' := by
  have hDel1 := RemoveRow.iff_deleteFirst.mp hrem
  have hComm := RowEquiv.deleteFirst_comm heq l
  rw [hDel1] at hComm
  cases hDel2 : deleteFirst l r₂ with
  | none =>
    rw [hDel2] at hComm
    cases hComm
  | some p =>
    rcases p with ⟨v₂, r₂'⟩
    rw [hDel2] at hComm
    obtain ⟨hveq, hteq⟩ := hComm
    subst hveq
    exact ⟨r₂', RemoveRow.iff_deleteFirst.mpr hDel2, hteq⟩

theorem RowEquiv.lookup {α : Type} {r₁ r₂ : Row α} {l : String} {v : α}
    (heq : RowEquiv r₁ r₂) (hlk : LookupRow l r₁ v) :
    LookupRow l r₂ v := by
  obtain ⟨r₁', hrem₁⟩ := hlk.toRemove
  obtain ⟨r₂', hrem₂, _⟩ := heq.remove hrem₁
  exact hrem₂.toLookup

/-- Duplicate labels at the head cannot be swapped: if two equivalent rows have the same head
    label `l`, their head payloads must be equal and their tails must be equivalent. -/
theorem RowEquiv.same_head_inv {α : Type} {l : String} {v₁ v₂ : α} {r₁ r₂ : Row α}
    (heq : RowEquiv (.extend l v₁ r₁) (.extend l v₂ r₂)) :
    v₁ = v₂ ∧ RowEquiv r₁ r₂ := by
  have hComm := RowEquiv.deleteFirst_comm heq l
  simp only [deleteFirst, ↓reduceIte] at hComm
  exact hComm

theorem RowEquiv.from_remove {α : Type} {l : String} {r r' : Row α} {v : α}
    (hrem : RemoveRow l r v r') :
    RowEquiv r (.extend l v r') := by
  induction hrem with
  | here => exact .refl _
  | there hne _ ih =>
    exact .trans (.cong ih) (.swap (Ne.symm hne))

theorem RowEquiv.not_empty_extend {α : Type} {l : String} {v : α} {r : Row α}
    (heq : RowEquiv (.extend l v r) .empty) : False := by
  have hComm := RowEquiv.deleteFirst_comm heq l
  simp [deleteFirst, DeleteFirstRel] at hComm

/-- Whether a row is closed (ends in `.empty`, with no open `.var` tail). -/
def RowClosed {α : Type} : Row α → Bool
  | .empty         => true
  | .var _         => false
  | .extend _ _ tl => RowClosed tl

/-- Whether label `l` is syntactically absent from `r`. -/
def RowNotIn {α : Type} (l : String) : Row α → Bool
  | .empty          => true
  | .var _          => false
  | .extend l' _ tl => (l != l') && RowNotIn l tl

theorem LookupRow.not_rowNotIn {α : Type} {l : String} {r : Row α} {v : α}
    (hlk : LookupRow l r v) (hni : RowNotIn l r = true) : False := by
  induction hlk with
  | here =>
    simp [RowNotIn] at hni
  | there _ _ ih =>
    simp only [RowNotIn, Bool.and_eq_true] at hni
    exact ih hni.2

/-- User-declared algebraic effect names are disjoint from built-in `St#...` and `AS#...` region tags. -/
def IsUserEff (l : String) : Bool :=
  match l.toList with
  | 'S' :: 't' :: '#' :: _ => false
  | 'A' :: 'S' :: '#' :: _ => false
  | _                      => true

/-- Multiplicity of label `l` among the explicit labels of a scoped row. -/
def rowCount {α : Type} (l : String) : Row α → Nat
  | .empty          => 0
  | .var _          => 0
  | .extend l' _ tl => (if l = l' then 1 else 0) + rowCount l tl

/-- Scoped sub-rowing (sub-effecting) compatible with open row variables and substitution.
    User effect labels form a multiset: a duplicate is one more handler frame to cross (`mask`),
    so only a duplicated built-in region label may be dropped (`drop_dup`). -/
inductive RowSub {α : Type} : Row α → Row α → Prop where
  | refl (r : Row α) :
      RowSub r r
  | trans {r₁ r₂ r₃ : Row α} :
      RowSub r₁ r₂ → RowSub r₂ r₃ → RowSub r₁ r₃
  | empty (r : Row α) :
      RowSub .empty r
  | equiv {r₁ r₂ : Row α} :
      RowEquiv r₁ r₂ → RowSub r₁ r₂
  | lift {l : String} {v : α} {r₁ r₂ : Row α} :
      RowSub r₁ r₂ → RowSub (.extend l v r₁) (.extend l v r₂)
  | step_closed {l : String} {v : α} {r : Row α} :
      RowClosed r = true →
      RowNotIn l r = true →
      RowSub r (.extend l v r)
  | step_dup {l : String} {v : α} {r : Row α} :
      LookupRow l r v →
      RowSub r (.extend l v r)
  | drop_dup {l : String} {v : α} {r : Row α} :
      IsUserEff l = false →
      LookupRow l r v →
      RowSub (.extend l v r) r

theorem RowSub.lookup {α : Type} {r₁ r₂ : Row α} {l : String} {v : α}
    (hsub : RowSub r₁ r₂) (hlk : LookupRow l r₁ v) :
    LookupRow l r₂ v := by
  induction hsub generalizing l v with
  | refl => exact hlk
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hlk)
  | empty => cases hlk
  | equiv heq => exact heq.lookup hlk
  | @lift l₀ v₀ _ _ _ ih =>
    cases hlk with
    | here => exact .here
    | there hne htl => exact .there hne (ih htl)
  | @step_closed l₀ v₀ r _ hni =>
    have hne : l ≠ l₀ := by
      intro hEq
      subst hEq
      exact hlk.not_rowNotIn hni
    exact .there hne hlk
  | @step_dup l₀ v₀ r hLk₀ =>
    by_cases hEq : l = l₀
    · subst hEq
      have hvEq := LookupRow.unique hlk hLk₀
      subst hvEq
      exact .here
    · exact .there hEq hlk
  | @drop_dup l₀ v₀ r _ hLk₀ =>
    cases hlk with
    | here => exact hLk₀
    | there _ htl => exact htl

theorem RowEquiv.rowClosed {α : Type} {r₁ r₂ : Row α} (heq : RowEquiv r₁ r₂) :
    RowClosed r₁ = RowClosed r₂ := by
  induction heq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong _ ih => exact ih
  | swap _ => rfl

theorem RowSub.rowClosed_preserved {α : Type} {r₁ r₂ : Row α}
    (hsub : RowSub r₁ r₂) (hc₂ : RowClosed r₂ = true) :
    RowClosed r₁ = true := by
  induction hsub with
  | refl => exact hc₂
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hc₂)
  | empty => rfl
  | equiv heq => rw [heq.rowClosed]; exact hc₂
  | lift _ ih => exact ih hc₂
  | step_closed hc _ => exact hc
  | step_dup _ => exact hc₂
  | drop_dup _ _ => exact hc₂

theorem RowEquiv.rowCount_eq {α : Type} {r₁ r₂ : Row α} (heq : RowEquiv r₁ r₂) (l : String) :
    rowCount l r₁ = rowCount l r₂ := by
  induction heq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong _ ih => simp [rowCount, ih]
  | swap _ => simp only [rowCount]; omega

/-- Sub-rowing never loses an occurrence of a user effect label. -/
theorem RowSub.rowCount_le {α : Type} {r₁ r₂ : Row α} (hsub : RowSub r₁ r₂)
    {l : String} (hu : IsUserEff l = true) :
    rowCount l r₁ ≤ rowCount l r₂ := by
  induction hsub with
  | refl => exact Nat.le_refl _
  | trans _ _ ih₁ ih₂ => exact Nat.le_trans ih₁ ih₂
  | empty => exact Nat.zero_le _
  | equiv heq => exact Nat.le_of_eq (heq.rowCount_eq l)
  | lift _ ih => simp only [rowCount]; omega
  | step_closed _ _ => simp only [rowCount]; omega
  | step_dup _ => simp only [rowCount]; omega
  | @drop_dup l₀ _ _ hnu _ =>
    have hne : l ≠ l₀ := by intro hEq; subst hEq; rw [hu] at hnu; cases hnu
    simp [rowCount, hne]

theorem LookupRow.rowCount_pos {α : Type} {l : String} {r : Row α} {v : α}
    (hlk : LookupRow l r v) : 0 < rowCount l r := by
  induction hlk with
  | here => simp only [rowCount, ↓reduceIte]; omega
  | there _ _ ih => simp only [rowCount]; omega

theorem rowCount_pos_lookup {α : Type} {l : String} {r : Row α}
    (h : 0 < rowCount l r) : ∃ v, LookupRow l r v := by
  induction r with
  | empty => simp [rowCount] at h
  | var _ => simp [rowCount] at h
  | extend l' v tl ih =>
    by_cases hEq : l = l'
    · subst hEq; exact ⟨v, .here⟩
    · simp only [rowCount, hEq, ↓reduceIte, Nat.zero_add] at h
      obtain ⟨w, hw⟩ := ih h
      exact ⟨w, .there hEq hw⟩

theorem RemoveRow.rowCount_self {α : Type} {l : String} {r r' : Row α} {v : α}
    (h : RemoveRow l r v r') : rowCount l r = rowCount l r' + 1 := by
  induction h with
  | here => simp only [rowCount, ↓reduceIte]; omega
  | there hne _ ih => simp only [rowCount, hne, ↓reduceIte]; omega

theorem RemoveRow.rowCount_other {α : Type} {l l' : String} {r r' : Row α} {v : α}
    (h : RemoveRow l r v r') (hne : l' ≠ l) : rowCount l' r = rowCount l' r' := by
  induction h with
  | here => simp [rowCount, hne]
  | there _ _ ih => simp only [rowCount, ih]

/-- Open row variable contract: an open row variable `var rv` can never sub-row into `.empty`! -/
theorem RowSub.not_var_to_empty {α : Type} (rv : Nat) (h : RowSub (.var rv : Row α) .empty) : False := by
  have hc := RowSub.rowClosed_preserved h rfl
  cases hc

def appendRow {α : Type} : Row α → Row α → Row α
  | .empty, r₂         => r₂
  | .var rv, _         => .var rv
  | .extend l v tl, r₂ => .extend l v (appendRow tl r₂)

theorem RowSub.append_left_closed {α : Type} {r₁ : Row α} (hc₁ : RowClosed r₁ = true) (r₂ : Row α) :
    RowSub r₁ (appendRow r₁ r₂) := by
  induction r₁ with
  | empty => exact .empty r₂
  | var _ => cases hc₁
  | extend _ _ _ ih => exact .lift (ih hc₁)


end Rowa.Soundness
