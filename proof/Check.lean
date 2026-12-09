import Config
import Bridge

/-!
# Proved Core Calculus Typechecker & `rowac dump-core` Translation Validator (`Check.lean`)

1. **Kernel-Proved Calculus Certifier (`checkCalculusExpr`, `checkCalculusExpr_sound`, `checkCalculusExpr_effect_soundness`)**:
   A total, terminating executable typechecker over `AnnotatedExpr` (including `strLit`, `ifElse`,
   scoped row projections/restrictions/variants, delimited `handle`/`handleTail`, scoped row
   masking `mask`, polymorphism,
   and Leijen row-permutation `conv` backed by `checkTyEquiv_sound`) whose `.ok τ` result is
   mechanically proved (`0` unproven assumptions) to imply `HasType sig emptyStore Γ ε e.erase τ`.
2. **Whole-Program `rowac dump-core` Translation Validator (`certifyDumpProgram`)**:
   Validates every `CoreFnDecl` and every `PrimOp` with zero wildcard fallthrough, lowers every
   function body to an `AnnotatedExpr`, and requires `checkCalculusExpr` to accept it under an
   explicit assumption context `Γ_ext : List VerifiedAssumption`. The resulting `HasType` is
   therefore relative to `Γ_ext`. `classifyTier` reports per function whether `Γ_ext` is empty
   (tier A), holds only declaration/link interface assumptions `Δ` (tier B), or still holds
   undischarged core-semantics gaps `Ω` such as `handleElim` / `effectOp` (tier C).
   User effect labels form a multiset in a row, and the calculus has no weakening for a row
   with a variable tail: a call made under more handler frames than the callee's row names is
   wrapped in `mask` (`callMasks`), which skips exactly the surplus frames.
   The lowering itself is not proved to preserve the meaning of the dumped function.
-/

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

/-! ## Part 1: Executable Equalities, Decidable `RowEquiv` / `TyEquiv` & `RowSub` with Soundness Proofs -/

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

/-! ## Part 2: Annotated Calculus AST, Proved `checkCalculusExpr`, & Soundness Theorems -/

inductive AnnotatedExpr where
  | unit
  | lit        (n : Int)
  | int64Lit   (s : String)
  | floatLit   (s : String)
  | boolLit    (b : Bool)
  | strLit     (s : String)
  | add        (lhs rhs : AnnotatedExpr)
  | ifElse     (cond thenBr elseBr : AnnotatedExpr)
  | var        (idx : Nat)
  | pair       (fst snd : AnnotatedExpr)
  | fst        (p : AnnotatedExpr)
  | snd        (p : AnnotatedExpr)
  | lam        (dom : CoreTy) (fnEff : Row CoreTy) (body : AnnotatedExpr)
  | app        (fn arg : AnnotatedExpr)
  | letIn      (valExpr body : AnnotatedExpr)
  | tailBind   (ε_v : Row CoreTy) (valExpr body : AnnotatedExpr)
  | tyLam      (body : AnnotatedExpr)
  | tyApp      (τ_arg : CoreTy) (poly : AnnotatedExpr)
  | rowLam     (body : AnnotatedExpr)
  | rowApp     (r_arg : Row CoreTy) (poly : AnnotatedExpr)
  | recEmpty
  | recExtend  (lbl : String) (val rec : AnnotatedExpr)
  | recSelect  (rec : AnnotatedExpr) (lbl : String)
  | recRestrict (rec : AnnotatedExpr) (lbl : String)
  | inj        (restRow : Row CoreTy) (lbl : String) (val : AnnotatedExpr)
  | matchVar   (scr : AnnotatedExpr) (lbl : String) (branch restBranch : AnnotatedExpr)
  | absurdVar  (τ : CoreTy) (scr : AnnotatedExpr)
  | perform    (eff : String) (arg : AnnotatedExpr)
  | handle     (eff : String) (τ : CoreTy) (body retClause opClause : AnnotatedExpr)
  | handleTail (eff : String) (ε_cl : Row CoreTy) (body opClause : AnnotatedExpr)
  | mask       (eff : String) (body : AnnotatedExpr)
  | subEff     (ε₁ : Row CoreTy) (inner : AnnotatedExpr)
  | conv       (τ_target : CoreTy) (inner : AnnotatedExpr)
  deriving Repr

def AnnotatedExpr.erase : AnnotatedExpr → CoreExpr
  | .unit => .unit
  | .lit n => .lit n
  | .int64Lit s => .int64Lit s
  | .floatLit s => .floatLit s
  | .boolLit b => .boolLit b
  | .strLit s => .strLit s
  | .add l r => .add l.erase r.erase
  | .ifElse c t e => .ifElse c.erase t.erase e.erase
  | .var i => .var i
  | .pair a b => .pair a.erase b.erase
  | .fst p => .fst p.erase
  | .snd p => .snd p.erase
  | .lam _ _ b => .lam b.erase
  | .app f a => .app f.erase a.erase
  | .letIn v b => .letIn v.erase b.erase
  | .tailBind _ v b => .tailBind v.erase b.erase
  | .tyLam b => .tyLam b.erase
  | .tyApp _ p => .tyApp p.erase
  | .rowLam b => .rowLam b.erase
  | .rowApp _ p => .rowApp p.erase
  | .recEmpty => .recEmpty
  | .recExtend l v r => .recExtend l v.erase r.erase
  | .recSelect r l => .recSelect r.erase l
  | .recRestrict r l => .recRestrict r.erase l
  | .inj _ l v => .inj l v.erase
  | .matchVar s l br rest => .matchVar s.erase l br.erase rest.erase
  | .absurdVar _ s => .absurdVar s.erase
  | .perform eff a => .perform eff a.erase
  | .handle eff _ b retCl opCl => .handle eff b.erase retCl.erase opCl.erase
  | .handleTail eff _ b opCl => .handleTail eff b.erase opCl.erase
  | .mask eff b => .mask eff b.erase
  | .subEff _ e => e.erase
  | .conv _ e => e.erase

/-- Diagnostic for a rejected application; it plays no part in what the checker accepts. -/
def appMismatchMsg (ta dom : CoreTy) (fnEff ε : Row CoreTy) : String :=
  if checkTyEquiv ta dom then
    s!"app effect mismatch: {repr fnEff} is not a sub-row of {repr ε}"
  else s!"app domain mismatch: {repr ta} is not {repr dom}"

def checkCalculusExpr (sig : EffSig) (Γ : Ctx) (ε : Row CoreTy) : AnnotatedExpr → Except String CoreTy
  | .unit => .ok .unit
  | .lit _ => .ok .int
  | .int64Lit _ => .ok .int64
  | .floatLit _ => .ok .float
  | .boolLit _ => .ok .bool
  | .strLit _ => .ok .str
  | .add e₁ e₂ =>
      match checkCalculusExpr sig Γ ε e₁, checkCalculusExpr sig Γ ε e₂ with
      | .ok t₁, .ok t₂ =>
          if coreTyEq t₁ .int && coreTyEq t₂ .int then .ok .int
          else .error "add expects (int, int)"
      | .error msg, _ => .error msg
      | _, .error msg => .error msg
  | .ifElse c tb eb =>
      match checkCalculusExpr sig Γ ε c, checkCalculusExpr sig Γ ε tb, checkCalculusExpr sig Γ ε eb with
      | .ok tc, .ok t₁, .ok t₂ =>
          if coreTyEq tc .bool && checkTyEquiv t₂ t₁ then .ok t₁
          else .error "ifElse condition not bool or branch types incompatible"
      | .error msg, _, _ => .error msg
      | _, .error msg, _ => .error msg
      | _, _, .error msg => .error msg
  | .var i =>
      match lookupCtx Γ i with
      | some τ => .ok τ
      | none => .error "unbound De Bruijn variable"
  | .pair e₁ e₂ =>
      match checkCalculusExpr sig Γ ε e₁, checkCalculusExpr sig Γ ε e₂ with
      | .ok t₁, .ok t₂ => .ok (.pair t₁ t₂)
      | .error msg, _ => .error msg
      | _, .error msg => .error msg
  | .fst p =>
      match checkCalculusExpr sig Γ ε p with
      | .ok (.pair t₁ _) => .ok t₁
      | .ok _ => .error "fst expects pair"
      | .error msg => .error msg
  | .snd p =>
      match checkCalculusExpr sig Γ ε p with
      | .ok (.pair _ t₂) => .ok t₂
      | .ok _ => .error "snd expects pair"
      | .error msg => .error msg
  | .lam dom fnEff body =>
      match checkCalculusExpr sig (dom :: Γ) fnEff body with
      | .ok cod => .ok (.arrow dom cod fnEff)
      | .error msg => .error msg
  | .app f a =>
      match checkCalculusExpr sig Γ ε f, checkCalculusExpr sig Γ ε a with
      | .ok (.arrow dom cod fnEff), .ok ta =>
          if checkTyEquiv ta dom && checkRowSub fnEff ε then .ok cod
          else .error (appMismatchMsg ta dom fnEff ε)
      | .ok _, .ok _ => .error "app expects arrow"
      | .error msg, _ => .error msg
      | _, .error msg => .error msg
  | .letIn v b =>
      match checkCalculusExpr sig Γ ε v with
      | .ok tv => checkCalculusExpr sig (tv :: Γ) ε b
      | .error msg => .error msg
  | .tailBind ε_v v b =>
      if checkFiberHandlerSafe sig ε_v && checkRowSub ε_v ε then
        match checkCalculusExpr sig Γ ε_v v with
        | .ok tv => checkCalculusExpr sig (tv :: Γ) ε b
        | .error msg => .error msg
      else
        .error "tailBind effect row not FiberHandlerSafe or not sub-row"
  | .tyLam body =>
      match checkCalculusExpr (shiftTySig sig) (Γ.map shiftTy) .empty body with
      | .ok tb => .ok (.forallTy tb)
      | .error msg => .error msg
  | .tyApp τ_arg poly =>
      if WfTy [] τ_arg then
        match checkCalculusExpr sig Γ ε poly with
        | .ok (.forallTy tb) => .ok (substTy0 τ_arg tb)
        | .ok _ => .error "tyApp expects forallTy"
        | .error msg => .error msg
      else
        .error "tyApp argument fails WfTy"
  | .rowLam body =>
      match checkCalculusExpr (shiftRowSig sig) (Γ.map shiftRowInTy) .empty body with
      | .ok tb => .ok (.forallRow tb)
      | .error msg => .error msg
  | .rowApp r_arg poly =>
      if WfRow [] r_arg then
        match checkCalculusExpr sig Γ ε poly with
        | .ok (.forallRow tb) => .ok (substRowInTy0 r_arg tb)
        | .ok _ => .error "rowApp expects forallRow"
        | .error msg => .error msg
      else
        .error "rowApp argument fails WfRow"
  | .recEmpty => .ok (.record .empty)
  | .recExtend l v r =>
      match checkCalculusExpr sig Γ ε v, checkCalculusExpr sig Γ ε r with
      | .ok tv, .ok (.record row) => .ok (.record (.extend l tv row))
      | .ok _, .ok _ => .error "recExtend expects record base"
      | .error msg, _ => .error msg
      | _, .error msg => .error msg
  | .recSelect r l =>
      match checkCalculusExpr sig Γ ε r with
      | .ok (.record row) =>
          match lookupRowDec l row with
          | some τ => .ok τ
          | none => .error s!"missing record label '{l}'"
      | .ok _ => .error "recSelect expects record"
      | .error msg => .error msg
  | .recRestrict r l =>
      match checkCalculusExpr sig Γ ε r with
      | .ok (.record row) =>
          match deleteFirst l row with
          | some (_, row') => .ok (.record row')
          | none => .error s!"missing record label '{l}' for restrict"
      | .ok _ => .error "recRestrict expects record"
      | .error msg => .error msg
  | .inj restRow l v =>
      match checkCalculusExpr sig Γ ε v with
      | .ok tv => .ok (.variant (.extend l tv restRow))
      | .error msg => .error msg
  | .matchVar s l br rest =>
      match checkCalculusExpr sig Γ ε s with
      | .ok (.variant (.extend l' t₁ row)) =>
          if l == l' then
            match checkCalculusExpr sig (t₁ :: Γ) ε br, checkCalculusExpr sig (.variant row :: Γ) ε rest with
            | .ok tBr, .ok tRest =>
                if checkTyEquiv tRest tBr then .ok tBr
                else .error "matchVar branch type mismatch"
            | .error msg, _ => .error msg
            | _, .error msg => .error msg
          else
            .error "matchVar head label mismatch"
      | .ok _ => .error "matchVar expects non-empty variant"
      | .error msg => .error msg
  | .absurdVar τ s =>
      match checkCalculusExpr sig Γ ε s with
      | .ok (.variant .empty) => .ok τ
      | .ok _ => .error "absurdVar expects empty variant"
      | .error msg => .error msg
  | .perform eff a =>
      if IsUserEff eff then
        match lookupRowDec eff ε, checkCalculusExpr sig Γ ε a with
        | some p, .ok ta =>
            if coreTyEq p .unit && checkTyEquiv ta (sig eff).paramTy then
              .ok (sig eff).retTy
            else
              .error "perform argument or effect payload mismatch"
        | none, _ => .error s!"unhandled effect '{eff}'"
        | _, .error msg => .error msg
      else
        .error "perform expects user effect"
  | .handle eff τ body retCl opCl =>
      if IsUserEff eff && ((sig eff).mode == .control) then
        match checkCalculusExpr sig Γ (.extend eff .unit ε) body,
              checkCalculusExpr sig Γ ε retCl,
              checkCalculusExpr sig Γ ε opCl with
        | .ok τ_body, .ok tRet, .ok tOp =>
            let expRet := CoreTy.arrow τ_body τ ε
            let expOp := CoreTy.arrow (sig eff).paramTy (.arrow (.arrow (sig eff).retTy τ ε) τ ε) ε
            if coreTyEq tRet expRet && coreTyEq tOp expOp then
              .ok τ
            else
              .error "handle return/operation clause signature mismatch"
        | .error msg, _, _ => .error msg
        | _, .error msg, _ => .error msg
        | _, _, .error msg => .error msg
      else
        .error "handle expects user control effect"
  | .handleTail eff ε_cl body opCl =>
      if IsUserEff eff && ((sig eff).mode == .oneShotTail) &&
         checkFiberHandlerSafe sig ε_cl && checkRowSub ε_cl ε then
        match checkCalculusExpr sig Γ (.extend eff .unit ε) body,
              checkCalculusExpr sig ((sig eff).paramTy :: Γ) ε_cl opCl with
        | .ok τ, .ok tOp =>
            if coreTyEq tOp (sig eff).retTy then .ok τ
            else .error "handleTail clause return mismatch"
        | .error msg, _ => .error msg
        | _, .error msg => .error msg
      else
        .error "handleTail expects portable oneShotTail effect"
  | .mask eff body =>
      if IsUserEff eff && ((sig eff).mode == .control) then
        match deleteFirst eff ε with
        | some (p, ε') =>
            if coreTyEq p .unit then checkCalculusExpr sig Γ ε' body
            else .error "mask effect payload mismatch"
        | none => .error s!"mask of effect '{eff}' absent from the effect row"
      else
        .error "mask expects user control effect"
  | .subEff ε₁ inner =>
      if checkRowSub ε₁ ε then
        checkCalculusExpr sig Γ ε₁ inner
      else
        .error "subEff checkRowSub failed"
  | .conv τ_target inner =>
      match checkCalculusExpr sig Γ ε inner with
      | .ok t₁ =>
          if checkTyEquiv t₁ τ_target then .ok τ_target
          else .error "conv checkTyEquiv failed"
      | .error msg => .error msg

private theorem renameEmptyStore (ξ_ty ξ_row : Nat → Nat) :
    renameStore ξ_ty ξ_row emptyStore = emptyStore := rfl

/-- **Mechanized Certifier Soundness Theorem (`checkCalculusExpr_sound`)**:
    Whenever the executable checker `checkCalculusExpr sig Γ ε e` returns `.ok τ`,
    the erased term `e.erase` is kernel-guaranteed to satisfy `HasType sig emptyStore Γ ε e.erase τ`. -/
theorem checkCalculusExpr_sound
    {sig : EffSig} {Γ : Ctx} {ε : Row CoreTy} {e : AnnotatedExpr} {τ : CoreTy}
    (hOk : checkCalculusExpr sig Γ ε e = .ok τ) :
    HasType sig emptyStore Γ ε e.erase τ := by
  induction e generalizing sig Γ ε τ with
  | unit =>
      simp only [checkCalculusExpr, Except.ok.injEq] at hOk
      subst hOk; exact .unit
  | lit n =>
      simp only [checkCalculusExpr, Except.ok.injEq] at hOk
      subst hOk; exact .lit
  | int64Lit s =>
      simp only [checkCalculusExpr, Except.ok.injEq] at hOk
      subst hOk; exact .int64Lit
  | floatLit s =>
      simp only [checkCalculusExpr, Except.ok.injEq] at hOk
      subst hOk; exact .floatLit
  | boolLit b =>
      simp only [checkCalculusExpr, Except.ok.injEq] at hOk
      subst hOk; exact .boolLit
  | strLit s =>
      simp only [checkCalculusExpr, Except.ok.injEq] at hOk
      subst hOk; exact .strLit
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [checkCalculusExpr] at hOk
      cases h₁ : checkCalculusExpr sig Γ ε e₁ with
      | error _ => simp [h₁] at hOk
      | ok t₁ =>
          cases h₂ : checkCalculusExpr sig Γ ε e₂ with
          | error _ => simp [h₁, h₂] at hOk
          | ok t₂ =>
              simp only [h₁, h₂] at hOk
              cases hCond : (coreTyEq t₁ .int && coreTyEq t₂ .int)
              · simp [hCond] at hOk
              · simp only [hCond, ↓reduceIte, Except.ok.injEq] at hOk
                subst hOk
                simp only [Bool.and_eq_true] at hCond
                have ht₁ := coreTyEq_sound hCond.1; subst ht₁
                have ht₂ := coreTyEq_sound hCond.2; subst ht₂
                exact .add (ih₁ h₁) (ih₂ h₂)
  | ifElse c tb eb ihc iht ihe =>
      simp only [checkCalculusExpr] at hOk
      cases hc : checkCalculusExpr sig Γ ε c with
      | error _ => simp [hc] at hOk
      | ok tc =>
          cases htb : checkCalculusExpr sig Γ ε tb with
          | error _ => simp [hc, htb] at hOk
          | ok t₁ =>
              cases heb : checkCalculusExpr sig Γ ε eb with
              | error _ => simp [hc, htb, heb] at hOk
              | ok t₂ =>
                  simp only [hc, htb, heb] at hOk
                  cases hCond : (coreTyEq tc .bool && checkTyEquiv t₂ t₁)
                  · simp [hCond] at hOk
                  · simp only [hCond, ↓reduceIte, Except.ok.injEq] at hOk
                    subst hOk
                    simp only [Bool.and_eq_true] at hCond
                    have htc := coreTyEq_sound hCond.1; subst htc
                    exact .ifElse (ihc hc) (iht htb) (.conv (checkTyEquiv_sound hCond.2) (ihe heb))
  | var i =>
      simp only [checkCalculusExpr] at hOk
      cases hLk : lookupCtx Γ i with
      | none => simp [hLk] at hOk
      | some t =>
          simp only [hLk, Except.ok.injEq] at hOk
          subst hOk; exact .var hLk
  | pair e₁ e₂ ih₁ ih₂ =>
      simp only [checkCalculusExpr] at hOk
      cases h₁ : checkCalculusExpr sig Γ ε e₁ with
      | error _ => simp [h₁] at hOk
      | ok t₁ =>
          cases h₂ : checkCalculusExpr sig Γ ε e₂ with
          | error _ => simp [h₁, h₂] at hOk
          | ok t₂ =>
              simp only [h₁, h₂, Except.ok.injEq] at hOk
              subst hOk; exact .pair (ih₁ h₁) (ih₂ h₂)
  | fst p ih =>
      simp only [checkCalculusExpr] at hOk
      cases hp : checkCalculusExpr sig Γ ε p with
      | error _ => simp [hp] at hOk
      | ok tp =>
          cases tp <;> simp [hp] at hOk
          subst hOk; exact .fst (ih hp)
  | snd p ih =>
      simp only [checkCalculusExpr] at hOk
      cases hp : checkCalculusExpr sig Γ ε p with
      | error _ => simp [hp] at hOk
      | ok tp =>
          cases tp <;> simp [hp] at hOk
          subst hOk; exact .snd (ih hp)
  | lam dom fnEff body ih =>
      simp only [checkCalculusExpr] at hOk
      cases hb : checkCalculusExpr sig (dom :: Γ) fnEff body with
      | error _ => simp [hb] at hOk
      | ok cod =>
          simp only [hb, Except.ok.injEq] at hOk
          subst hOk; exact .lam (ih hb)
  | app f a ihf iha =>
      simp only [checkCalculusExpr] at hOk
      cases hf : checkCalculusExpr sig Γ ε f with
      | error _ => simp [hf] at hOk
      | ok tf =>
          cases ha : checkCalculusExpr sig Γ ε a with
          | error _ => simp [hf, ha] at hOk
          | ok ta =>
              simp only [hf, ha] at hOk
              cases tf <;> try (simp at hOk; done)
              rename_i dom cod fnEff
              simp only at hOk
              cases hCond : (checkTyEquiv ta dom && checkRowSub fnEff ε)
              · simp [hCond] at hOk
              · simp only [hCond, ↓reduceIte, Except.ok.injEq] at hOk
                subst hOk
                simp only [Bool.and_eq_true] at hCond
                exact .app (checkRowSub_sound hCond.2) (ihf hf) (.conv (checkTyEquiv_sound hCond.1) (iha ha))
  | letIn v b ihv ihb =>
      simp only [checkCalculusExpr] at hOk
      cases hv : checkCalculusExpr sig Γ ε v with
      | error _ => simp [hv] at hOk
      | ok tv =>
          simp only [hv] at hOk
          exact .letIn (ihv hv) (ihb hOk)
  | tailBind ε_v v b ihv ihb =>
      simp only [checkCalculusExpr] at hOk
      cases hCond : (checkFiberHandlerSafe sig ε_v && checkRowSub ε_v ε)
      · simp [hCond] at hOk
      · simp only [hCond, ↓reduceIte] at hOk
        simp only [Bool.and_eq_true] at hCond
        cases hv : checkCalculusExpr sig Γ ε_v v with
        | error _ => simp [hv] at hOk
        | ok tv =>
            simp only [hv] at hOk
            exact .tailBind (checkFiberHandlerSafe_sound hCond.1) (checkRowSub_sound hCond.2) (ihv hv) (ihb hOk)
  | tyLam body ih =>
      simp only [checkCalculusExpr] at hOk
      cases hb : checkCalculusExpr (shiftTySig sig) (Γ.map shiftTy) .empty body with
      | error _ => simp [hb] at hOk
      | ok tb =>
          simp only [hb, Except.ok.injEq] at hOk
          subst hOk
          apply HasType.tyLam
          rw [renameEmptyStore]
          exact ih hb
  | tyApp τ_arg poly ih =>
      simp only [checkCalculusExpr] at hOk
      cases hWf : WfTy [] τ_arg
      · simp [hWf] at hOk
      · simp only [hWf, ↓reduceIte] at hOk
        cases hp : checkCalculusExpr sig Γ ε poly with
        | error _ => simp [hp] at hOk
        | ok tp =>
            cases tp <;> simp [hp] at hOk
            subst hOk
            exact .tyApp τ_arg hWf (ih hp)
  | rowLam body ih =>
      simp only [checkCalculusExpr] at hOk
      cases hb : checkCalculusExpr (shiftRowSig sig) (Γ.map shiftRowInTy) .empty body with
      | error _ => simp [hb] at hOk
      | ok tb =>
          simp only [hb, Except.ok.injEq] at hOk
          subst hOk
          apply HasType.rowLam
          rw [renameEmptyStore]
          exact ih hb
  | rowApp r_arg poly ih =>
      simp only [checkCalculusExpr] at hOk
      cases hWf : WfRow [] r_arg
      · simp [hWf] at hOk
      · simp only [hWf, ↓reduceIte] at hOk
        cases hp : checkCalculusExpr sig Γ ε poly with
        | error _ => simp [hp] at hOk
        | ok tp =>
            cases tp <;> simp [hp] at hOk
            subst hOk
            exact .rowApp r_arg hWf (ih hp)
  | recEmpty =>
      simp only [checkCalculusExpr, Except.ok.injEq] at hOk
      subst hOk; exact .recEmpty
  | recExtend l v r ihv ihr =>
      simp only [checkCalculusExpr] at hOk
      cases hv : checkCalculusExpr sig Γ ε v with
      | error _ => simp [hv] at hOk
      | ok tv =>
          cases hr : checkCalculusExpr sig Γ ε r with
          | error _ => simp [hv, hr] at hOk
          | ok tr =>
              cases tr <;> simp [hv, hr] at hOk
              subst hOk; exact .recExtend (ihv hv) (ihr hr)
  | recSelect r l ihr =>
      simp only [checkCalculusExpr] at hOk
      cases hr : checkCalculusExpr sig Γ ε r with
      | error _ => simp [hr] at hOk
      | ok tr =>
          cases tr <;> simp [hr] at hOk
          rename_i row
          cases hLk : lookupRowDec l row with
          | none => simp [hLk] at hOk
          | some t =>
              simp only [hLk, Except.ok.injEq] at hOk
              subst hOk; exact .recSelect (lookupRowDec_sound hLk) (ihr hr)
  | recRestrict r l ihr =>
      simp only [checkCalculusExpr] at hOk
      cases hr : checkCalculusExpr sig Γ ε r with
      | error _ => simp [hr] at hOk
      | ok tr =>
          cases tr <;> simp [hr] at hOk
          rename_i row
          cases hDel : deleteFirst l row with
          | none => simp [hDel] at hOk
          | some pair =>
              rcases pair with ⟨tv, row'⟩
              simp only [hDel, Except.ok.injEq] at hOk
              subst hOk
              exact .recRestrict (RemoveRow.iff_deleteFirst.mpr hDel) (ihr hr)
  | inj restRow l v ih =>
      simp only [checkCalculusExpr] at hOk
      cases hv : checkCalculusExpr sig Γ ε v with
      | error _ => simp [hv] at hOk
      | ok tv =>
          simp only [hv, Except.ok.injEq] at hOk
          subst hOk; exact .inj (ih hv)
  | matchVar s l br rest ihs ihb ihr =>
      simp only [checkCalculusExpr] at hOk
      cases hs : checkCalculusExpr sig Γ ε s with
      | error _ => simp [hs] at hOk
      | ok ts =>
          simp only [hs] at hOk
          cases ts <;> try (simp at hOk; done)
          rename_i vrow
          cases vrow <;> try (simp at hOk; done)
          rename_i l' t₁ row
          simp only at hOk
          cases hL : (l == l')
          · simp [hL] at hOk
          · simp only [hL, ↓reduceIte] at hOk
            have hEqL : l = l' := beq_iff_eq.mp hL
            subst hEqL
            cases hBr : checkCalculusExpr sig (t₁ :: Γ) ε br with
            | error _ => simp [hBr] at hOk
            | ok tBr =>
                cases hRest : checkCalculusExpr sig (.variant row :: Γ) ε rest with
                | error _ => simp [hBr, hRest] at hOk
                | ok tRest =>
                    simp only [hBr, hRest] at hOk
                    cases hEqT : checkTyEquiv tRest tBr
                    · simp [hEqT] at hOk
                    · simp only [hEqT, ↓reduceIte, Except.ok.injEq] at hOk
                      subst hOk
                      exact .matchVar (ihs hs) (ihb hBr) (.conv (checkTyEquiv_sound hEqT) (ihr hRest))
  | absurdVar τ₀ s ih =>
      simp only [checkCalculusExpr] at hOk
      cases hs : checkCalculusExpr sig Γ ε s with
      | error _ => simp [hs] at hOk
      | ok ts =>
          cases ts <;> simp [hs] at hOk
          rename_i vrow
          cases vrow <;> simp at hOk
          subst hOk; exact .absurdVar (ih hs)
  | perform eff a iha =>
      simp only [checkCalculusExpr] at hOk
      cases hU : IsUserEff eff
      · simp [hU] at hOk
      · simp only [hU, ↓reduceIte] at hOk
        cases hLk : lookupRowDec eff ε with
        | none => simp [hLk] at hOk
        | some p =>
            cases ha : checkCalculusExpr sig Γ ε a with
            | error _ => simp [hLk, ha] at hOk
            | ok ta =>
                simp only [hLk, ha] at hOk
                cases hC : (coreTyEq p .unit && checkTyEquiv ta (sig eff).paramTy)
                · simp [hC] at hOk
                · simp only [hC, ↓reduceIte, Except.ok.injEq] at hOk
                  subst hOk
                  simp only [Bool.and_eq_true] at hC
                  have hp := coreTyEq_sound hC.1; subst hp
                  exact .perform hU (lookupRowDec_sound hLk) (.conv (checkTyEquiv_sound hC.2) (iha ha))
  | handle eff τ₀ body retCl opCl ihb ihr iho =>
      simp only [checkCalculusExpr] at hOk
      cases hC0 : (IsUserEff eff && ((sig eff).mode == .control))
      · simp [hC0] at hOk
      · simp only [hC0, ↓reduceIte] at hOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hC0
        cases hb : checkCalculusExpr sig Γ (.extend eff .unit ε) body with
        | error _ => simp [hb] at hOk
        | ok τ_body =>
            cases hr : checkCalculusExpr sig Γ ε retCl with
            | error _ => simp [hb, hr] at hOk
            | ok tRet =>
                cases ho : checkCalculusExpr sig Γ ε opCl with
                | error _ => simp [hb, hr, ho] at hOk
                | ok tOp =>
                    simp only [hb, hr, ho] at hOk
                    cases hC1 : (coreTyEq tRet (.arrow τ_body τ₀ ε) &&
                      coreTyEq tOp (.arrow (sig eff).paramTy (.arrow (.arrow (sig eff).retTy τ₀ ε) τ₀ ε) ε))
                    · simp [hC1] at hOk
                    · simp only [hC1, ↓reduceIte, Except.ok.injEq] at hOk
                      subst hOk
                      simp only [Bool.and_eq_true] at hC1
                      have htr := coreTyEq_sound hC1.1; subst htr
                      have hto := coreTyEq_sound hC1.2; subst hto
                      exact .handle hC0.1 hC0.2 (ihb hb) (ihr hr) (iho ho)
  | handleTail eff ε_cl body opCl ihb iho =>
      simp only [checkCalculusExpr] at hOk
      cases hC0 : (IsUserEff eff && ((sig eff).mode == .oneShotTail) &&
        checkFiberHandlerSafe sig ε_cl && checkRowSub ε_cl ε)
      · simp [hC0] at hOk
      · simp only [hC0, ↓reduceIte] at hOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hC0
        cases hb : checkCalculusExpr sig Γ (.extend eff .unit ε) body with
        | error _ => simp [hb] at hOk
        | ok τ_b =>
            cases ho : checkCalculusExpr sig ((sig eff).paramTy :: Γ) ε_cl opCl with
            | error _ => simp [hb, ho] at hOk
            | ok tOp =>
                simp only [hb, ho] at hOk
                cases hC1 : coreTyEq tOp (sig eff).retTy
                · simp [hC1] at hOk
                · simp only [hC1, ↓reduceIte, Except.ok.injEq] at hOk
                  subst hOk
                  have hto := coreTyEq_sound hC1; subst hto
                  exact .handleTail hC0.1.1.1 hC0.1.1.2
                    (checkFiberHandlerSafe_sound hC0.1.2)
                    (checkRowSub_sound hC0.2)
                    (ihb hb) (iho ho)
  | mask eff body ih =>
      simp only [checkCalculusExpr] at hOk
      cases hC0 : (IsUserEff eff && ((sig eff).mode == .control))
      · simp [hC0] at hOk
      · simp only [hC0, ↓reduceIte] at hOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hC0
        cases hd : deleteFirst eff ε with
        | none => simp [hd] at hOk
        | some pair =>
            rcases pair with ⟨p, ε'⟩
            simp only [hd] at hOk
            cases hp : coreTyEq p .unit
            · simp [hp] at hOk
            · simp only [hp, ↓reduceIte] at hOk
              have hpEq := coreTyEq_sound hp; subst hpEq
              have hRem : RemoveRow eff ε .unit ε' := RemoveRow.iff_deleteFirst.mpr hd
              exact .subEff (.equiv (.symm (RowEquiv.from_remove hRem)))
                (.mask hC0.1 hC0.2 (ih hOk))
  | subEff ε₁ inner ih =>
      simp only [checkCalculusExpr] at hOk
      cases hSub : checkRowSub ε₁ ε
      · simp [hSub] at hOk
      · simp only [hSub, ↓reduceIte] at hOk
        exact .subEff (checkRowSub_sound hSub) (ih hOk)
  | conv τ_target inner ih =>
      simp only [checkCalculusExpr] at hOk
      cases hi : checkCalculusExpr sig Γ ε inner with
      | error _ => simp [hi] at hOk
      | ok t₁ =>
          simp only [hi] at hOk
          cases hEq : checkTyEquiv t₁ τ_target
          · simp [hEq] at hOk
          · simp only [hEq, ↓reduceIte, Except.ok.injEq] at hOk
            subst hOk
            exact .conv (checkTyEquiv_sound hEq) (ih hi)

/-- **End-to-End Certified Type Preservation (`checkCalculusExpr_steps_preservation`)**:
    Any closed term certified by `checkCalculusExpr` preserves its `HasType` derivation across
    arbitrarily many small-step reductions. -/
theorem checkCalculusExpr_steps_preservation
    {sig : EffSig} {e : AnnotatedExpr} {e' : CoreExpr} {τ : CoreTy}
    (hCheck : checkCalculusExpr sig [] .empty e = .ok τ)
    (hSteps : Steps e.erase e') :
    HasType sig emptyStore [] .empty e' τ :=
  steps_preservation (checkCalculusExpr_sound hCheck) hSteps

/-- **End-to-End Certified Concurrent Effect Soundness (`checkCalculusExpr_effect_soundness`)**:
    Any closed source program certified by `checkCalculusExpr` never gets stuck, never performs an
    unhandled algebraic effect, and never suffers a Use-After-Scope fault under nondeterministic
    concurrent configuration reduction (`ConfigSteps`). -/
theorem checkCalculusExpr_effect_soundness
    {sig : EffSig} {e : AnnotatedExpr} {cfg : Config} {τ : CoreTy}
    (hSource : NoActiveFrames e.erase = true)
    (hCheck : checkCalculusExpr sig [] .empty e = .ok τ)
    (hSteps : ConfigSteps (initConfig e.erase) cfg) :
    (IsValue cfg.main ∧ ∀ t ∈ cfg.tasks, IsValue t.expr ∧
      ∃ S, HasType sig S [] .empty cfg.main τ) ∨
    ∃ cfg', ConfigStep cfg cfg' :=
  effect_soundness hSource (checkCalculusExpr_sound hCheck) hSteps

/-! ## Part 3: Whole-Program `rowac dump-core` Translation Validator & Universal Kernel Lowering -/

def flattenDumpRow (r : DumpRow DumpTy) : List (String × DumpTy) × Option Int :=
  match r with
  | .empty => ([], none)
  | .var rv => ([], some rv)
  | .extend l t tl =>
      let (rest, tailOpt) := flattenDumpRow tl
      ((l, t) :: rest, tailOpt)

def insertSortedDumpField (item : String × DumpTy) : List (String × DumpTy) → List (String × DumpTy)
  | [] => [item]
  | hd :: tl =>
      if decide (item.1 ≤ hd.1) then
        item :: hd :: tl
      else
        hd :: insertSortedDumpField item tl

def sortDumpRowFields : List (String × DumpTy) → List (String × DumpTy)
  | [] => []
  | hd :: tl => insertSortedDumpField hd (sortDumpRowFields tl)

def canonDumpRowFields (r : DumpRow DumpTy) : List (String × DumpTy) :=
  let (items, _) := flattenDumpRow r
  sortDumpRowFields items

def deleteFirstDumpRow (target : String) : DumpRow DumpTy → Option (DumpTy × DumpRow DumpTy)
  | .empty | .var _ => none
  | .extend l t tl =>
      if l == target then some (t, tl)
      else (deleteFirstDumpRow target tl).map (fun (ft, tl') => (ft, .extend l t tl'))

def applyDumpRecUpdates : DumpRow DumpTy → List (String × DumpTy) → Option (DumpRow DumpTy)
  | rBase, ups => do
      let stripped ← ups.foldlM (fun cur (l, _) => do
          let (_, rest) ← deleteFirstDumpRow l cur
          return rest
        ) rBase
      return ups.foldr (fun (l, ut) acc => .extend l ut acc) stripped

def insertSortedString (item : String) : List String → List String
  | [] => [item]
  | hd :: tl =>
      if decide (item ≤ hd) then item :: hd :: tl
      else hd :: insertSortedString item tl

def sortStrings : List String → List String
  | [] => []
  | hd :: tl => insertSortedString hd (sortStrings tl)

def hasCharPrefix : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | p :: ps, c :: cs => if p == c then hasCharPrefix ps cs else none
  | _ :: _, [] => none

def hasLocalPrefix (l : String) : Bool :=
  match l.toList with
  | 'L' :: 'o' :: 'c' :: 'a' :: 'l' :: '(' :: _ => true
  | _ => false

def isPhantomEffName (l : String) : Bool :=
  l == "St" || l == "AsyncScope" || hasLocalPrefix l

mutual
  def dumpTyEq (fuel : Nat) (t₁ t₂ : DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match t₁, t₂ with
        | .var id₁, .var id₂ => id₁ == id₂
        | .int, .int => true
        | .int64, .int64 => true
        | .float, .float => true
        | .bool, .bool => true
        | .str, .str => true
        | .bytes, .bytes => true
        | .unit, .unit => true
        | .region h₁, .region h₂ => h₁ == h₂
        | .array e₁, .array e₂ => dumpTyEq fuel' e₁ e₂
        | .ref h₁ i₁, .ref h₂ i₂ => dumpTyEq fuel' h₁ h₂ && dumpTyEq fuel' i₁ i₂
        | .enumTy n₁ as₁, .enumTy n₂ as₂ => n₁ == n₂ && dumpTyListEq fuel' as₁ as₂
        | .arrow ps₁ r₁ ef₁, .arrow ps₂ r₂ ef₂ =>
            dumpTyListEq fuel' ps₁ ps₂ && dumpTyEq fuel' r₁ r₂ && dumpEffCompat fuel' ef₁ ef₂
        | .record r₁, .record r₂ => dumpRowEq fuel' r₁ r₂
        | .variant r₁, .variant r₂ => dumpRowEq fuel' r₁ r₂
        | _, _ => false

  def dumpTyListEq (fuel : Nat) (xs ys : List DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match xs, ys with
        | [], [] => true
        | x :: xt, y :: yt => dumpTyEq fuel' x y && dumpTyListEq fuel' xt yt
        | _, _ => false

  def dumpRowEq (fuel : Nat) (r₁ r₂ : DumpRow DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        let (_, tl₁) := flattenDumpRow r₁
        let (_, tl₂) := flattenDumpRow r₂
        let fs₁ := canonDumpRowFields r₁
        let fs₂ := canonDumpRowFields r₂
        tl₁ == tl₂ && fs₁.length == fs₂.length &&
          (fs₁.zip fs₂).all (fun ((l₁, t₁), (l₂, t₂)) => l₁ == l₂ && dumpTyEq fuel' t₁ t₂)

  def dumpEffCompat (fuel : Nat) (ef₁ ef₂ : DumpRow DumpTy) : Bool :=
    let _ := fuel
    let (items₁, tl₁) := flattenDumpRow ef₁
    let (items₂, tl₂) := flattenDumpRow ef₂
    let names₁ := (items₁.map Prod.fst).filter (fun n => !isPhantomEffName n)
    let names₂ := (items₂.map Prod.fst).filter (fun n => !isPhantomEffName n)
    let sub12 := names₁.all (fun n => names₂.contains n || tl₂.isSome)
    let sub21 := names₂.all (fun n => names₁.contains n || tl₁.isSome)
    sub12 && sub21
end

def effCoversLabel (activeEff : DumpRow DumpTy) (lbl : String) : Bool :=
  if isPhantomEffName lbl then
    true
  else
    let (items, tlOpt) := flattenDumpRow activeEff
    items.any (fun (l, _) => l == lbl) || tlOpt.isSome

def effCoversRow (activeEff callEff : DumpRow DumpTy) : Bool :=
  let (items, tlOpt) := flattenDumpRow callEff
  let labelsOk := items.all (fun (l, _) => effCoversLabel activeEff l)
  let tailOk := match tlOpt with
    | none => true
    | some rv =>
        let (_, actTail) := flattenDumpRow activeEff
        actTail == some rv || actTail.isSome
  labelsOk && tailOk

mutual
  def substDumpTy (fuel : Nat) (tm : List (Int × DumpTy)) (rm : List (Int × DumpRow DumpTy)) (t : DumpTy) : DumpTy :=
    match fuel with
    | 0 => t
    | fuel' + 1 =>
        match t with
        | .var id =>
            match tm.find? (fun (k, _) => k == id) with
            | some (_, v) => v
            | none => .var id
        | .array el => .array (substDumpTy fuel' tm rm el)
        | .ref h inn => .ref (substDumpTy fuel' tm rm h) (substDumpTy fuel' tm rm inn)
        | .enumTy n args => .enumTy n (args.map (substDumpTy fuel' tm rm))
        | .arrow ps ret eff =>
            .arrow (ps.map (substDumpTy fuel' tm rm)) (substDumpTy fuel' tm rm ret) (substDumpRow fuel' tm rm eff)
        | .record r => .record (substDumpRow fuel' tm rm r)
        | .variant r => .variant (substDumpRow fuel' tm rm r)
        | other => other

  def substDumpRow (fuel : Nat) (tm : List (Int × DumpTy)) (rm : List (Int × DumpRow DumpTy)) (r : DumpRow DumpTy) : DumpRow DumpTy :=
    match fuel with
    | 0 => r
    | fuel' + 1 =>
        match r with
        | .empty => .empty
        | .var rv =>
            match rm.find? (fun (k, _) => k == rv) with
            | some (_, v) => v
            | none => .var rv
        | .extend l ty tl => .extend l (substDumpTy fuel' tm rm ty) (substDumpRow fuel' tm rm tl)
end

mutual
  def dumpRegionFreeTy (fuel : Nat) (regId : Int) (t : DumpTy) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
        match t with
        | .region h => h != regId
        | .array el => dumpRegionFreeTy fuel' regId el
        | .ref h inn => dumpRegionFreeTy fuel' regId h && dumpRegionFreeTy fuel' regId inn
        | .enumTy _ args => args.all (dumpRegionFreeTy fuel' regId)
        | .arrow ps ret eff =>
            ps.all (dumpRegionFreeTy fuel' regId) &&
            dumpRegionFreeTy fuel' regId ret &&
            dumpRegionFreeRow fuel' regId eff
        | .record r => dumpRegionFreeRow fuel' regId r
        | .variant r => dumpRegionFreeRow fuel' regId r
        | _ => true

  def dumpRegionFreeRow (fuel : Nat) (regId : Int) (r : DumpRow DumpTy) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
        match r with
        | .empty | .var _ => true
        | .extend _ ty tl => dumpRegionFreeTy fuel' regId ty && dumpRegionFreeRow fuel' regId tl
end

structure ValidatorGlobal where
  enums   : List DumpEnumInfo
  effects : List DumpEffectInfo
  traits  : List DumpTraitInfo := []
  impls   : List DumpImplInfo := []
  fns     : List DumpFnDecl

structure ValidatorCtx where
  fnName      : String
  constraints : List DumpConstraint
  locals      : List (String × DumpTy)
  muts        : List (String × DumpTy)
  activeEff   : DumpRow DumpTy
  resumeOpt   : Option (DumpTy × DumpTy)

def dumpExprTy : DumpExpr → DumpTy
  | .lit (.int _) => .int
  | .lit (.int64 _) => .int64
  | .lit (.float _) => .float
  | .lit (.bool _) => .bool
  | .lit (.str _) => .str
  | .lit .unit => .unit
  | .var _ t | .topFn _ _ _ t | .prim _ _ _ t | .letIn _ _ _ _ t
  | .letMut _ _ _ _ t | .mutGet _ t | .ifElse _ _ _ t | .lam _ _ _ t
  | .app _ _ _ t | .recLit _ t | .recUpdate _ _ t | .field _ _ t
  | .variant _ _ t | .enumCtor _ _ _ t | .matchExpr _ _ t
  | .traitCall _ _ _ _ _ _ _ t | .perform _ _ _ t | .handle _ _ _ _ t
  | .resume _ t | .mask _ _ t => t
  | .mutSet _ _ _ => .unit

def isNumericDumpTy : DumpTy → Bool
  | .int | .int64 | .float => true
  | _ => false

def isIntegralDumpTy : DumpTy → Bool
  | .int | .int64 => true
  | _ => false

def isEqPrimDumpTy : DumpTy → Bool
  | .int | .int64 | .float | .bool | .str | .bytes | .unit => true
  | _ => false

def requireAsyncEff (ctx : ValidatorCtx) (op : String) : Except String Unit :=
  if effCoversLabel ctx.activeEff "Async" then .ok ()
  else .error s!"[{ctx.fnName}] channel/async primitive '{op}' requires effect 'Async'"

/-- Exhaustive typed validator for every `PrimOp` in `src/core/ir.rowa` (zero wildcard fallthrough). -/
def checkDumpPrim (ctx : ValidatorCtx) (op : String) (elemTyOpt : Option DumpTy)
    (argTys : List DumpTy) (t : DumpTy) : Except String DumpTy := do
  match op with
  | "runSt" =>
      match argTys with
      | [.arrow [] ret innerEff] =>
          if !dumpTyEq 128 ret t then
            .error s!"[{ctx.fnName}] runSt return type mismatch"
          let (innerItems, _) := flattenDumpRow innerEff
          let stRegs := innerItems.filterMap (fun (l, p) =>
              if l == "St" then
                match p with | .region h => some h | _ => none
              else none
            )
          let escaped := stRegs.any (fun h =>
              !dumpRegionFreeTy 128 h t && !(
                let (outItems, _) := flattenDumpRow ctx.activeEff
                outItems.any (fun (l, p) =>
                    l == "St" && (match p with | .region h' => h' == h | _ => false)
                  )
              )
            )
          if escaped then .error s!"[{ctx.fnName}] runSt Rank-2 region escape detected"
          else .ok ret
      | _ => .error s!"[{ctx.fnName}] runSt expects thunk argument"
  | "refNew" =>
      match argTys, t with
      | [vTy], .ref hTy innerTy =>
          if dumpTyEq 128 vTy innerTy then .ok (.ref hTy innerTy)
          else .error s!"[{ctx.fnName}] refNew inner type mismatch"
      | _, _ => .error s!"[{ctx.fnName}] refNew signature mismatch"
  | "refGet" =>
      match argTys with
      | [.ref _ innerTy] =>
          if dumpTyEq 128 innerTy t then .ok innerTy
          else .error s!"[{ctx.fnName}] refGet return type mismatch"
      | _ => .error s!"[{ctx.fnName}] refGet expects Ref<h, T>"
  | "refSet" =>
      match argTys with
      | [.ref _ innerTy, vTy] =>
          if dumpTyEq 128 innerTy vTy && dumpTyEq 128 t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] refSet type mismatch"
      | _ => .error s!"[{ctx.fnName}] refSet expects (Ref<h, T>, T)"
  | "asyncScope" =>
      match argTys with
      | [.arrow [.enumTy "AsyncScope" [hTy]] ret _] =>
          if !dumpTyEq 128 ret t then
            .error s!"[{ctx.fnName}] asyncScope return type mismatch"
          match hTy with
          | .region h =>
              if !dumpRegionFreeTy 128 h t then
                .error s!"[{ctx.fnName}] asyncScope Rank-2 region escape detected"
              else .ok ret
          | _ => .ok ret
      | _ => .error s!"[{ctx.fnName}] asyncScope expects (AsyncScope<h>) -> T callback"
  | "asyncSpawn" =>
      match argTys, t with
      | [.enumTy "AsyncScope" [h₁], .arrow [] ret _], .enumTy "Task" [h₂, tRet] =>
          if dumpTyEq 128 h₁ h₂ && dumpTyEq 128 ret tRet then .ok (.enumTy "Task" [h₁, ret])
          else .error s!"[{ctx.fnName}] asyncSpawn Task<h, T> mismatch"
      | _, _ => .error s!"[{ctx.fnName}] asyncSpawn expects (AsyncScope<h>, () -> T)"
  | "asyncAwait" =>
      match argTys with
      | [.enumTy "Task" [_, vTy]] =>
          if dumpTyEq 128 vTy t then .ok vTy
          else .error s!"[{ctx.fnName}] asyncAwait return type mismatch"
      | _ => .error s!"[{ctx.fnName}] asyncAwait expects Task<h, T>"
  | "asyncCancel" =>
      match argTys with
      | [.enumTy "Task" [_, _]] =>
          if dumpTyEq 128 t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] asyncCancel must return Unit"
      | _ => .error s!"[{ctx.fnName}] asyncCancel expects Task<h, T>"
  | "asyncRaceIndex" =>
      match argTys with
      | [.enumTy "Task" [h₁, _], .enumTy "Task" [h₂, _]] =>
          if dumpTyEq 128 h₁ h₂ && dumpTyEq 128 t .int then .ok .int
          else .error s!"[{ctx.fnName}] asyncRaceIndex Task region or return mismatch"
      | _ => .error s!"[{ctx.fnName}] asyncRaceIndex expects (Task<h, A>, Task<h, B>)"
  | "asyncSpawnBg" =>
      requireAsyncEff ctx op
      match argTys with
      | [.arrow [] .unit _] =>
          if dumpTyEq 128 t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] asyncSpawnBg must return Unit"
      | _ => .error s!"[{ctx.fnName}] asyncSpawnBg expects () -> Unit"
  -- Unified WasmGC Stream<a> & Future<a> channel primitives
  | "streamNew" =>
      requireAsyncEff ctx op
      if !argTys.isEmpty then
        .error s!"[{ctx.fnName}] streamNew takes 0 arguments"
      match t with
      | .record row =>
          match flattenDumpRow row with
          | (_, some _) => .error s!"[{ctx.fnName}] streamNew must return closed pair record"
          | (_, none) =>
              match canonDumpRowFields row with
              | [("_0", .enumTy "Stream" [e₁]), ("_1", .enumTy "StreamWriter" [e₂])] =>
                  if dumpTyEq 128 e₁ e₂ then .ok t
                  else .error s!"[{ctx.fnName}] streamNew pair element mismatch"
              | _ => .error s!"[{ctx.fnName}] streamNew must return (Stream<a>, StreamWriter<a>)"
      | _ => .error s!"[{ctx.fnName}] streamNew must return tuple record"
  | "streamReadBytes" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Stream" [el], maxB] =>
          if dumpTyEq 128 el .int && dumpTyEq 128 maxB .int && dumpTyEq 128 t .bytes then .ok .bytes
          else .error s!"[{ctx.fnName}] streamReadBytes signature mismatch"
      | _ => .error s!"[{ctx.fnName}] streamReadBytes expects (Stream<Int>, Int)"
  | "streamWriteBytes" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "StreamWriter" [el], bTy] =>
          if dumpTyEq 128 el .int && dumpTyEq 128 bTy .bytes && dumpTyEq 128 t .int then .ok .int
          else .error s!"[{ctx.fnName}] streamWriteBytes signature mismatch"
      | _ => .error s!"[{ctx.fnName}] streamWriteBytes expects (StreamWriter<Int>, Bytes)"
  | "streamReadOne" =>
      requireAsyncEff ctx op
      match argTys, t with
      | [.enumTy "Stream" [e₁]], .enumTy "Opt" [e₂] =>
          if dumpTyEq 128 e₁ e₂ then .ok (.enumTy "Opt" [e₁])
          else .error s!"[{ctx.fnName}] streamReadOne element mismatch"
      | _, _ => .error s!"[{ctx.fnName}] streamReadOne expects Stream<a> -> Opt<a>"
  | "streamWriteOne" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "StreamWriter" [e₁], e₂] =>
          if dumpTyEq 128 e₁ e₂ && dumpTyEq 128 t .bool then .ok .bool
          else .error s!"[{ctx.fnName}] streamWriteOne signature mismatch"
      | _ => .error s!"[{ctx.fnName}] streamWriteOne expects (StreamWriter<a>, a)"
  | "streamDropReadable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Stream" [_]] =>
          if dumpTyEq 128 t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] streamDropReadable must return Unit"
      | _ => .error s!"[{ctx.fnName}] streamDropReadable expects Stream<a>"
  | "streamDropWritable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "StreamWriter" [_]] =>
          if dumpTyEq 128 t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] streamDropWritable must return Unit"
      | _ => .error s!"[{ctx.fnName}] streamDropWritable expects StreamWriter<a>"
  | "futureNew" =>
      requireAsyncEff ctx op
      if !argTys.isEmpty then
        .error s!"[{ctx.fnName}] futureNew takes 0 arguments"
      match t with
      | .record row =>
          match flattenDumpRow row with
          | (_, some _) => .error s!"[{ctx.fnName}] futureNew must return closed pair record"
          | (_, none) =>
              match canonDumpRowFields row with
              | [("_0", .enumTy "Future" [e₁]), ("_1", .enumTy "FutureWriter" [e₂])] =>
                  if dumpTyEq 128 e₁ e₂ then .ok t
                  else .error s!"[{ctx.fnName}] futureNew pair element mismatch"
              | _ => .error s!"[{ctx.fnName}] futureNew must return (Future<a>, FutureWriter<a>)"
      | _ => .error s!"[{ctx.fnName}] futureNew must return tuple record"
  | "futureAwait" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Future" [e₁]] =>
          if dumpTyEq 128 e₁ t then .ok e₁
          else .error s!"[{ctx.fnName}] futureAwait return mismatch"
      | _ => .error s!"[{ctx.fnName}] futureAwait expects Future<a>"
  | "futureWrite" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "FutureWriter" [e₁], e₂] =>
          if dumpTyEq 128 e₁ e₂ && dumpTyEq 128 t .bool then .ok .bool
          else .error s!"[{ctx.fnName}] futureWrite signature mismatch"
      | _ => .error s!"[{ctx.fnName}] futureWrite expects (FutureWriter<a>, a)"
  | "futureDropReadable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Future" [_]] =>
          if dumpTyEq 128 t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] futureDropReadable must return Unit"
      | _ => .error s!"[{ctx.fnName}] futureDropReadable expects Future<a>"
  | "futureDropWritable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "FutureWriter" [_]] =>
          if dumpTyEq 128 t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] futureDropWritable must return Unit"
      | _ => .error s!"[{ctx.fnName}] futureDropWritable expects FutureWriter<a>"
  -- Arrays & Bytes & Strings
  | "arrLit" =>
      match t with
      | .array el =>
          let elemOk := match elemTyOpt with
            | some et => dumpTyEq 128 et el
            | none => true
          if elemOk && argTys.all (fun aty => dumpTyEq 128 aty el) then .ok (.array el)
          else .error s!"[{ctx.fnName}] arrLit element type mismatch"
      | _ => .error s!"[{ctx.fnName}] arrLit must have Array<T> type"
  | "arrGet" =>
      match argTys with
      | [.array el, idxTy] =>
          if dumpTyEq 128 idxTy .int && dumpTyEq 128 el t then .ok el
          else .error s!"[{ctx.fnName}] arrGet signature mismatch"
      | _ => .error s!"[{ctx.fnName}] arrGet expects (Array<T>, Int)"
  | "arrLen" =>
      match argTys with
      | [.array _] =>
          if dumpTyEq 128 t .int then .ok .int
          else .error s!"[{ctx.fnName}] arrLen must return Int"
      | _ => .error s!"[{ctx.fnName}] arrLen expects Array<T>"
  | "arrPush" =>
      match argTys with
      | [.array el, vTy] =>
          if dumpTyEq 128 el vTy && dumpTyEq 128 (.array el) t then .ok (.array el)
          else .error s!"[{ctx.fnName}] arrPush signature mismatch"
      | _ => .error s!"[{ctx.fnName}] arrPush expects (Array<T>, T)"
  | "arrSet" =>
      match argTys with
      | [.array el, idxTy, vTy] =>
          if dumpTyEq 128 idxTy .int && dumpTyEq 128 el vTy && dumpTyEq 128 (.array el) t then .ok (.array el)
          else .error s!"[{ctx.fnName}] arrSet signature mismatch"
      | _ => .error s!"[{ctx.fnName}] arrSet expects (Array<T>, Int, T)"
  | "bytesFromArray" =>
      if dumpTyListEq 128 argTys [.array .int] && dumpTyEq 128 t .bytes then .ok .bytes
      else .error s!"[{ctx.fnName}] bytesFromArray signature mismatch"
  | "bytesToArray" =>
      if dumpTyListEq 128 argTys [.bytes] && dumpTyEq 128 t (.array .int) then .ok (.array .int)
      else .error s!"[{ctx.fnName}] bytesToArray signature mismatch"
  | "bytesLen" =>
      if dumpTyListEq 128 argTys [.bytes] && dumpTyEq 128 t .int then .ok .int
      else .error s!"[{ctx.fnName}] bytesLen signature mismatch"
  | "bytesGet" =>
      if dumpTyListEq 128 argTys [.bytes, .int] && dumpTyEq 128 t .int then .ok .int
      else .error s!"[{ctx.fnName}] bytesGet signature mismatch"
  | "strToBytes" =>
      if dumpTyListEq 128 argTys [.str] && dumpTyEq 128 t .bytes then .ok .bytes
      else .error s!"[{ctx.fnName}] strToBytes signature mismatch"
  | "bytesToStr" =>
      if dumpTyListEq 128 argTys [.bytes] && dumpTyEq 128 t .str then .ok .str
      else .error s!"[{ctx.fnName}] bytesToStr signature mismatch"
  | "strLen" =>
      if dumpTyListEq 128 argTys [.str] && dumpTyEq 128 t .int then .ok .int
      else .error s!"[{ctx.fnName}] strLen signature mismatch"
  | "strEq" =>
      if dumpTyListEq 128 argTys [.str, .str] && dumpTyEq 128 t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] strEq signature mismatch"
  | "strByteAt" =>
      if dumpTyListEq 128 argTys [.str, .int] && dumpTyEq 128 t .int then .ok .int
      else .error s!"[{ctx.fnName}] strByteAt signature mismatch"
  | "strSlice" =>
      if dumpTyListEq 128 argTys [.str, .int, .int] && dumpTyEq 128 t .str then .ok .str
      else .error s!"[{ctx.fnName}] strSlice signature mismatch"
  | "strFromByte" =>
      if dumpTyListEq 128 argTys [.int] && dumpTyEq 128 t .str then .ok .str
      else .error s!"[{ctx.fnName}] strFromByte signature mismatch"
  | "strConcat" =>
      if dumpTyListEq 128 argTys [.str, .str] && dumpTyEq 128 t .str then .ok .str
      else .error s!"[{ctx.fnName}] strConcat signature mismatch"
  -- Numeric conversions, unary & binary arithmetic/comparison/logical ops
  | "intToStr" =>
      if dumpTyListEq 128 argTys [.int] && dumpTyEq 128 t .str then .ok .str
      else .error s!"[{ctx.fnName}] intToStr signature mismatch"
  | "int64ToStr" =>
      if dumpTyListEq 128 argTys [.int64] && dumpTyEq 128 t .str then .ok .str
      else .error s!"[{ctx.fnName}] int64ToStr signature mismatch"
  | "intToInt64" =>
      if dumpTyListEq 128 argTys [.int] && dumpTyEq 128 t .int64 then .ok .int64
      else .error s!"[{ctx.fnName}] intToInt64 signature mismatch"
  | "int64ToInt" =>
      if dumpTyListEq 128 argTys [.int64] && dumpTyEq 128 t .int then .ok .int
      else .error s!"[{ctx.fnName}] int64ToInt signature mismatch"
  | "intToFloat" =>
      if dumpTyListEq 128 argTys [.int] && dumpTyEq 128 t .float then .ok .float
      else .error s!"[{ctx.fnName}] intToFloat signature mismatch"
  | "int64ToFloat" =>
      if dumpTyListEq 128 argTys [.int64] && dumpTyEq 128 t .float then .ok .float
      else .error s!"[{ctx.fnName}] int64ToFloat signature mismatch"
  | "floatToInt" =>
      if dumpTyListEq 128 argTys [.float] && dumpTyEq 128 t .int then .ok .int
      else .error s!"[{ctx.fnName}] floatToInt signature mismatch"
  | "floatToInt64" =>
      if dumpTyListEq 128 argTys [.float] && dumpTyEq 128 t .int64 then .ok .int64
      else .error s!"[{ctx.fnName}] floatToInt64 signature mismatch"
  | "floatToBits" =>
      if dumpTyListEq 128 argTys [.float] && dumpTyEq 128 t .int64 then .ok .int64
      else .error s!"[{ctx.fnName}] floatToBits signature mismatch"
  | "floatFromBits" =>
      if dumpTyListEq 128 argTys [.int64] && dumpTyEq 128 t .float then .ok .float
      else .error s!"[{ctx.fnName}] floatFromBits signature mismatch"
  | "floatAbs" | "floatSqrt" | "floatFloor" | "floatCeil" | "floatTrunc" =>
      if dumpTyListEq 128 argTys [.float] && dumpTyEq 128 t .float then .ok .float
      else .error s!"[{ctx.fnName}] {op} signature mismatch"
  | "neg" =>
      match argTys with
      | [a] =>
          if isNumericDumpTy a && dumpTyEq 128 a t then .ok a
          else .error s!"[{ctx.fnName}] neg type mismatch"
      | _ => .error s!"[{ctx.fnName}] neg arity mismatch"
  | "not" =>
      if dumpTyListEq 128 argTys [.bool] && dumpTyEq 128 t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] not expects Bool"
  | "and" | "or" =>
      if dumpTyListEq 128 argTys [.bool, .bool] && dumpTyEq 128 t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] {op} expects (Bool, Bool) -> Bool"
  | "add" | "sub" | "mul" | "div" =>
      match argTys with
      | [a, b] =>
          if isNumericDumpTy a && dumpTyEq 128 a b && dumpTyEq 128 a t then .ok a
          else .error s!"[{ctx.fnName}] {op} numeric operand mismatch"
      | _ => .error s!"[{ctx.fnName}] {op} expects 2 numeric arguments"
  | "mod" | "bitAnd" | "bitOr" | "bitXor" | "shl" | "shrU" =>
      match argTys with
      | [a, b] =>
          if isIntegralDumpTy a && dumpTyEq 128 a b && dumpTyEq 128 a t then .ok a
          else .error s!"[{ctx.fnName}] {op} integral operand mismatch"
      | _ => .error s!"[{ctx.fnName}] {op} expects 2 integral arguments"
  | "lt" | "le" | "gt" | "ge" =>
      match argTys with
      | [a, b] =>
          if isNumericDumpTy a && dumpTyEq 128 a b && dumpTyEq 128 t .bool then .ok .bool
          else .error s!"[{ctx.fnName}] {op} numeric comparison operand mismatch"
      | _ => .error s!"[{ctx.fnName}] {op} expects 2 numeric arguments"
  | "eq" | "neq" =>
      match argTys with
      | [a, b] =>
          if isEqPrimDumpTy a && dumpTyEq 128 a b && dumpTyEq 128 t .bool then .ok .bool
          else .error s!"[{ctx.fnName}] {op} scalar equality operand mismatch"
      | _ => .error s!"[{ctx.fnName}] {op} expects 2 scalar arguments"
  | other =>
      .error s!"[{ctx.fnName}] unknown PrimOp '{other}'"

def extractFirstDumpField (target : String) : List (String × DumpTy) → Option (DumpTy × List (String × DumpTy))
  | [] => none
  | (l, t) :: rest =>
      if l == target then some (t, rest)
      else (extractFirstDumpField target rest).map (fun (ft, rem) => (ft, (l, t) :: rem))

def rebuildDumpRow (fields : List (String × DumpTy)) (tlOpt : Option Int) : DumpRow DumpTy :=
  let base : DumpRow DumpTy := match tlOpt with | some rv => .var rv | none => .empty
  fields.foldr (fun (l, t) acc => .extend l t acc) base

def stripPhantomDumpRow (r : DumpRow DumpTy) : DumpRow DumpTy :=
  let (items, tlOpt) := flattenDumpRow r
  rebuildDumpRow (items.filter (fun (l, _) => !isPhantomEffName l)) tlOpt

abbrev SchemeSubst := List (Int × DumpTy) × List (Int × DumpRow DumpTy)

mutual
  def unifySchemeTy (fuel : Nat) (flexTvs flexRvs : List Int)
      (patTy actualTy : DumpTy) (st : SchemeSubst) : Except String SchemeSubst :=
    match fuel with
    | 0 => .error "unifySchemeTy: fuel exhausted"
    | fuel' + 1 =>
        match patTy with
        | .var v =>
            match st.1.find? (fun (k, _) => k == v) with
            | some (_, boundTy) =>
                if dumpTyEq 128 boundTy actualTy then .ok st
                else .error s!"schematic type variable {v} mismatch"
            | none =>
                if flexTvs.contains v then .ok ((v, actualTy) :: st.1, st.2)
                else if dumpTyEq 128 (.var v) actualTy then .ok st
                else .error s!"rigid type variable {v} mismatch"
        | .int => if dumpTyEq 128 .int actualTy then .ok st else .error "expected Int"
        | .int64 => if dumpTyEq 128 .int64 actualTy then .ok st else .error "expected Int64"
        | .float => if dumpTyEq 128 .float actualTy then .ok st else .error "expected Float"
        | .bool => if dumpTyEq 128 .bool actualTy then .ok st else .error "expected Bool"
        | .str => if dumpTyEq 128 .str actualTy then .ok st else .error "expected String"
        | .bytes => if dumpTyEq 128 .bytes actualTy then .ok st else .error "expected Bytes"
        | .unit => if dumpTyEq 128 .unit actualTy then .ok st else .error "expected Unit"
        | .region h => if dumpTyEq 128 (.region h) actualTy then .ok st else .error "region mismatch"
        | .array pEl =>
            match actualTy with
            | .array aEl => unifySchemeTy fuel' flexTvs flexRvs pEl aEl st
            | _ => .error "expected Array"
        | .ref pH pEl =>
            match actualTy with
            | .ref aH aEl => do
                let st1 ← unifySchemeTy fuel' flexTvs flexRvs pH aH st
                unifySchemeTy fuel' flexTvs flexRvs pEl aEl st1
            | _ => .error "expected Ref"
        | .enumTy pNm pArgs =>
            match actualTy with
            | .enumTy aNm aArgs =>
                if pNm == aNm && pArgs.length == aArgs.length then
                  unifySchemeTys fuel' flexTvs flexRvs pArgs aArgs st
                else .error s!"expected enum {pNm}"
            | _ => .error s!"expected enum {pNm}"
        | .arrow pPs pRet pEff =>
            match actualTy with
            | .arrow aPs aRet aEff => do
                if pPs.length != aPs.length then
                  .error "arrow parameter count mismatch"
                let st1 ← unifySchemeTys fuel' flexTvs flexRvs pPs aPs st
                let st2 ← unifySchemeTy fuel' flexTvs flexRvs pRet aRet st1
                unifySchemeRow fuel' true flexTvs flexRvs (stripPhantomDumpRow pEff) (stripPhantomDumpRow aEff) st2
            | _ => .error "expected arrow type"
        | .record pRow =>
            match actualTy with
            | .record aRow => unifySchemeRow fuel' false flexTvs flexRvs pRow aRow st
            | _ => .error "expected record type"
        | .variant pRow =>
            match actualTy with
            | .variant aRow => unifySchemeRow fuel' false flexTvs flexRvs pRow aRow st
            | _ => .error "expected variant type"

  def unifySchemeTys (fuel : Nat) (flexTvs flexRvs : List Int)
      (pats actuals : List DumpTy) (st : SchemeSubst) : Except String SchemeSubst :=
    match fuel with
    | 0 => .error "unifySchemeTys: fuel exhausted"
    | fuel' + 1 =>
        match pats, actuals with
        | [], [] => .ok st
        | p :: ps, a :: as => do
            let st1 ← unifySchemeTy fuel' flexTvs flexRvs p a st
            unifySchemeTys fuel' flexTvs flexRvs ps as st1
        | _, _ => .error "schematic type list length mismatch"

  def unifySchemeRow (fuel : Nat) (isEff : Bool) (flexTvs flexRvs : List Int)
      (patRow actualRow : DumpRow DumpTy) (st : SchemeSubst) : Except String SchemeSubst :=
    match fuel with
    | 0 => .error "unifySchemeRow: fuel exhausted"
    | fuel' + 1 => do
        let (pFields, pTail) := flattenDumpRow patRow
        let (aFields, aTail) := flattenDumpRow actualRow
        let (st1, remA) ← pFields.foldlM (fun (curSt, curA) (l, pFt) => do
            match extractFirstDumpField l curA with
            | some (aFt, nextA) =>
                let nextSt ← unifySchemeTy fuel' flexTvs flexRvs pFt aFt curSt
                return (nextSt, nextA)
            | none => .error s!"missing row label '{l}'"
          ) (st, aFields)
        let remRow := rebuildDumpRow remA aTail
        match pTail with
        | none =>
            if isEff then
              if dumpEffCompat 128 (substDumpRow 128 st1.1 st1.2 patRow) actualRow then .ok st1
              else .error "closed effect row mismatch"
            else if remA.isEmpty && aTail.isNone then .ok st1
            else .error "unexpected extra fields in closed row"
        | some rv =>
            match st1.2.find? (fun (k, _) => k == rv) with
            | some (_, boundRow) =>
                let ok := if isEff then dumpEffCompat 128 boundRow remRow else dumpRowEq 128 boundRow remRow
                if ok then .ok st1 else .error s!"schematic row variable {rv} mismatch"
            | none =>
                if flexRvs.contains rv then .ok (st1.1, (rv, remRow) :: st1.2)
                else if remA.isEmpty && aTail == some rv then .ok st1
                else .error s!"rigid row variable {rv} mismatch"
end

def verifyPerformAgainstDecl (g : ValidatorGlobal) (ctx : ValidatorCtx)
    (ef op : String) (argTys : List DumpTy) (t : DumpTy) : Except String Unit := do
  if !effCoversLabel ctx.activeEff ef then
    .error s!"[{ctx.fnName}] unhandled effect '{ef}.{op}' at perform"
  let eInfo ← match g.effects.find? (fun e => e.name == ef) with
    | some i => .ok i
    | none => .error s!"[{ctx.fnName}] unknown effect '{ef}'"
  let opInfo ← match eInfo.ops.find? (fun o => o.name == op) with
    | some o => .ok o
    | none => .error s!"[{ctx.fnName}] unknown operation '{ef}.{op}'"
  if opInfo.params.length != argTys.length then
    .error s!"[{ctx.fnName}] perform '{ef}.{op}' arity mismatch"
  let (actItems, actTail) := flattenDumpRow ctx.activeEff
  let (initTm, extraFlex) ← match actItems.find? (fun (l, _) => l == ef) with
    | some (_, payTy) =>
        if eInfo.tyParams.isEmpty then
          if dumpTyEq 128 payTy .unit then .ok ([], [])
          else .error s!"[{ctx.fnName}] effect '{ef}' takes 0 type arguments, got payload"
        else
          match payTy with
          | .enumTy "$args" effArgs =>
              if effArgs.length == eInfo.tyParams.length then
                .ok (eInfo.tyParams.zip effArgs, [])
              else .error s!"[{ctx.fnName}] effect '{ef}' type argument count mismatch"
          | _ => .error s!"[{ctx.fnName}] parameterized effect '{ef}' missing $args payload"
    | none =>
        if actTail.isSome then .ok ([], eInfo.tyParams)
        else .error s!"[{ctx.fnName}] effect '{ef}' absent from closed active effect row"
  let _ ← unifySchemeTys 128 (extraFlex ++ opInfo.tyVars) opInfo.rowVars
    (opInfo.params ++ [opInfo.ret]) (argTys ++ [t]) (initTm, [])
  return ()

def verifyHandleClausesAndPayloads (g : ValidatorGlobal) (fnName : String)
    (handled : List String)
    (clauses : List (String × String × List (String × DumpTy) × DumpTy × DumpExpr)) :
    Except String (List (String × DumpTy)) := do
  if clauses.isEmpty then
    .error s!"[{fnName}] handle must have at least one clause"
  if clauses.any (fun (ce, _, _, _, _) => !handled.contains ce) then
    .error s!"[{fnName}] handler clause references effect outside handled list"
  handled.mapM (fun en => do
      let eInfo ← match g.effects.find? (fun e => e.name == en) with
        | some i => .ok i
        | none => .error s!"[{fnName}] handle references unknown effect '{en}'"
      let _ ← eInfo.ops.mapM (fun op => do
          if clauses.any (fun (ce, co, _, _, _) => ce == en && co == op.name) then .ok ()
          else .error s!"[{fnName}] handler for '{en}' missing clause '{op.name}'"
        )
      let effClauses := clauses.filter (fun (ce, _, _, _, _) => ce == en)
      let effTm ← effClauses.foldlM (fun curEffTm (_, on, ps, ort, _) => do
          let opInfo ← match eInfo.ops.find? (fun o => o.name == on) with
            | some o => .ok o
            | none => .error s!"[{fnName}] handler for '{en}' has unknown operation '{on}'"
          if ps.length != opInfo.params.length then
            .error s!"[{fnName}] handler clause '{en}.{on}' arity mismatch"
          let opRigidTm := (opInfo.tyVars.zipIdx).map (fun (tv, i) => (tv, DumpTy.var (-100 - Int.ofNat i)))
          let opRigidRm := (opInfo.rowVars.zipIdx).map (fun (rv, j) => (rv, DumpRow.var (-100 - Int.ofNat j)))
          let (tmOut, _) ← unifySchemeTys 128 eInfo.tyParams []
            (opInfo.params ++ [opInfo.ret]) (ps.map Prod.snd ++ [ort])
            (curEffTm ++ opRigidTm, opRigidRm)
          return tmOut.filter (fun (k, _) => eInfo.tyParams.contains k)
        ) ([] : List (Int × DumpTy))
      let payload : DumpTy :=
        if eInfo.tyParams.isEmpty then .unit
        else .enumTy "$args" (eInfo.tyParams.map (fun tv =>
            match effTm.find? (fun (k, _) => k == tv) with
            | some (_, bTy) => bTy
            | none => .unit
          ))
      return (en, payload)
    )

def verifyTraitCallAgainstDecl (g : ValidatorGlobal) (ctx : ValidatorCtx)
    (tr mn : String) (selfTy : DumpTy) (extraTys : List DumpTy) (rowArgs : List (DumpRow DumpTy))
    (argTys : List DumpTy) (ef : DumpRow DumpTy) (t : DumpTy) :
    Except String (List DumpTy × DumpTy × DumpRow DumpTy) := do
  if !effCoversRow ctx.activeEff ef then
    .error s!"[{ctx.fnName}] traitCall '{tr}.{mn}' effect not covered"
  let _ ← match selfTy with
    | .var tv =>
        if ctx.constraints.any (fun c => c.tyVar == tv && c.traitName == tr) then .ok ()
        else .error s!"[{ctx.fnName}] unresolved traitCall '{tr}.{mn}' on unconstrained type variable {tv}"
    | _ => .ok ()
  let trInfo ← match g.traits.find? (fun ti => ti.name == tr) with
    | some ti => .ok ti
    | none => .error s!"[{ctx.fnName}] unknown trait '{tr}' in traitCall"
  let mInfo ← match trInfo.methods.find? (fun mi => mi.name == mn) with
    | some mi => .ok mi
    | none => .error s!"[{ctx.fnName}] unknown method '{tr}.{mn}' in traitCall"
  if extraTys.length != mInfo.extraTyVars.length || rowArgs.length != mInfo.rowVars.length ||
     argTys.length != mInfo.params.length then
    .error s!"[{ctx.fnName}] traitCall '{tr}.{mn}' quantifier or argument arity mismatch"
  let tm := (mInfo.selfTyVar, selfTy) :: (mInfo.extraTyVars.zip extraTys)
  let rm := mInfo.rowVars.zip rowArgs
  let expParams := mInfo.params.map (substDumpTy 128 tm rm)
  let expRet := substDumpTy 128 tm rm mInfo.ret
  let expEff := substDumpRow 128 tm rm mInfo.eff
  if !dumpTyListEq 128 argTys expParams then
    .error s!"[{ctx.fnName}] traitCall '{tr}.{mn}' argument types mismatch"
  if !dumpTyEq 128 expRet t then
    .error s!"[{ctx.fnName}] traitCall '{tr}.{mn}' return type mismatch"
  if !effCoversRow ctx.activeEff expEff then
    .error s!"[{ctx.fnName}] traitCall '{tr}.{mn}' declared method effect not covered"
  return (expParams, expRet, expEff)

def checkDumpPat (fuel : Nat) (g : ValidatorGlobal) (scrTy : DumpTy) (pat : DumpPat) :
    Except String (List (String × DumpTy)) :=
  match fuel with
  | 0 => .error "checkDumpPat: fuel exhausted"
  | fuel' + 1 =>
      match pat with
      | .wild pt =>
          if dumpTyEq 128 pt scrTy then .ok []
          else .error "wild pattern type mismatch"
      | .var x pt =>
          if dumpTyEq 128 pt scrTy then .ok [(x, pt)]
          else .error s!"var pattern '{x}' type mismatch"
      | .lit l =>
          let lt := dumpExprTy (.lit l)
          if dumpTyEq 128 lt scrTy then .ok []
          else .error "literal pattern type mismatch"
      | .record rt fs => do
          if !dumpTyEq 128 rt scrTy then
            .error "record pattern type mismatch"
          let row ← match rt with
            | .record r => .ok r
            | _ => .error "record pattern on non-record type"
          let rowFields := canonDumpRowFields row
          fs.foldlM (fun acc (lbl, sub, ft) => do
              match rowFields.find? (fun (l, _) => l == lbl) with
              | none => .error s!"record pattern missing field '{lbl}'"
              | some (_, rft) =>
                  if !dumpTyEq 128 ft rft then
                    .error s!"record pattern field '{lbl}' type mismatch"
                  let subBinds ← checkDumpPat fuel' g ft sub
                  return acc ++ subBinds
            ) []
      | .variant vt ctor sub pt => do
          if !dumpTyEq 128 vt scrTy then
            .error "variant pattern type mismatch"
          match vt with
          | .variant row =>
              let cases := canonDumpRowFields row
              match cases.find? (fun (l, _) => l == ctor) with
              | none => .error s!"variant pattern constructor '{ctor}' absent from row"
              | some (_, cpt) =>
                  if !dumpTyEq 128 pt cpt then
                    .error s!"variant pattern '{ctor}' payload type mismatch"
                  checkDumpPat fuel' g pt sub
          | _ => .error "variant pattern on non-variant type"
      | .enumPat et en cn subs => do
          if !dumpTyEq 128 et scrTy then
            .error "enum pattern type mismatch"
          let tyArgs ← match et with
            | .enumTy nm as =>
                if nm == en then .ok as else .error s!"enum pattern name '{en}' vs '{nm}'"
            | _ => .error "enum pattern on non-enum type"
          let eInfo ← match g.enums.find? (fun e => e.name == en) with
            | some i => .ok i
            | none => .error s!"unknown enum '{en}' in pattern"
          let cInfo ← match eInfo.ctors.find? (fun c => c.name == cn) with
            | some c => .ok c
            | none => .error s!"unknown constructor '{en}.{cn}' in pattern"
          if cInfo.fields.length != subs.length || eInfo.tyVars.length != tyArgs.length then
            .error s!"enum pattern '{en}.{cn}' arity mismatch"
          let tm := eInfo.tyVars.zip tyArgs
          (cInfo.fields.zip subs).foldlM (fun acc (cft, (subP, pft)) => do
              let expFt := substDumpTy 128 tm [] cft
              if !dumpTyEq 128 expFt pft then
                .error s!"enum pattern '{en}.{cn}' field type mismatch"
              let b ← checkDumpPat fuel' g pft subP
              return acc ++ b
            ) []
      | .orPat p₁ p₂ t => do
          if !dumpTyEq 128 t scrTy then
            .error "or-pattern type mismatch"
          let b₁ ← checkDumpPat fuel' g scrTy p₁
          let b₂ ← checkDumpPat fuel' g scrTy p₂
          let sameBinds :=
            b₁.length == b₂.length &&
            b₁.all (fun (n₁, t₁) =>
              match b₂.find? (fun (n₂, _) => n₁ == n₂) with
              | some (_, t₂) => dumpTyEq 128 t₁ t₂
              | none => false)
          if !sameBinds then
            .error "or-pattern branch bindings mismatch"
          return b₁

def checkDumpExpr (fuel : Nat) (g : ValidatorGlobal) (ctx : ValidatorCtx) (expr : DumpExpr) :
    Except String DumpTy :=
  match fuel with
  | 0 => .error s!"[{ctx.fnName}] checkDumpExpr: fuel exhausted"
  | fuel' + 1 =>
      match expr with
      | .lit l => .ok (dumpExprTy (.lit l))
      | .var x t =>
          match ctx.locals.find? (fun (k, _) => k == x) with
          | some (_, lt) =>
              if dumpTyEq 128 lt t then .ok lt
              else .error s!"[{ctx.fnName}] local var '{x}' type mismatch"
          | none => .error s!"[{ctx.fnName}] unbound local variable '{x}'"
      | .mutGet x t =>
          match ctx.muts.find? (fun (k, _) => k == x) with
          | some (_, mt) =>
              if dumpTyEq 128 mt t then .ok mt
              else .error s!"[{ctx.fnName}] mutGet '{x}' type mismatch"
          | none => .error s!"[{ctx.fnName}] unbound mutable variable '{x}'"
      | .mutSet x v vt => do
          let mt ← match ctx.muts.find? (fun (k, _) => k == x) with
            | some (_, mt) => .ok mt
            | none => .error s!"[{ctx.fnName}] unbound mutable variable '{x}' in mutSet"
          let tv ← checkDumpExpr fuel' g ctx v
          if dumpTyEq 128 mt vt && dumpTyEq 128 tv vt then .ok .unit
          else .error s!"[{ctx.fnName}] mutSet '{x}' type mismatch"
      | .topFn nm ts rs t => do
          let decl ← match g.fns.find? (fun f => f.name == nm) with
            | some d => .ok d
            | none => .error s!"[{ctx.fnName}] unknown topFn '{nm}'"
          if ts.length != decl.tyVars.length || rs.length != decl.rowVars.length then
            .error s!"[{ctx.fnName}] topFn '{nm}' quantifier arity mismatch"
          let tm := decl.tyVars.zip ts
          let rm := decl.rowVars.zip rs
          let expArrow := DumpTy.arrow
            (decl.params.map (fun (_, pt) => substDumpTy 128 tm rm pt))
            (substDumpTy 128 tm rm decl.ret)
            (substDumpRow 128 tm rm decl.eff)
          if dumpTyEq 128 expArrow t then .ok expArrow
          else .error s!"[{ctx.fnName}] topFn '{nm}' instantiated signature mismatch"
      | .prim op elOpt args t => do
          let argTys ← args.mapM (checkDumpExpr fuel' g ctx)
          checkDumpPrim ctx op elOpt argTys t
      | .letIn x v vt b t => do
          let tv ← checkDumpExpr fuel' g ctx v
          if !dumpTyEq 128 tv vt then
            .error s!"[{ctx.fnName}] let '{x}' initializer type mismatch"
          let tb ← checkDumpExpr fuel' g { ctx with locals := (x, vt) :: ctx.locals } b
          if dumpTyEq 128 tb t then .ok tb
          else .error s!"[{ctx.fnName}] let '{x}' body type mismatch"
      | .letMut x v vt b t => do
          let tv ← checkDumpExpr fuel' g ctx v
          if !dumpTyEq 128 tv vt then
            .error s!"[{ctx.fnName}] letMut '{x}' initializer type mismatch"
          let tb ← checkDumpExpr fuel' g { ctx with muts := (x, vt) :: ctx.muts } b
          if dumpTyEq 128 tb t then .ok tb
          else .error s!"[{ctx.fnName}] letMut '{x}' body type mismatch"
      | .ifElse c tb eb t => do
          let tc ← checkDumpExpr fuel' g ctx c
          let t1 ← checkDumpExpr fuel' g ctx tb
          let t2 ← checkDumpExpr fuel' g ctx eb
          if dumpTyEq 128 tc .bool && dumpTyEq 128 t1 t && dumpTyEq 128 t2 t then .ok t1
          else .error s!"[{ctx.fnName}] if branch or condition type mismatch"
      | .lam ps b eff t => do
          let tb ← checkDumpExpr fuel' g {
              ctx with
              locals := ps.reverse ++ ctx.locals
              activeEff := eff
            } b
          let arrowTy := DumpTy.arrow (ps.map Prod.snd) tb eff
          if dumpTyEq 128 arrowTy t then .ok arrowTy
          else .error s!"[{ctx.fnName}] lam signature mismatch"
      | .app f args eff t => do
          let tf ← checkDumpExpr fuel' g ctx f
          let tArgs ← args.mapM (checkDumpExpr fuel' g ctx)
          match tf with
          | .arrow ps ret fnEff =>
              if !dumpTyListEq 128 ps tArgs || !dumpTyEq 128 ret t then
                .error s!"[{ctx.fnName}] app argument or return type mismatch"
              if !effCoversRow ctx.activeEff fnEff || !effCoversRow ctx.activeEff eff then
                .error s!"[{ctx.fnName}] app effect row not covered by active effect row"
              .ok ret
          | _ => .error s!"[{ctx.fnName}] app callee is not an arrow"
      | .recLit fs t => do
          let fTys ← fs.mapM (fun (l, e) => do return (l, ← checkDumpExpr fuel' g ctx e))
          let builtRow := fTys.foldr (fun (l, ft) acc => DumpRow.extend l ft acc) DumpRow.empty
          if dumpTyEq 128 (.record builtRow) t then .ok (.record builtRow)
          else .error s!"[{ctx.fnName}] recLit type mismatch"
      | .recUpdate base ups t => do
          let tb ← checkDumpExpr fuel' g ctx base
          let upTys ← ups.mapM (fun (l, e) => do return (l, ← checkDumpExpr fuel' g ctx e))
          match tb, t with
          | .record rBase, .record rOut =>
              match applyDumpRecUpdates rBase upTys with
              | some expRow =>
                  if dumpRowEq 128 expRow rOut then .ok (.record expRow)
                  else .error s!"[{ctx.fnName}] recUpdate row mismatch against base record"
              | none => .error s!"[{ctx.fnName}] recUpdate updates missing field in base record"
          | _, _ => .error s!"[{ctx.fnName}] recUpdate expects record types"
      | .field tg lbl t => do
          let tTg ← checkDumpExpr fuel' g ctx tg
          match tTg with
          | .record row =>
              match deleteFirstDumpRow lbl row with
              | some (ft, _) =>
                  if dumpTyEq 128 ft t then .ok ft
                  else .error s!"[{ctx.fnName}] field '{lbl}' type mismatch"
              | none => .error s!"[{ctx.fnName}] missing field '{lbl}' in record"
          | _ => .error s!"[{ctx.fnName}] field projection on non-record"
      | .variant ctor p t => do
          let tp ← checkDumpExpr fuel' g ctx p
          match t with
          | .variant row =>
              match deleteFirstDumpRow ctor row with
              | some (cpt, _) =>
                  if dumpTyEq 128 tp cpt then .ok t
                  else .error s!"[{ctx.fnName}] variant '{ctor}' payload mismatch"
              | none => .error s!"[{ctx.fnName}] variant '{ctor}' absent from row"
          | _ => .error s!"[{ctx.fnName}] variant injection expects variant type"
      | .enumCtor en cn args t => do
          let tArgs ← args.mapM (checkDumpExpr fuel' g ctx)
          let tyArgs ← match t with
            | .enumTy nm as =>
                if nm == en then .ok as else .error s!"[{ctx.fnName}] enumCtor '{en}' vs '{nm}'"
            | _ => .error s!"[{ctx.fnName}] enumCtor expects enum type"
          let eInfo ← match g.enums.find? (fun e => e.name == en) with
            | some i => .ok i
            | none => .error s!"[{ctx.fnName}] unknown enum '{en}'"
          let cInfo ← match eInfo.ctors.find? (fun c => c.name == cn) with
            | some c => .ok c
            | none => .error s!"[{ctx.fnName}] unknown constructor '{en}.{cn}'"
          if tyArgs.length != eInfo.tyVars.length || args.length != cInfo.fields.length then
            .error s!"[{ctx.fnName}] enumCtor '{en}.{cn}' arity mismatch"
          let tm := eInfo.tyVars.zip tyArgs
          let expFields := cInfo.fields.map (substDumpTy 128 tm [])
          if dumpTyListEq 128 expFields tArgs then .ok (.enumTy en tyArgs)
          else .error s!"[{ctx.fnName}] enumCtor '{en}.{cn}' field types mismatch"
      | .matchExpr scr arms t => do
          if arms.isEmpty then
            .error s!"[{ctx.fnName}] match must have at least one arm"
          let tScr ← checkDumpExpr fuel' g ctx scr
          let _ ← arms.mapM (fun (pat, gOpt, body) => do
              let binds ← checkDumpPat 128 g tScr pat
              let armCtx := { ctx with locals := binds.reverse ++ ctx.locals }
              match gOpt with
              | some ge =>
                  let tg ← checkDumpExpr fuel' g armCtx ge
                  if !dumpTyEq 128 tg .bool then
                    throw s!"[{ctx.fnName}] match guard must be Bool"
              | none => pure ()
              let tb ← checkDumpExpr fuel' g armCtx body
              if !dumpTyEq 128 tb t then
                throw s!"[{ctx.fnName}] match arm body type mismatch"
            )
          .ok t
      | .traitCall tr mn selfTy extraTys rowArgs args ef t => do
          let argTys ← args.mapM (checkDumpExpr fuel' g ctx)
          let (_, expRet, _) ← verifyTraitCallAgainstDecl g ctx tr mn selfTy extraTys rowArgs argTys ef t
          .ok expRet
      | .perform ef op args t => do
          let argTys ← args.mapM (checkDumpExpr fuel' g ctx)
          verifyPerformAgainstDecl g ctx ef op argTys t
          .ok t
      | .handle handled body clauses outEff t => do
          if !effCoversRow ctx.activeEff outEff then
            .error s!"[{ctx.fnName}] handle outerEff not covered by active effect row"
          let effPayloads ← verifyHandleClausesAndPayloads g ctx.fnName handled clauses
          let innerEff := effPayloads.foldr (fun (en, pay) acc => DumpRow.extend en pay acc) outEff
          let tBody ← checkDumpExpr fuel' g { ctx with activeEff := innerEff } body
          if !dumpTyEq 128 tBody t then
            .error s!"[{ctx.fnName}] handle body type mismatch"
          let _ ← clauses.mapM (fun (en, on, ps, ort, cb) => do
              let clCtx : ValidatorCtx := {
                ctx with
                locals := ps.reverse ++ ctx.locals
                activeEff := outEff
                resumeOpt := some (ort, t)
              }
              let tCb ← checkDumpExpr fuel' g clCtx cb
              if !dumpTyEq 128 tCb t then
                throw s!"[{ctx.fnName}] handler clause '{en}.{on}' result mismatch"
            )
          .ok tBody
      | .resume arg t => do
          match ctx.resumeOpt with
          | none => .error s!"[{ctx.fnName}] resume outside handler clause"
          | some (opRet, hRes) =>
              let tArg ← checkDumpExpr fuel' g ctx arg
              if dumpTyEq 128 tArg opRet && dumpTyEq 128 hRes t then .ok hRes
              else .error s!"[{ctx.fnName}] resume argument or result type mismatch"
      | .mask ef body t => do
          let (_, maskedEff) ← match deleteFirstDumpRow ef ctx.activeEff with
            | some hit => .ok hit
            | none => .error s!"[{ctx.fnName}] mask of effect '{ef}' absent from active effect row"
          let tb ← checkDumpExpr fuel' g { ctx with activeEff := maskedEff } body
          if dumpTyEq 128 tb t then .ok tb
          else .error s!"[{ctx.fnName}] mask body type mismatch"

/-! ### Universal Lowering of Every `DumpFnDecl` into `AnnotatedExpr` (`checkCalculusExpr`) -/

def findIntIdx : List Int → Int → Option Nat
  | [], _ => none
  | x :: xs, target => if x == target then some 0 else (findIntIdx xs target).map (· + 1)

def tupleCoreTy : List CoreTy → CoreTy
  | [] => .unit
  | [t] => t
  | t :: ts => .pair t (tupleCoreTy ts)

def tupleAnnExpr : List AnnotatedExpr → AnnotatedExpr
  | [] => .unit
  | [e] => e
  | e :: es => .pair e (tupleAnnExpr es)

mutual
  def encodeCoreTyKey (fuel : Nat) (t : CoreTy) : String :=
    match fuel with
    | 0 => "_"
    | fuel' + 1 =>
        match t with
        | .unit => "U"
        | .int => "I"
        | .int64 => "L"
        | .float => "F"
        | .bool => "B"
        | .str => "S"
        | .bytes => "Y"
        | .tvar i => s!"v{i}"
        | .region h => s!"r{h}"
        | .nominal nm => s!"N({nm})"
        | .pair a b => s!"P({encodeCoreTyKey fuel' a},{encodeCoreTyKey fuel' b})"
        | .arrow d c e => s!"A({encodeCoreTyKey fuel' d},{encodeCoreTyKey fuel' c},{encodeRowKey fuel' e})"
        | .record r => s!"R({encodeRowKey fuel' r})"
        | .variant r => s!"V({encodeRowKey fuel' r})"
        | .array el => s!"Arr({encodeCoreTyKey fuel' el})"
        | .chanR el => s!"CR({encodeCoreTyKey fuel' el})"
        | .chanW el => s!"CW({encodeCoreTyKey fuel' el})"
        | .stCap h => s!"St({h})"
        | .ref h el => s!"Ref({h},{encodeCoreTyKey fuel' el})"
        | .scope h => s!"Sc({h})"
        | .task h el => s!"Tk({h},{encodeCoreTyKey fuel' el})"
        | .forallTy b => s!"FT({encodeCoreTyKey fuel' b})"
        | .forallRow b => s!"FR({encodeCoreTyKey fuel' b})"

  def encodeRowKey (fuel : Nat) (r : Row CoreTy) : String :=
    match fuel with
    | 0 => "_"
    | fuel' + 1 =>
        match r with
        | .empty => "0"
        | .var v => s!"rv{v}"
        | .extend l p tl => s!"{l}:{encodeCoreTyKey fuel' p}|{encodeRowKey fuel' tl}"
end

structure LowerConfig where
  tyVars  : List Int
  rowVars : List Int
  /-- Operation names of every declared effect, in declaration order. -/
  effOps  : List (String × List String) := []
  /-- Lexical `let mut` capture labels (`Local(x)$id`) discharged by an enclosing kernel `handle`.
      Only these are kept in lowered effect rows; every other phantom label is erased. -/
  keepLocals : List String := []

/-- Kernel effect label of one effect instance `E<args>` that declares no operation. -/
def effInstLabel (eff : String) (argKeys : List String) : String :=
  if argKeys.isEmpty then eff else eff ++ "<" ++ String.intercalate "," argKeys ++ ">"

/-- Kernel effect label of operation `op` of the effect instance `E<args>`. The kernel calculus
    gives each effect label exactly one `(paramTy, retTy)` signature, so every operation of every
    effect instance is its own label, and the effect's type arguments are part of the label. -/
def effOpLabel (eff : String) (argKeys : List String) (op : String) : String :=
  effInstLabel eff argKeys ++ "::" ++ op

mutual
  def lowerDumpTyFull (fuel : Nat) (cfg : LowerConfig) (t : DumpTy) : CoreTy :=
    match fuel with
    | 0 => .unit
    | fuel' + 1 =>
        match t with
        | .unit => .unit
        | .int => .int
        | .int64 => .int64
        | .float => .float
        | .bool => .bool
        | .str => .str
        | .bytes => .bytes
        | .var id =>
            match findIntIdx cfg.tyVars id with
            | some idx => .tvar idx
            | none => if id < 0 then .nominal s!"?w{id}" else .nominal s!"?u{id}"
        | .region h => .region h.toNat
        | .array el => .array (lowerDumpTyFull fuel' cfg el)
        | .ref (.region h) el =>
            if h ≥ 0 then .ref h.toNat (lowerDumpTyFull fuel' cfg el)
            else .nominal s!"Ref({h},{encodeCoreTyKey 32 (lowerDumpTyFull fuel' cfg el)})"
        | .ref hTy el =>
            .nominal s!"Ref({encodeCoreTyKey 32 (lowerDumpTyFull fuel' cfg hTy)},{encodeCoreTyKey 32 (lowerDumpTyFull fuel' cfg el)})"
        | .enumTy "Stream" [el] => .chanR (lowerDumpTyFull fuel' cfg el)
        | .enumTy "StreamWriter" [el] => .chanW (lowerDumpTyFull fuel' cfg el)
        | .enumTy "Future" [el] => .chanR (lowerDumpTyFull fuel' cfg el)
        | .enumTy "FutureWriter" [el] => .chanW (lowerDumpTyFull fuel' cfg el)
        | .enumTy nm args =>
            let argKeys := args.map (fun a => encodeCoreTyKey 32 (lowerDumpTyFull fuel' cfg a))
            .nominal (nm ++ "<" ++ String.intercalate "," argKeys ++ ">")
        | .arrow ps ret eff =>
            .arrow
              (tupleCoreTy (ps.map (lowerDumpTyFull fuel' cfg)))
              (lowerDumpTyFull fuel' cfg ret)
              (lowerEffRowFull fuel' cfg eff)
        | .record row => .record (lowerDataRowFull fuel' cfg row)
        | .variant row => .variant (lowerDataRowFull fuel' cfg row)

  def lowerDataRowFull (fuel : Nat) (cfg : LowerConfig) (r : DumpRow DumpTy) : Row CoreTy :=
    match fuel with
    | 0 => .empty
    | fuel' + 1 =>
        let (_, tlOpt) := flattenDumpRow r
        let base : Row CoreTy :=
          match tlOpt with
          | none => .empty
          | some rv =>
              match findIntIdx cfg.rowVars rv with
              | some idx => .var idx
              | none => .empty
        let fields := canonDumpRowFields r
        fields.foldr (fun (l, ft) acc => .extend l (lowerDumpTyFull fuel' cfg ft) acc) base

  def lowerEffRowFull (fuel : Nat) (cfg : LowerConfig) (r : DumpRow DumpTy) : Row CoreTy :=
    match fuel with
    | 0 => .empty
    | fuel' + 1 =>
        let (items, tlOpt) := flattenDumpRow r
        let base : Row CoreTy :=
          match tlOpt with
          | none => .empty
          | some rv =>
              match findIntIdx cfg.rowVars rv with
              | some idx => .var idx
              | none => .empty
        let labels := items.flatMap (fun (n, pay) =>
          if hasLocalPrefix n then
            if cfg.keepLocals.contains n then [n] else []
          else if isPhantomEffName n || !IsUserEff n then []
          else
            let argKeys := match pay with
              | .enumTy "$args" as => as.map (fun a => encodeCoreTyKey 32 (lowerDumpTyFull fuel' cfg a))
              | _ => []
            match cfg.effOps.find? (fun (en, _) => en == n) with
            | some (_, ops) =>
                if ops.isEmpty then [effInstLabel n argKeys] else ops.map (effOpLabel n argKeys)
            | none => [effInstLabel n argKeys])
        let multiset := labels.foldl (fun acc n =>
          if hasLocalPrefix n && acc.contains n then acc else acc ++ [n]) []
        let sorted := sortStrings multiset
        sorted.foldr (fun l acc => .extend l .unit acc) base
end

mutual
  def collectTyVarsInTy (fuel : Nat) (t : DumpTy) (acc : List Int) : List Int :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
        match t with
        | .var id => if id ≥ 0 && !acc.contains id then acc ++ [id] else acc
        | .array el => collectTyVarsInTy fuel' el acc
        | .ref h inn => collectTyVarsInTy fuel' inn (collectTyVarsInTy fuel' h acc)
        | .enumTy _ as => as.foldl (fun a x => collectTyVarsInTy fuel' x a) acc
        | .arrow ps ret eff =>
            let a1 := ps.foldl (fun a x => collectTyVarsInTy fuel' x a) acc
            let a2 := collectTyVarsInTy fuel' ret a1
            collectTyVarsInRow fuel' eff a2
        | .record r | .variant r => collectTyVarsInRow fuel' r acc
        | _ => acc

  def collectTyVarsInRow (fuel : Nat) (r : DumpRow DumpTy) (acc : List Int) : List Int :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
        match r with
        | .empty | .var _ => acc
        | .extend _ ty tl => collectTyVarsInRow fuel' tl (collectTyVarsInTy fuel' ty acc)
end

mutual
  def collectRowVarsInTy (fuel : Nat) (t : DumpTy) (acc : List Int) : List Int :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
        match t with
        | .array el => collectRowVarsInTy fuel' el acc
        | .ref h inn => collectRowVarsInTy fuel' inn (collectRowVarsInTy fuel' h acc)
        | .enumTy _ as => as.foldl (fun a x => collectRowVarsInTy fuel' x a) acc
        | .arrow ps ret eff =>
            let a1 := ps.foldl (fun a x => collectRowVarsInTy fuel' x a) acc
            let a2 := collectRowVarsInTy fuel' ret a1
            collectRowVarsInRow fuel' eff a2
        | .record r | .variant r => collectRowVarsInRow fuel' r acc
        | _ => acc

  def collectRowVarsInRow (fuel : Nat) (r : DumpRow DumpTy) (acc : List Int) : List Int :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
        match r with
        | .empty => acc
        | .var rv => if rv ≥ 0 && !acc.contains rv then acc ++ [rv] else acc
        | .extend _ ty tl => collectRowVarsInRow fuel' tl (collectRowVarsInTy fuel' ty acc)
end

def collectPatVars (fuel : Nat) (p : DumpPat) (tvs rvs : List Int) : List Int × List Int :=
  match fuel with
  | 0 => (tvs, rvs)
  | fuel' + 1 =>
      match p with
      | .wild t | .var _ t => (collectTyVarsInTy 64 t tvs, collectRowVarsInTy 64 t rvs)
      | .lit _ => (tvs, rvs)
      | .record rt fs =>
          let t1 := collectTyVarsInTy 64 rt tvs
          let r1 := collectRowVarsInTy 64 rt rvs
          fs.foldl (fun (ta, ra) (_, sp, ft) =>
              let (tb, rb) := collectPatVars fuel' sp ta ra
              (collectTyVarsInTy 64 ft tb, collectRowVarsInTy 64 ft rb)
            ) (t1, r1)
      | .variant vt _ sp pt =>
          let (t1, r1) := collectPatVars fuel' sp (collectTyVarsInTy 64 vt tvs) (collectRowVarsInTy 64 vt rvs)
          (collectTyVarsInTy 64 pt t1, collectRowVarsInTy 64 pt r1)
      | .enumPat et _ _ subs =>
          subs.foldl (fun (ta, ra) (sp, ft) =>
              let (tb, rb) := collectPatVars fuel' sp ta ra
              (collectTyVarsInTy 64 ft tb, collectRowVarsInTy 64 ft rb)
            ) (collectTyVarsInTy 64 et tvs, collectRowVarsInTy 64 et rvs)
      | .orPat p₁ p₂ t =>
          let (t1, r1) := collectPatVars fuel' p₁ tvs rvs
          let (t2, r2) := collectPatVars fuel' p₂ t1 r1
          (collectTyVarsInTy 64 t t2, collectRowVarsInTy 64 t r2)

def collectExprVars (fuel : Nat) (e : DumpExpr) (tvs rvs : List Int) : List Int × List Int :=
  match fuel with
  | 0 => (tvs, rvs)
  | fuel' + 1 =>
      let addTy (t : DumpTy) (p : List Int × List Int) :=
        (collectTyVarsInTy 64 t p.1, collectRowVarsInTy 64 t p.2)
      let addRow (r : DumpRow DumpTy) (p : List Int × List Int) :=
        (collectTyVarsInRow 64 r p.1, collectRowVarsInRow 64 r p.2)
      match e with
      | .lit _ => (tvs, rvs)
      | .var _ t | .mutGet _ t => addTy t (tvs, rvs)
      | .mutSet _ v vt => addTy vt (collectExprVars fuel' v tvs rvs)
      | .topFn _ ts rs t =>
          let p1 := ts.foldl (fun p x => addTy x p) (tvs, rvs)
          let p2 := rs.foldl (fun p x => addRow x p) p1
          addTy t p2
      | .prim _ elOpt args t =>
          let p0 := match elOpt with | some et => addTy et (tvs, rvs) | none => (tvs, rvs)
          let p1 := args.foldl (fun p x => collectExprVars fuel' x p.1 p.2) p0
          addTy t p1
      | .letIn _ v vt b t | .letMut _ v vt b t =>
          let p1 := collectExprVars fuel' v tvs rvs
          let p2 := addTy vt p1
          addTy t (collectExprVars fuel' b p2.1 p2.2)
      | .ifElse c tb eb t =>
          let p1 := collectExprVars fuel' c tvs rvs
          let p2 := collectExprVars fuel' tb p1.1 p1.2
          addTy t (collectExprVars fuel' eb p2.1 p2.2)
      | .lam ps b eff t =>
          let p1 := ps.foldl (fun p (_, pt) => addTy pt p) (tvs, rvs)
          let p2 := addRow eff p1
          addTy t (collectExprVars fuel' b p2.1 p2.2)
      | .app f args eff t =>
          let p1 := collectExprVars fuel' f tvs rvs
          let p2 := args.foldl (fun p x => collectExprVars fuel' x p.1 p.2) p1
          addTy t (addRow eff p2)
      | .recLit fs t =>
          addTy t (fs.foldl (fun p (_, fe) => collectExprVars fuel' fe p.1 p.2) (tvs, rvs))
      | .recUpdate base ups t =>
          let p1 := collectExprVars fuel' base tvs rvs
          addTy t (ups.foldl (fun p (_, ue) => collectExprVars fuel' ue p.1 p.2) p1)
      | .field tg _ t => addTy t (collectExprVars fuel' tg tvs rvs)
      | .variant _ pay t => addTy t (collectExprVars fuel' pay tvs rvs)
      | .enumCtor _ _ args t =>
          addTy t (args.foldl (fun p x => collectExprVars fuel' x p.1 p.2) (tvs, rvs))
      | .matchExpr scr arms t =>
          let p1 := collectExprVars fuel' scr tvs rvs
          let p2 := arms.foldl (fun p (pat, gOpt, body) =>
              let pa := collectPatVars 64 pat p.1 p.2
              let pb := match gOpt with | some ge => collectExprVars fuel' ge pa.1 pa.2 | none => pa
              collectExprVars fuel' body pb.1 pb.2
            ) p1
          addTy t p2
      | .traitCall _ _ selfTy extraTys rowArgs args ef t =>
          let p1 := addTy selfTy (tvs, rvs)
          let p2 := extraTys.foldl (fun p x => addTy x p) p1
          let p3 := rowArgs.foldl (fun p x => addRow x p) p2
          let p4 := args.foldl (fun p x => collectExprVars fuel' x p.1 p.2) p3
          addTy t (addRow ef p4)
      | .perform _ _ args t =>
          addTy t (args.foldl (fun p x => collectExprVars fuel' x p.1 p.2) (tvs, rvs))
      | .handle _ body clauses outEff t =>
          let p1 := collectExprVars fuel' body tvs rvs
          let p2 := clauses.foldl (fun p (_, _, ps, ort, cb) =>
              let pa := ps.foldl (fun q (_, pt) => addTy pt q) p
              let pb := addTy ort pa
              collectExprVars fuel' cb pb.1 pb.2
            ) p1
          addTy t (addRow outEff p2)
      | .resume arg t => addTy t (collectExprVars fuel' arg tvs rvs)
      | .mask _ body t => addTy t (collectExprVars fuel' body tvs rvs)

def collectPatBindings : Nat → DumpPat → List (String × DumpTy)
  | 0, _ => []
  | _ + 1, .wild _ | _ + 1, .lit _ => []
  | _ + 1, .var x t => [(x, t)]
  | fuel' + 1, .record _ fs => fs.foldl (fun acc (_, sp, _) => acc ++ collectPatBindings fuel' sp) []
  | fuel' + 1, .variant _ _ sp _ => collectPatBindings fuel' sp
  | fuel' + 1, .enumPat _ _ _ subs => subs.foldl (fun acc (sp, _) => acc ++ collectPatBindings fuel' sp) []
  | fuel' + 1, .orPat p₁ _ _ => collectPatBindings fuel' p₁

/-- Closed algebra of every external context assumption (`Γ_ext`) permitted during
    Translation Validation lowering (`lowerExprInfer` -> `checkCalculusExpr`).
    Crucially, there is **no** generic/unverified coercion constructor: every assumption's
    `CoreTy` is derived from a verified declaration table entry (`g.fns`, `g.enums`,
    `g.effects`, `g.traits`) or a verified primitive/pattern rule. -/
inductive VerifiedAssumption where
  | topFnRef      (fnName : String) (ty : CoreTy)
  | primIntrinsic (opName : String) (ty : CoreTy)
  | nominalIntro  (enumName ctorName : String) (ty : CoreTy)
  | nominalElim   (enumName : String) (ty : CoreTy)
  | traitMethod   (traitName methodName : String) (ty : CoreTy)
  deriving Repr

def VerifiedAssumption.ty : VerifiedAssumption → CoreTy
  | .topFnRef _ t
  | .primIntrinsic _ t
  | .nominalIntro _ _ t
  | .nominalElim _ t
  | .traitMethod _ _ t => t

/-- `true` for undischarged core-semantics gap constructors (`Ω`). Every `VerifiedAssumption`
    constructor is now a declaration/link interface (`Δ`) or backend primitive contract, so no
    undischarged gap constructor remains in the algebra (`∀ a, a.isGap = false`). -/
def VerifiedAssumption.isGap : VerifiedAssumption → Bool
  | .topFnRef _ _
  | .primIntrinsic _ _
  | .nominalIntro _ _ _
  | .nominalElim _ _
  | .traitMethod _ _ _ => false

/-- Certification tier of one `CoreFnDecl`, determined solely by its assumption context.
    - `closed`   (A): no assumptions at all; `HasType` holds in the empty external context.
    - `declOnly` (B): only `Δ`/primitive assumptions; `HasType` holds relative to declarations.
    - `hasGap`   (C): unreachable (`0` gap constructors remain in `VerifiedAssumption`). -/
inductive CertTier where
  | closed
  | declOnly
  | hasGap
  deriving DecidableEq, Repr

def classifyTier (assumptions : List VerifiedAssumption) : CertTier :=
  if assumptions.isEmpty then .closed
  else if assumptions.any VerifiedAssumption.isGap then .hasGap
  else .declOnly

/-- Whole-program certification report: function counts per tier (`tierC` is provably `0`). -/
structure CertReport where
  total : Nat := 0
  tierA : Nat := 0
  tierB : Nat := 0
  tierC : Nat := 0
  deriving Repr, DecidableEq

def CertReport.add (a b : CertReport) : CertReport :=
  {
    total := a.total + b.total
    tierA := a.tierA + b.tierA
    tierB := a.tierB + b.tierB
    tierC := a.tierC + b.tierC
  }

def CertReport.record (r : CertReport) (assumptions : List VerifiedAssumption) : CertReport :=
  let b2n (b : Bool) : Nat := if b then 1 else 0
  let tier := classifyTier assumptions
  {
    total := r.total + 1
    tierA := r.tierA + b2n (tier == .closed)
    tierB := r.tierB + b2n (tier == .declOnly)
    tierC := r.tierC + b2n (tier == .hasGap)
  }

structure MutCellCap where
  name     : String
  cellTy   : CoreTy
  dumpTy   : DumpTy
  effLabel : String

structure LowerEnv where
  fnName        : String
  constraints   : List DumpConstraint
  cfg           : LowerConfig
  locals        : List (String × CoreTy × DumpTy)
  muts          : List MutCellCap
  activeEff     : Row CoreTy
  activeDumpEff : DumpRow DumpTy
  resumeOpt     : Option (CoreTy × DumpTy × CoreTy × DumpTy × Row CoreTy)
  resumeLocal   : Option String := none
  /-- Kernel labels of the handler nest whose operation clause is being lowered, innermost
      first: the frames between the clause and the source handler's outer row. A `perform` or a
      call inside the clause that names one of them is masked past it. -/
  nestLabels    : List String := []

def LowerEnv.toValidatorCtx (env : LowerEnv) : ValidatorCtx :=
  {
    fnName := env.fnName
    constraints := env.constraints
    locals := env.locals.map (fun (nm, _, dt) => (nm, dt))
    muts := env.muts.map (fun m => (m.name, m.dumpTy))
    activeEff := env.activeDumpEff
    resumeOpt := env.resumeOpt.map (fun (_, dOrt, _, dRes, _) => (dOrt, dRes))
  }

/-- Lowering state: the assumption context `Γ_ext` and the effect signature entries of every
    kernel effect label performed or handled in the function, both derived from declarations. -/
structure LowerState where
  assumptions : List VerifiedAssumption := []
  sigEntries  : List (String × EffEntry) := []

abbrev LowerM := ExceptT String (StateM LowerState)

def liftPure {α : Type} (r : Except String α) : LowerM α :=
  match r with
  | .ok v => pure v
  | .error msg => throw msg

def allocVerifiedSlot (a : VerifiedAssumption) : LowerM Nat := do
  let st ← get
  let k := st.assumptions.length
  set { st with assumptions := st.assumptions ++ [a] }
  return k

/-- Records the signature of kernel effect label `label`; one label has exactly one signature. -/
def registerEffSig (label : String) (entry : EffEntry) : LowerM Unit := do
  let st ← get
  match st.sigEntries.find? (fun (l, _) => l == label) with
  | some (_, prev) =>
      if coreTyEq prev.paramTy entry.paramTy && coreTyEq prev.retTy entry.retTy && prev.mode == entry.mode then
        return ()
      else
        throw s!"effect label '{label}' used at two different signatures"
  | none => set { st with sigEntries := st.sigEntries ++ [(label, entry)] }

/-- Effect signature of a lowered function: the recorded entries, `.control` elsewhere. -/
def effSigOfEntries (entries : List (String × EffEntry)) : EffSig :=
  fun l =>
    match entries.find? (fun (l', _) => l' == l) with
    | some (_, e) => e
    | none => { paramTy := .unit, retTy := .unit, mode := .control }

def allocVerifiedVar (dLen : Nat) (a : VerifiedAssumption) : LowerM AnnotatedExpr := do
  let k ← allocVerifiedSlot a
  return .var (dLen + k)

/-! ### Insertion of `mask` at call sites

A call is typed in the callee's effect row, and the caller's row may hold more user effect labels
than that: the label of an enclosing `let mut` cell, the labels of an enclosing handler, or the
outer kernel labels of the handler nest whose clause is being lowered. The calculus has no
weakening for a row with a variable tail, and a silent weakening of a closed row would bind a
label of the callee to the wrong kernel frame. The lowering therefore closes the difference with
`mask`: `mask<l> e` types `e` in the row without the first `l` and makes its `perform l` skip the
innermost `l` handler. The function and its arguments are bound outside the masks, since they are
evaluated in the caller's row. -/

/-- Shifts the free De Bruijn indices `≥ c` of an annotated term by `n`. -/
def AnnotatedExpr.shiftFrom (n : Nat) : Nat → AnnotatedExpr → AnnotatedExpr
  | c, .var i => .var (if i < c then i else i + n)
  | _, .unit => .unit
  | _, .lit k => .lit k
  | _, .int64Lit s => .int64Lit s
  | _, .floatLit s => .floatLit s
  | _, .boolLit b => .boolLit b
  | _, .strLit s => .strLit s
  | _, .recEmpty => .recEmpty
  | c, .add a b => .add (a.shiftFrom n c) (b.shiftFrom n c)
  | c, .ifElse a b d => .ifElse (a.shiftFrom n c) (b.shiftFrom n c) (d.shiftFrom n c)
  | c, .pair a b => .pair (a.shiftFrom n c) (b.shiftFrom n c)
  | c, .fst a => .fst (a.shiftFrom n c)
  | c, .snd a => .snd (a.shiftFrom n c)
  | c, .lam d ef b => .lam d ef (b.shiftFrom n (c + 1))
  | c, .app f a => .app (f.shiftFrom n c) (a.shiftFrom n c)
  | c, .letIn v b => .letIn (v.shiftFrom n c) (b.shiftFrom n (c + 1))
  | c, .tailBind ev v b => .tailBind ev (v.shiftFrom n c) (b.shiftFrom n (c + 1))
  | c, .tyLam b => .tyLam (b.shiftFrom n c)
  | c, .tyApp t a => .tyApp t (a.shiftFrom n c)
  | c, .rowLam b => .rowLam (b.shiftFrom n c)
  | c, .rowApp r a => .rowApp r (a.shiftFrom n c)
  | c, .recExtend l v r => .recExtend l (v.shiftFrom n c) (r.shiftFrom n c)
  | c, .recSelect r l => .recSelect (r.shiftFrom n c) l
  | c, .recRestrict r l => .recRestrict (r.shiftFrom n c) l
  | c, .inj rr l v => .inj rr l (v.shiftFrom n c)
  | c, .matchVar sc l br rest =>
      .matchVar (sc.shiftFrom n c) l (br.shiftFrom n (c + 1)) (rest.shiftFrom n (c + 1))
  | c, .absurdVar t sc => .absurdVar t (sc.shiftFrom n c)
  | c, .perform eff a => .perform eff (a.shiftFrom n c)
  | c, .handle eff t b r o => .handle eff t (b.shiftFrom n c) (r.shiftFrom n c) (o.shiftFrom n c)
  | c, .handleTail eff ec b o => .handleTail eff ec (b.shiftFrom n c) (o.shiftFrom n (c + 1))
  | c, .mask eff b => .mask eff (b.shiftFrom n c)
  | c, .subEff e₁ a => .subEff e₁ (a.shiftFrom n c)
  | c, .conv t a => .conv t (a.shiftFrom n c)

/-- Explicit labels of a row, head first, and whether its tail is a row variable. -/
def rowLabelsAndOpen : Row CoreTy → List String × Bool
  | .empty => ([], false)
  | .var _ => ([], true)
  | .extend l _ tl =>
      let (ls, isOpen) := rowLabelsAndOpen tl
      (l :: ls, isOpen)

/-- Labels to mask, innermost first, around a call to a function of effect row `callee` in the
    effect row `active`. For a user label that occurs more often in `active` than in `callee`:
    - the callee has a variable tail: every surplus occurrence is masked, as typing requires;
    - the callee is closed and does not name the label: nothing (closed-row weakening is exact);
    - the callee is closed and names the label: the occurrences that belong to the kernel frames
      of the handler nest being lowered (`nestLabels`), which the source handler does not have. -/
def callMasks (nestLabels : List String) (active callee : Row CoreTy) : List String :=
  -- Outside a handler nest, a call that the kernel accepts as it stands needs no mask.
  if nestLabels.isEmpty && checkRowSub callee active then [] else
  let (actLs, _) := rowLabelsAndOpen active
  let (calLs, calOpen) := rowLabelsAndOpen callee
  let cnt (ls : List String) (l : String) : Nat := (ls.filter (· == l)).length
  let need (l : String) : Nat :=
    if !IsUserEff l then 0
    else
      let surplus := cnt actLs l - cnt calLs l
      if calOpen then surplus
      else if cnt calLs l == 0 then 0
      else min surplus (cnt nestLabels l)
  let (masksRev, _) := actLs.foldl (fun (acc : List String × List String) l =>
      let (out, seen) := acc
      if cnt seen l < need l then (l :: out, l :: seen) else (out, l :: seen)) ([], [])
  masksRev.reverse

def maskWrap (masks : List String) (e : AnnotatedExpr) : AnnotatedExpr :=
  masks.foldr (fun l acc => .mask l acc) e

/-- `let f = fn; let a₁ = arg₁; …; mask<…> (f (a₁, …))`, or the plain call without masks. -/
def maskedCallAnn (masks : List String) (fnAnn : AnnotatedExpr) (args : List AnnotatedExpr) :
    AnnotatedExpr :=
  if masks.isEmpty then .app fnAnn (tupleAnnExpr args)
  else
    let n := args.length
    let call := AnnotatedExpr.app (.var n) (tupleAnnExpr ((List.range n).map (fun i => .var (n - 1 - i))))
    let rec bindArgs : Nat → List AnnotatedExpr → AnnotatedExpr
      | _, [] => maskWrap masks call
      | k, a :: rest => .letIn (a.shiftFrom k 0) (bindArgs (k + 1) rest)
    .letIn fnAnn (bindArgs 1 args)

/-- Pure, assumption-free kernel coercion (`Except String AnnotatedExpr` — cannot access `StateM`
    or fabricate external assumptions!). Succeeds **only** via exact equality (`coreTyEq`),
    proved Leijen scoped row permutation (`checkTyEquiv` -> `.conv`), or kernel-checked
    higher-order arrow/pair eta-expansion (`checkRowSub` -> `.letIn` + `.lam` + `.app`), where a
    wider effect row of the expected arrow is reached by `mask` around the inner call. -/
def coerceAnn : Nat → CoreTy → CoreTy → AnnotatedExpr → Except String AnnotatedExpr
  | _, actual, expected, e =>
      if coreTyEq actual expected then
        .ok e
      else if checkTyEquiv actual expected then
        .ok (.conv expected e)
      else
        coerceEta 16 actual expected e
where
  coerceEta : Nat → CoreTy → CoreTy → AnnotatedExpr → Except String AnnotatedExpr
    | 0, actual, expected, _ =>
        .error s!"type mismatch: cannot coerce {repr actual} to {repr expected}"
    | fuel' + 1, actual, expected, e =>
        if coreTyEq actual expected then
          .ok e
        else if checkTyEquiv actual expected then
          .ok (.conv expected e)
        else
          match actual, expected with
          | .arrow d₁ c₁ ef₁, .arrow d₂ c₂ ef₂ => do
              let masks := callMasks [] ef₂ ef₁
              let inner := masks.foldl (fun (acc : Option (Row CoreTy)) l =>
                acc.bind (fun r => (deleteFirst l r).map Prod.snd)) (some ef₂)
              if !(match inner with | some r => checkRowSub ef₁ r | none => false) then
                .error s!"arrow effect mismatch: {repr ef₁} is not a sub-row of {repr ef₂}"
              let argCoerced ← coerceEta fuel' d₂ d₁ (.var 0)
              let rawCall := maskWrap masks (AnnotatedExpr.app (.var 1) argCoerced)
              let resCoerced ← coerceEta fuel' c₁ c₂ rawCall
              return .letIn e (.lam d₂ ef₂ resCoerced)
          | .pair a₁ b₁, .pair a₂ b₂ => do
              let ca ← coerceEta fuel' a₁ a₂ (.fst (.var 0))
              let cb ← coerceEta fuel' b₁ b₂ (.snd (.var 0))
              return .letIn e (.pair ca cb)
          | _, _ =>
              .error s!"type mismatch: cannot coerce {repr actual} to {repr expected}"

def findLocalVar : List (String × CoreTy × DumpTy) → String → Option (Nat × CoreTy × DumpTy)
  | [], _ => none
  | (k, ct, dt) :: xs, target =>
      if k == target then some (0, ct, dt)
      else (findLocalVar xs target).map (fun (i, rct, rdt) => (i + 1, rct, rdt))

/-- Build nested `.fst`/`.snd` `.letIn` bindings unpacking a right-nested tuple at `var tupleIdx`
    into individual local parameters `ps`. -/
def unpackTupleParams : List (String × CoreTy × DumpTy) →
    (List (String × CoreTy × DumpTy) → LowerM AnnotatedExpr) →
    List (String × CoreTy × DumpTy) → Nat → LowerM AnnotatedExpr
  | [], kBody, env, _ => kBody env
  | [(x, ct, dt)], kBody, env, tupleIdx => do
      let body ← kBody ((x, ct, dt) :: env)
      return .letIn (.var tupleIdx) body
  | (x, ct, dt) :: rest, kBody, env, tupleIdx => do
      let restTy := tupleCoreTy (rest.map (fun (_, c, _) => c))
      let inner ← unpackTupleParams rest kBody (("_tl", restTy, .unit) :: (x, ct, dt) :: env) 0
      return .letIn (.fst (.var tupleIdx)) (.letIn (.snd (.var (tupleIdx + 1))) inner)

def wrapLamParams (ps : List (String × CoreTy × DumpTy)) (fnEff : Row CoreTy)
    (env0 : List (String × CoreTy × DumpTy))
    (kBody : List (String × CoreTy × DumpTy) → LowerM AnnotatedExpr) : LowerM AnnotatedExpr := do
  match ps with
  | [] =>
      let b ← kBody (("_unit", .unit, .unit) :: env0)
      return .lam .unit fnEff b
  | [(x, ct, dt)] =>
      let b ← kBody ((x, ct, dt) :: env0)
      return .lam ct fnEff b
  | _ =>
      let domTy := tupleCoreTy (ps.map (fun (_, c, _) => c))
      let unpacked ← unpackTupleParams ps kBody (("_tup", domTy, .unit) :: env0) 0
      return .lam domTy fnEff unpacked

def packSortedRecordLet : List (String × AnnotatedExpr × CoreTy) → Nat → List (String × Nat × CoreTy) → CoreTy →
    LowerM AnnotatedExpr
  | [], curDepth, boundRev, ct => do
      let sorted := boundRev.mergeSort (fun a b => decide (a.1 ≤ b.1))
      let recExpr := sorted.foldr (fun (lbl, depthAtBind, _) acc =>
          let relIdx := curDepth - 1 - depthAtBind
          AnnotatedExpr.recExtend lbl (.var relIdx) acc
        ) AnnotatedExpr.recEmpty
      let recRow := sorted.foldr (fun (lbl, _, fTy) acc =>
          Row.extend lbl fTy acc
        ) Row.empty
      liftPure (coerceAnn 16 (.record recRow) ct recExpr)
  | (lbl, lfe, fTy) :: rest, curDepth, boundRev, ct => do
      let body ← packSortedRecordLet rest (curDepth + 1) ((lbl, curDepth, fTy) :: boundRev) ct
      return .letIn lfe body

def packRecUpdateLet : AnnotatedExpr → List (String × AnnotatedExpr × Nat × CoreTy) →
    Nat → Nat → Row CoreTy → CoreTy → LowerM AnnotatedExpr
  | lbase, ups, baseDepth, finalDepth, rBaseCore, ct => do
      let rStripped ← liftPure (ups.foldlM (fun curRow (lbl, _, _, _) =>
          match deleteFirst lbl curRow with
          | some (_, restRow) => .ok restRow
          | none => .error s!"recUpdate missing field '{lbl}' in lowered record row"
        ) rBaseCore)
      let baseRelIdx := finalDepth - 1 - baseDepth
      let restrictedExpr := ups.foldl (fun acc (lbl, _, _, _) =>
          AnnotatedExpr.recRestrict acc lbl
        ) (.var baseRelIdx)
      let extendedExpr := ups.foldr (fun (lbl, _, bindDepth, _) acc =>
          AnnotatedExpr.recExtend lbl (.var (finalDepth - 1 - bindDepth)) acc
        ) restrictedExpr
      let rUpdated := ups.foldr (fun (lbl, _, _, utCore) acc =>
          Row.extend lbl utCore acc
        ) rStripped
      let innerCoerced ← liftPure (coerceAnn 16 (.record rUpdated) ct extendedExpr)
      let wrappedUps := ups.foldr (fun (_, lue, _, _) acc =>
          AnnotatedExpr.letIn lue acc
        ) innerCoerced
      return .letIn lbase wrappedUps

def primCoreEffect (env : LowerEnv) (op : String) : Row CoreTy :=
  match op with
  | "runSt" | "asyncScope" | "asyncSpawn" | "asyncAwait" | "asyncCancel" | "asyncRaceIndex" =>
      env.activeEff
  | "asyncSpawnBg"
  | "streamNew" | "streamReadBytes" | "streamWriteBytes" | "streamReadOne"
  | "streamWriteOne" | "streamDropReadable" | "streamDropWritable"
  | "futureNew" | "futureAwait" | "futureWrite" | "futureDropReadable" | "futureDropWritable" =>
      if checkRowSub (.extend "Async" .unit .empty) env.activeEff then
        .extend "Async" .unit .empty
      else
        env.activeEff
  | _ => .empty

/-! ### Decision-tree lowering of `match` into kernel `matchVar` / `absurdVar` / `ifElse`

A `match` is lowered without any per-site eliminator assumption. Each scrutinee position is a
named local ("occurrence"). Rows are refined by splitting on the first refutable pattern of the
first row:

- nominal `enum`: the occurrence is unfolded once through `nominalElim`, whose type
  `Enum<args> -> [C1(fields) | ... | Cn(fields)]` is computed from the declaration table alone,
  then every constructor in declaration order is tested with `matchVar`, ending in `absurdVar`
  on the empty variant. A constructor with no applicable row yields no kernel term, so
  exhaustiveness is enforced by construction.
- structural variant: the same chain directly on the variant's row. On an open row the
  residual value is left uninspected and only rows without a pattern there remain.
- `Bool` literal: `ifElse` on the occurrence, both polarities refined.
- other literal: `ifElse` on primitive `eq`; an uncovered default yields no kernel term.
- record: irrefutable; fields are projected with `recSelect` into fresh occurrences.

Each arm body is lowered exactly once, as a let-bound join-point lambda over the arm's pattern
variables; a leaf of the tree applies the arm's join point to the bound occurrences, so rows
duplicated by constructor splits never duplicate a body. Guards are lowered at the leaf by the
caller-supplied `lowerSub`; a failed guard continues with the remaining rows through a let-bound
thunk built outside the arm's bindings. -/

structure MatchRow where
  pats     : List (String × DumpPat)
  binds    : List (String × String)
  guard    : Option DumpExpr
  join     : String
  joinArgs : List String

def dumpLitEq : DumpLit → DumpLit → Bool
  | .int a, .int b => a == b
  | .int64 a, .int64 b => a == b
  | .float a, .float b => a == b
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .unit, .unit => true
  | _, _ => false

/-- Strips irrefutable `wild` / `var` / unit-literal patterns into bindings and expands
    or-patterns into alternative rows. -/
def normMatchPats : Nat → List (String × DumpPat) → List (String × DumpPat) → List (String × String) →
    List (List (String × DumpPat) × List (String × String))
  | 0, todo, done, binds => [(done.reverse ++ todo, binds)]
  | _ + 1, [], done, binds => [(done.reverse, binds)]
  | f + 1, (_, .wild _) :: rest, done, binds => normMatchPats f rest done binds
  | f + 1, (_, .lit .unit) :: rest, done, binds => normMatchPats f rest done binds
  | f + 1, (o, .var x _) :: rest, done, binds => normMatchPats f rest done ((x, o) :: binds)
  | f + 1, (o, .orPat p q _) :: rest, done, binds =>
      normMatchPats f ((o, p) :: rest) done binds ++ normMatchPats f ((o, q) :: rest) done binds
  | f + 1, p :: rest, done, binds => normMatchPats f rest (p :: done) binds

def normMatchRows (rows : List MatchRow) : List MatchRow :=
  rows.flatMap (fun r =>
    (normMatchPats 512 r.pats [] r.binds).map (fun (ps, bs) => { r with pats := ps, binds := bs }))

def splitPatAt (o : String) : List (String × DumpPat) → Option (DumpPat × List (String × DumpPat))
  | [] => none
  | (o', p) :: rest =>
      if o' == o then some (p, rest)
      else (splitPatAt o rest).map (fun (q, r) => (q, (o', p) :: r))

/-- Rows applicable when occurrence `o` holds constructor `c` with field occurrences `fieldOccs`. -/
def specializeCtorRows (o c : String) (fieldOccs : List String) (rows : List MatchRow) :
    Except String (List MatchRow) :=
  rows.foldrM (fun r acc =>
    match splitPatAt o r.pats with
    | none => .ok (r :: acc)
    | some (.enumPat _ _ c' subs, others) =>
        if c' != c then .ok acc
        else if subs.length != fieldOccs.length then .error s!"constructor '{c}' pattern arity mismatch"
        else .ok ({ r with pats := fieldOccs.zip (subs.map Prod.fst) ++ others } :: acc)
    | some (.variant _ c' sub _, others) =>
        if c' != c then .ok acc
        else
          match fieldOccs with
          | [fo] => .ok ({ r with pats := (fo, sub) :: others } :: acc)
          | _ => .error s!"variant '{c}' pattern expects exactly one payload occurrence"
    | some (_, _) => .error s!"non-constructor pattern at constructor occurrence '{o}'"
  ) []

/-- Rows applicable when occurrence `o` equals literal `l` (`isEq = true`) or differs from it. -/
def specializeLitRows (o : String) (l : DumpLit) (isEq : Bool) (rows : List MatchRow) :
    Except String (List MatchRow) :=
  rows.foldrM (fun r acc =>
    match splitPatAt o r.pats with
    | none => .ok (r :: acc)
    | some (.lit l', others) =>
        if isEq then
          if dumpLitEq l l' then .ok ({ r with pats := others } :: acc) else .ok acc
        else
          if dumpLitEq l l' then .ok acc else .ok (r :: acc)
    | some (_, _) => .error s!"non-literal pattern at literal occurrence '{o}'"
  ) []

/-- Rows applicable when `Bool` occurrence `o` holds `b`. -/
def specializeBoolRows (o : String) (b : Bool) (rows : List MatchRow) : Except String (List MatchRow) :=
  rows.foldrM (fun r acc =>
    match splitPatAt o r.pats with
    | none => .ok (r :: acc)
    | some (.lit (.bool b'), others) =>
        if b == b' then .ok ({ r with pats := others } :: acc) else .ok acc
    | some (_, _) => .error s!"non-Bool pattern at Bool occurrence '{o}'"
  ) []

/-- Replaces record patterns at `o` by their sub-patterns at the field occurrences `occOf`. -/
def specializeRecordRows (o : String) (occOf : List (String × String)) (rows : List MatchRow) :
    Except String (List MatchRow) :=
  rows.mapM (fun r =>
    match splitPatAt o r.pats with
    | none => .ok r
    | some (.record _ fs, others) => do
        let subs ← fs.mapM (fun (lbl, sub, _) =>
          match occOf.find? (fun (l, _) => l == lbl) with
          | some (_, occ) => .ok (occ, sub)
          | none => .error s!"record pattern field '{lbl}' has no occurrence")
        .ok { r with pats := subs ++ others }
    | some (_, _) => .error s!"non-record pattern at record occurrence '{o}'"
  )

def collectRecordPatLabels (o : String) (rows : List MatchRow) : List (String × DumpTy) :=
  rows.foldl (fun acc r =>
    match splitPatAt o r.pats with
    | some (.record _ fs, _) =>
        fs.foldl (fun acc' (lbl, _, ft) =>
          if acc'.any (fun (l, _) => l == lbl) then acc' else acc' ++ [(lbl, ft)]) acc
    | _ => acc
  ) []

def variantRowOfCtorSpecs (tail : Row CoreTy) : List (String × List (String × CoreTy × DumpTy)) → Row CoreTy
  | [] => tail
  | (c, fs) :: rest =>
      .extend c (tupleCoreTy (fs.map (fun (_, ct, _) => ct))) (variantRowOfCtorSpecs tail rest)

/-- `matchVar` chain over constructors in row order. The variant value under test is the
    innermost local (`var 0`) of `locs`. On a closed row (`tail = .empty`) the chain ends in
    `absurdVar` on the empty variant. On an open row the residual value is not inspected and
    `onOpenTail` supplies the default branch. -/
def lowerCtorChain (resTy : CoreTy) (tail : Row CoreTy)
    (onCtor : String → List (String × CoreTy × DumpTy) → List (String × CoreTy × DumpTy) → LowerM AnnotatedExpr)
    (onOpenTail : List (String × CoreTy × DumpTy) → LowerM AnnotatedExpr) :
    List (String × List (String × CoreTy × DumpTy)) → List (String × CoreTy × DumpTy) → LowerM AnnotatedExpr
  | [], locs =>
      match tail with
      | .empty => return .absurdVar resTy (.var 0)
      | _ => onOpenTail locs
  | (c, fields) :: rest, locs => do
      let payTy := tupleCoreTy (fields.map (fun (_, ct, _) => ct))
      let br ← unpackTupleParams fields (fun locs' => onCtor c fields locs') (("$pay", payTy, .unit) :: locs) 0
      let restTree ← lowerCtorChain resTy tail onCtor onOpenTail rest
        (("$var", .variant (variantRowOfCtorSpecs tail rest), .unit) :: locs)
      return .matchVar (.var 0) c br restTree

def bindMatchVars : List (String × String) → List (String × CoreTy × DumpTy) →
    (List (String × CoreTy × DumpTy) → LowerM AnnotatedExpr) → LowerM AnnotatedExpr
  | [], locs, k => k locs
  | (x, o) :: bs, locs, k =>
      match findLocalVar locs o with
      | some (idx, ct, dt) => do
          let b ← bindMatchVars bs ((x, ct, dt) :: locs) k
          return .letIn (.var idx) b
      | none => throw s!"match occurrence '{o}' is not in scope"

def bindRecordFieldOccs (o : String) : List (String × String × CoreTy × DumpTy) →
    List (String × CoreTy × DumpTy) →
    (List (String × CoreTy × DumpTy) → LowerM AnnotatedExpr) → LowerM AnnotatedExpr
  | [], locs, k => k locs
  | (lbl, occ, ct, dt) :: fs, locs, k =>
      match findLocalVar locs o with
      | some (idx, _, _) => do
          let b ← bindRecordFieldOccs o fs ((occ, ct, dt) :: locs) k
          return .letIn (.recSelect (.var idx) lbl) b
      | none => throw s!"match occurrence '{o}' is not in scope"

/-- Constructor specs of a structural variant row in row order, with its tail (`.empty` or a row variable). -/
def variantCtorSpecs (base : Nat) (dumpCases : List (String × DumpTy)) :
    Nat → Row CoreTy → List (String × List (String × CoreTy × DumpTy)) × Row CoreTy
  | _, .empty => ([], .empty)
  | _, .var rv => ([], .var rv)
  | i, .extend l pt tl =>
      let dt := match dumpCases.find? (fun (l', _) => l' == l) with
        | some (_, d) => d
        | none => .unit
      let (rest, tail) := variantCtorSpecs base dumpCases (i + 1) tl
      ((l, [(s!"$f{base}_{i}_0", pt, dt)]) :: rest, tail)

/-- Rows that do not inspect occurrence `o`: the default rows for an open variant's residual. -/
def defaultRowsAt (o : String) (rows : List MatchRow) : List MatchRow :=
  rows.filter (fun r => (splitPatAt o r.pats).isNone)

def compileMatchRows
    (lowerSub : LowerEnv → DumpExpr → CoreTy → DumpTy → LowerM AnnotatedExpr)
    (g : ValidatorGlobal) (resTy : CoreTy) (resDump : DumpTy) :
    Nat → LowerEnv → List MatchRow → LowerM AnnotatedExpr
  | 0, env, _ => throw s!"[{env.fnName}] match lowering: fuel exhausted"
  | fuel + 1, env, rows0 => do
      let rows := normMatchRows rows0
      match rows with
      | [] => throw s!"[{env.fnName}] match is not exhaustive: an uncovered case has no kernel term"
      | r :: restRows =>
          match r.pats with
          | [] =>
              let callJoin := fun (locs : List (String × CoreTy × DumpTy)) => do
                let args ← r.joinArgs.mapM (fun x =>
                  match r.binds.find? (fun (nm, _) => nm == x) with
                  | some (_, o) =>
                      match findLocalVar locs o with
                      | some (i, _, _) => pure (AnnotatedExpr.var i)
                      | none => throw s!"[{env.fnName}] match occurrence '{o}' is not in scope"
                  | none => throw s!"[{env.fnName}] pattern variable '{x}' is unbound on this alternative")
                match findLocalVar locs r.join with
                | some (ji, _, _) => pure (AnnotatedExpr.app (.var ji) (tupleAnnExpr args))
                | none => throw s!"[{env.fnName}] match arm join point out of scope"
              match r.guard with
              | none => callJoin env.locals
              | some ge => do
                  let restThunkBody ← compileMatchRows lowerSub g resTy resDump fuel
                    { env with locals := ("$unit", .unit, .unit) :: env.locals } restRows
                  let kName := s!"$k{env.locals.length}"
                  let kTy := CoreTy.arrow .unit resTy env.activeEff
                  let inner ← bindMatchVars r.binds ((kName, kTy, .unit) :: env.locals) (fun locs' => do
                    let lg ← lowerSub { env with locals := locs' } ge .bool .bool
                    let call ← callJoin locs'
                    match findLocalVar locs' kName with
                    | some (ki, _, _) => return .ifElse lg call (.app (.var ki) .unit)
                    | none => throw s!"[{env.fnName}] match guard continuation out of scope")
                  return .letIn (.lam .unit env.activeEff restThunkBody) inner
          | (o, p) :: _ =>
              match findLocalVar env.locals o with
              | none => throw s!"[{env.fnName}] match occurrence '{o}' is not in scope"
              | some (oIdx, oCt, oDt) =>
                  let base := env.locals.length
                  let onCtor := fun (c : String) (fields : List (String × CoreTy × DumpTy))
                      (locs' : List (String × CoreTy × DumpTy)) => do
                    let rows' ← liftPure (specializeCtorRows o c (fields.map (fun (nm, _, _) => nm)) rows)
                    compileMatchRows lowerSub g resTy resDump fuel { env with locals := locs' } rows'
                  let onOpenTail := fun (locs' : List (String × CoreTy × DumpTy)) =>
                    compileMatchRows lowerSub g resTy resDump fuel { env with locals := locs' } (defaultRowsAt o rows)
                  match p with
                  | .enumPat _ _ _ _ => do
                      let (en, tyArgs) ← match oDt with
                        | .enumTy nm as => pure (nm, as)
                        | _ => throw s!"[{env.fnName}] enum pattern on non-enum occurrence"
                      let eInfo ← match g.enums.find? (fun ei => ei.name == en) with
                        | some i => pure i
                        | none => throw s!"[{env.fnName}] unknown enum '{en}' in match"
                      if eInfo.tyVars.length != tyArgs.length then
                        throw s!"[{env.fnName}] enum '{en}' type argument arity mismatch in match"
                      let tm := eInfo.tyVars.zip tyArgs
                      let specs := eInfo.ctors.mapIdx (fun ci c =>
                        (c.name, c.fields.mapIdx (fun fi f =>
                          let fd := substDumpTy 128 tm [] f
                          (s!"$f{base}_{ci}_{fi}", lowerDumpTyFull 64 env.cfg fd, fd))))
                      let nominalCore := lowerDumpTyFull 64 env.cfg (.enumTy en tyArgs)
                      if !coreTyEq nominalCore oCt then
                        throw s!"[{env.fnName}] enum occurrence type does not match its declaration instance"
                      let variantCore := CoreTy.variant (variantRowOfCtorSpecs .empty specs)
                      let slot ← allocVerifiedSlot (.nominalElim en (.arrow nominalCore variantCore .empty))
                      let chain ← lowerCtorChain resTy .empty onCtor onOpenTail specs
                        (("$var", variantCore, .unit) :: env.locals)
                      return .letIn (.app (.var (base + slot)) (.var oIdx)) chain
                  | .variant _ _ _ _ => do
                      let dumpCases := match oDt with
                        | .variant row => canonDumpRowFields row
                        | _ => []
                      let (specs, tail) ← match oCt with
                        | .variant row => pure (variantCtorSpecs base dumpCases 0 row)
                        | _ => throw s!"[{env.fnName}] variant pattern on non-variant occurrence"
                      let chain ← lowerCtorChain resTy tail onCtor onOpenTail specs
                        (("$var", oCt, .unit) :: env.locals)
                      return .letIn (.var oIdx) chain
                  | .lit (.bool _) => do
                      let rowsT ← liftPure (specializeBoolRows o true rows)
                      let rowsF ← liftPure (specializeBoolRows o false rows)
                      let treeT ← compileMatchRows lowerSub g resTy resDump fuel env rowsT
                      let treeF ← compileMatchRows lowerSub g resTy resDump fuel env rowsF
                      return .ifElse (.var oIdx) treeT treeF
                  | .lit l => do
                      let cond ← lowerSub env (.prim "eq" none [.var o oDt, .lit l] .bool) .bool .bool
                      let rowsEq ← liftPure (specializeLitRows o l true rows)
                      let rowsNe ← liftPure (specializeLitRows o l false rows)
                      let treeEq ← compileMatchRows lowerSub g resTy resDump fuel env rowsEq
                      let treeNe ← compileMatchRows lowerSub g resTy resDump fuel env rowsNe
                      return .ifElse cond treeEq treeNe
                  | .record _ _ => do
                      let row ← match oCt with
                        | .record rw => pure rw
                        | _ => throw s!"[{env.fnName}] record pattern on non-record occurrence"
                      let labels := collectRecordPatLabels o rows
                      let fieldOccs ← (labels.zipIdx).mapM (fun ((lbl, ft), i) =>
                        match lookupRowDec lbl row with
                        | some fct => pure (lbl, s!"$r{base}_{i}", fct, ft)
                        | none => throw s!"[{env.fnName}] record pattern field '{lbl}' absent from occurrence type")
                      let rows' ← liftPure (specializeRecordRows o (fieldOccs.map (fun (lbl, occ, _, _) => (lbl, occ))) rows)
                      bindRecordFieldOccs o fieldOccs env.locals (fun locs' =>
                        compileMatchRows lowerSub g resTy resDump fuel { env with locals := locs' } rows')
                  | _ => throw s!"[{env.fnName}] match lowering met an unnormalized pattern"

/-- Binds one join-point lambda per `match` arm, innermost last. -/
def bindArmJoins :
    List (String × CoreTy × (List (String × CoreTy × DumpTy) → LowerM AnnotatedExpr)) →
    List (String × CoreTy × DumpTy) →
    (List (String × CoreTy × DumpTy) → LowerM AnnotatedExpr) → LowerM AnnotatedExpr
  | [], locs, k => k locs
  | (jn, jTy, mkLam) :: rest, locs, k => do
      let lam ← mkLam locs
      let b ← bindArmJoins rest ((jn, jTy, .unit) :: locs) k
      return .letIn lam b

/-! ### Lowering of `let mut` into a kernel state handler

The compiler records every closure capture of a `let mut x` as the phantom effect label
`Local(x)$id` in the closure's effect row. The lowering keeps that label and discharges it with a
kernel `handle` in state-passing style, so a mutable cell needs no assumption:

- the label's signature is `[get(Unit) | set(T)] -> T`;
- the handler's answer type is `T -> τ / ε`: the return clause is `λr. λs. r`, the operation
  clause is `λreq. λk. λs. match req { get(_) => k s s, set(v) => k v v }`, and the handled body
  is applied to the initial value;
- a read is `perform (get ())` and a write is `perform (set v)`.

The calculus has no effect weakening for rows with a variable tail, so a call made inside the
scope to a function whose row does not name the cell's label is wrapped in `mask` for that
label (`callMasks`): the callee runs past the state handler, exactly as it cannot touch the
cell. A scope that is still not kernel-typable (a closure that reads the cell while its dumped
row lacks the label) makes `certifyDumpFn` re-lower the function in gap mode, where the cell is
the `lexicalMutCap` assumption and its label is erased. -/

def mutCellParamTy (cellTy : CoreTy) : CoreTy :=
  .variant (.extend "get" .unit (.extend "set" cellTy .empty))

/-- State-passing operation clause `λreq. λk. λs. match req { get(_) => k s s, set(v) => k v v }`. -/
def mutCellOpClause (cellTy resTy : CoreTy) (ε : Row CoreTy) : AnnotatedExpr :=
  let answerTy := CoreTy.arrow cellTy resTy ε
  .lam (mutCellParamTy cellTy) ε
    (.lam (.arrow cellTy answerTy ε) ε
      (.lam cellTy ε
        (.matchVar (.var 2) "get"
          (.app (.app (.var 2) (.var 1)) (.var 1))
          (.matchVar (.var 0) "set"
            (.app (.app (.var 3) (.var 0)) (.var 0))
            (.absurdVar resTy (.var 0))))))

/-- State-passing return clause `λr. λs. r`. -/
def mutCellRetClause (cellTy resTy : CoreTy) (ε : Row CoreTy) : AnnotatedExpr :=
  .lam resTy ε (.lam cellTy ε (.var 1))

/-- `let mut` labels of an effect row. A `handle` is not a closure boundary, so its body and
    clauses may read and write the enclosing mutable cells directly: these labels of the ambient
    row are carried into the handler's outer row. -/
def ambientLocalLabels : Row CoreTy → List String
  | .extend l _ tl => if hasLocalPrefix l then l :: ambientLocalLabels tl else ambientLocalLabels tl
  | _ => []

def withAmbientLocals (ambient base : Row CoreTy) : Row CoreTy :=
  (ambientLocalLabels ambient).foldr (fun l acc =>
    if (lookupRowDec l acc).isSome then acc else .extend l .unit acc) base

/-- Adds the capture ids `id` of the labels `pre ++ id` at the top level of an effect row. -/
def rowLocalIds (pre : String) : DumpRow DumpTy → List String → List String
  | .extend l _ tl, acc =>
      let acc' :=
        match hasCharPrefix pre.toList l.toList with
        | some rest =>
            let id := String.ofList rest
            if acc.contains id then acc else acc ++ [id]
        | none => acc
      rowLocalIds pre tl acc'
  | _, acc => acc

/-- Capture ids of the labels `pre ++ id` named by the effect annotations (`lam`, `app`,
    `traitCall`, `handle`) of a dumped scope. Labels that occur only inside a type are not
    collected; the kernel check then rejects the scope and the function is certified in gap mode. -/
def exprLocalIds (pre : String) : Nat → DumpExpr → List String → List String
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
      let go := exprLocalIds pre fuel
      let goL (es : List DumpExpr) (a : List String) := es.foldl (fun a e => go e a) a
      match e with
      | .lit _ | .var _ _ | .topFn _ _ _ _ | .mutGet _ _ => acc
      | .prim _ _ args _ => goL args acc
      | .letIn _ v _ b _ => go b (go v acc)
      | .letMut y v _ b _ =>
          if s!"Local({y})$" == pre then go v acc else go b (go v acc)
      | .mutSet _ v _ => go v acc
      | .ifElse c tb eb _ => go eb (go tb (go c acc))
      | .lam _ b eff _ => go b (rowLocalIds pre eff acc)
      | .app f args eff _ => goL args (go f (rowLocalIds pre eff acc))
      | .recLit fs _ => fs.foldl (fun a (_, e) => go e a) acc
      | .recUpdate base us _ => us.foldl (fun a (_, e) => go e a) (go base acc)
      | .field t _ _ => go t acc
      | .variant _ p _ => go p acc
      | .enumCtor _ _ args _ => goL args acc
      | .matchExpr scr arms _ =>
          arms.foldl (fun a (_, gOpt, body) =>
            go body (match gOpt with | some gd => go gd a | none => a)) (go scr acc)
      | .traitCall _ _ _ _ _ args eff _ => goL args (rowLocalIds pre eff acc)
      | .perform _ _ args _ => goL args acc
      | .handle _ body clauses outEff _ =>
          clauses.foldl (fun a (_, _, _, _, cb) => go cb a) (go body (rowLocalIds pre outEff acc))
      | .resume arg _ => go arg acc
      | .mask _ body _ => go body acc

/-- Distinct capture ids `id` of the labels `Local(x)$id` that occur in the dumped scope `body`. -/
def localMutLabelIds (x : String) (body : DumpExpr) : List String :=
  exprLocalIds s!"Local({x})$" 4096 body []

/-! ### Lowering of `handle` into nested kernel `handle`

The kernel `handle` discharges one effect label, and each operation of each handled effect
instance is its own label (`effOpLabel`). A source handler is therefore lowered to one kernel
`handle` per operation, nested with the first operation outermost and an identity return clause.
The operation clause is the curried lambda `paramTy -> (retTy -> τ / ε) -> τ / ε` that the kernel
rule requires, so `resume` is the lambda-bound continuation and needs no assumption.

The clause of an inner label is typed under the outer labels of the same nest. The source clause
runs outside its whole handler, so whatever it performs or calls is masked past those frames
(`LowerEnv.nestLabels`, `callMasks`); only `resume` is typed in the clause's own row. -/

structure HandleOpSpec where
  label    : String
  /-- Builds the operation clause lambda for the effect row `ε` outside this kernel `handle`,
      given the labels of the enclosing kernel frames of the same nest, innermost first. -/
  mkClause : List String → Row CoreTy → LowerM AnnotatedExpr

def lowerHandleNest (resTy : CoreTy) (mkBody : Row CoreTy → LowerM AnnotatedExpr) :
    List HandleOpSpec → List String → Row CoreTy → LowerM AnnotatedExpr
  | [], _, ε => mkBody ε
  | sp :: rest, outer, ε => do
      let inner ← lowerHandleNest resTy mkBody rest (sp.label :: outer) (.extend sp.label .unit ε)
      let opCl ← sp.mkClause outer ε
      return .handle sp.label resTy inner (.lam resTy ε (.var 0)) opCl

def isNeverRetOp (opInfo : DumpEffectOp) : Bool :=
  match opInfo.tyVars, opInfo.ret with
  | [v], .var r =>
      v == r && !(opInfo.params.foldl (fun acc pt => collectTyVarsInTy 64 pt acc) []).contains v
  | _, _ => false

mutual
  def unshiftCoreTy (cTy nTy cRow nRow : Nat) : CoreTy → Except String CoreTy
    | .tvar α =>
        if α < cTy then .ok (.tvar α)
        else if α < cTy + nTy then .error "operation-polymorphic type variable escaped into external assumption"
        else .ok (.tvar (α - nTy))
    | .pair a b => return .pair (← unshiftCoreTy cTy nTy cRow nRow a) (← unshiftCoreTy cTy nTy cRow nRow b)
    | .arrow d c ef =>
        return .arrow (← unshiftCoreTy cTy nTy cRow nRow d) (← unshiftCoreTy cTy nTy cRow nRow c)
          (← unshiftCoreRow cTy nTy cRow nRow ef)
    | .record r => return .record (← unshiftCoreRow cTy nTy cRow nRow r)
    | .variant r => return .variant (← unshiftCoreRow cTy nTy cRow nRow r)
    | .array t => return .array (← unshiftCoreTy cTy nTy cRow nRow t)
    | .chanR t => return .chanR (← unshiftCoreTy cTy nTy cRow nRow t)
    | .chanW t => return .chanW (← unshiftCoreTy cTy nTy cRow nRow t)
    | .ref h t => return .ref h (← unshiftCoreTy cTy nTy cRow nRow t)
    | .task h t => return .task h (← unshiftCoreTy cTy nTy cRow nRow t)
    | .forallTy b => return .forallTy (← unshiftCoreTy (cTy + 1) nTy cRow nRow b)
    | .forallRow b => return .forallRow (← unshiftCoreTy cTy nTy (cRow + 1) nRow b)
    | other => .ok other

  def unshiftCoreRow (cTy nTy cRow nRow : Nat) : Row CoreTy → Except String (Row CoreTy)
    | .empty => .ok .empty
    | .var rv =>
        if rv < cRow then .ok (.var rv)
        else if rv < cRow + nRow then .error "operation-polymorphic row variable escaped into external assumption"
        else .ok (.var (rv - nRow))
    | .extend l p tl =>
        return .extend l (← unshiftCoreTy cTy nTy cRow nRow p) (← unshiftCoreRow cTy nTy cRow nRow tl)
end

def unshiftAssumption (nTy nRow : Nat) : VerifiedAssumption → Except String VerifiedAssumption
  | .topFnRef nm t => return .topFnRef nm (← unshiftCoreTy 0 nTy 0 nRow t)
  | .primIntrinsic op t => return .primIntrinsic op (← unshiftCoreTy 0 nTy 0 nRow t)
  | .nominalIntro en cn t => return .nominalIntro en cn (← unshiftCoreTy 0 nTy 0 nRow t)
  | .nominalElim en t => return .nominalElim en (← unshiftCoreTy 0 nTy 0 nRow t)
  | .traitMethod tr mn t => return .traitMethod tr mn (← unshiftCoreTy 0 nTy 0 nRow t)

def unshiftSigEntry (nTy nRow : Nat) (entry : String × EffEntry) : Except String (String × EffEntry) := do
  let (lbl, e) := entry
  let p ← unshiftCoreTy 0 nTy 0 nRow e.paramTy
  let r ← unshiftCoreTy 0 nTy 0 nRow e.retTy
  return (lbl, { e with paramTy := p, retTy := r })

def applyPolySubst (instTys : List CoreTy) (instRows : List (Row CoreTy)) (t : CoreTy) : CoreTy :=
  let wrapped :=
    (List.range instTys.length).foldr (fun _ acc => CoreTy.forallTy acc)
      ((List.range instRows.length).foldr (fun _ acc => CoreTy.forallRow acc) t)
  let afterTys := instTys.foldl (fun acc τ =>
      match acc with | .forallTy b => substTy0 τ b | other => other
    ) wrapped
  instRows.foldl (fun acc r =>
      match acc with | .forallRow b => substRowInTy0 r b | other => other
    ) afterTys

structure OpPolyClauseSpec where
  effName     : String
  opName      : String
  clVarName   : String
  opInfo      : DumpEffectOp
  neverRet    : Bool
  pDumpsRaw   : List DumpTy
  retDumpRaw  : DumpTy
  pCoresInner : List CoreTy
  retCoreInner : CoreTy

def exprUsesHandled (handled : List String) : Nat → DumpExpr → Bool
  | 0, _ => true
  | _ + 1, .lit _ | _ + 1, .var _ _ | _ + 1, .topFn _ _ _ _ | _ + 1, .mutGet _ _ | _ + 1, .lam _ _ _ _ => false
  | fuel + 1, .perform ef _ args _ =>
      handled.contains ef || args.any (exprUsesHandled handled fuel)
  | fuel + 1, .mask ef body _ =>
      let handled' := handled.erase ef
      !handled'.isEmpty && exprUsesHandled handled' fuel body
  | fuel + 1, .prim _ _ args _ | fuel + 1, .enumCtor _ _ args _ =>
      args.any (exprUsesHandled handled fuel)
  | fuel + 1, .letIn _ v _ b _ | fuel + 1, .letMut _ v _ b _ =>
      exprUsesHandled handled fuel v || exprUsesHandled handled fuel b
  | fuel + 1, .mutSet _ v _ | fuel + 1, .field v _ _ | fuel + 1, .variant _ v _ | fuel + 1, .resume v _ =>
      exprUsesHandled handled fuel v
  | fuel + 1, .ifElse c tb eb _ =>
      exprUsesHandled handled fuel c || exprUsesHandled handled fuel tb || exprUsesHandled handled fuel eb
  | fuel + 1, .app f args eff _ =>
      let (items, _) := flattenDumpRow eff
      items.any (fun (l, _) => handled.contains l) ||
        exprUsesHandled handled fuel f || args.any (exprUsesHandled handled fuel)
  | fuel + 1, .traitCall _ _ _ _ _ args eff _ =>
      let (items, _) := flattenDumpRow eff
      items.any (fun (l, _) => handled.contains l) || args.any (exprUsesHandled handled fuel)
  | fuel + 1, .recLit fs _ => fs.any (fun (_, fe) => exprUsesHandled handled fuel fe)
  | fuel + 1, .recUpdate base ups _ =>
      exprUsesHandled handled fuel base || ups.any (fun (_, ue) => exprUsesHandled handled fuel ue)
  | fuel + 1, .matchExpr scr arms _ =>
      exprUsesHandled handled fuel scr || arms.any (fun (_, gOpt, b) =>
        (match gOpt with | some ge => exprUsesHandled handled fuel ge | none => false) ||
          exprUsesHandled handled fuel b)
  | fuel + 1, .handle innerH body cs _ _ =>
      let rem := handled.filter (fun en => !innerH.contains en)
      (!rem.isEmpty && exprUsesHandled rem fuel body) ||
        cs.any (fun (_, _, _, _, cb) => exprUsesHandled handled fuel cb)

def lowerOpPolyBody
    (lowerDirect : LowerEnv → DumpExpr → LowerM (AnnotatedExpr × CoreTy × DumpTy))
    (g : ValidatorGlobal) (clSpecs : List OpPolyClauseSpec)
    (ct : CoreTy) (resDump : DumpTy) (cOutK : Row CoreTy) (outEff : DumpRow DumpTy) :
    Nat → List String → LowerEnv → DumpExpr →
    (LowerEnv → AnnotatedExpr → CoreTy → DumpTy → LowerM AnnotatedExpr) →
    LowerM AnnotatedExpr
  | 0, _, curEnv, _, _ =>
      throw s!"[{curEnv.fnName}] operation-polymorphic handler CPS fuel exhausted"
  | cFuel' + 1, curH, curEnv, subE, k => do
      let directInOut (dEnv : LowerEnv) (de : DumpExpr) :=
        lowerDirect { dEnv with activeEff := cOutK, activeDumpEff := outEff, nestLabels := [] } de
      if curH.isEmpty || !exprUsesHandled curH 512 subE then
        let (ann, actC, actD) ← directInOut curEnv subE
        k curEnv ann actC actD
      else
        let evalList (lEnv0 : LowerEnv) (es : List DumpExpr)
            (after : LowerEnv → List (String × CoreTy × DumpTy) → LowerM AnnotatedExpr) :
            LowerM AnnotatedExpr :=
          let chain := es.foldr
            (fun a nextStep => fun curLEnv revBs =>
              lowerOpPolyBody lowerDirect g clSpecs ct resDump cOutK outEff cFuel' curH curLEnv a
                (fun lEnv1 la ca da => do
                  let vNm := s!"$opa{lEnv1.locals.length}"
                  let lEnv2 := { lEnv1 with locals := (vNm, ca, da) :: lEnv1.locals }
                  let restAnn ← nextStep lEnv2 ((vNm, ca, da) :: revBs)
                  return .letIn la restAnn))
            (fun finalLEnv revBs => after finalLEnv revBs.reverse)
          chain lEnv0 []
        match subE with
        | .perform ef op pArgs pt =>
            if !curH.contains ef then
              evalList curEnv pArgs (fun lEnvF bs => do
                let vEs := bs.map (fun (nm, _, dt) => DumpExpr.var nm dt)
                let (ann, actC, actD) ← directInOut lEnvF (.perform ef op vEs pt)
                k lEnvF ann actC actD)
            else
              evalList curEnv pArgs (fun lEnvF bs => do
                let sp ← match clSpecs.find? (fun s => s.effName == ef && s.opName == op) with
                  | some s => pure s
                  | none => throw s!"[{lEnvF.fnName}] missing op-poly clause spec for '{ef}.{op}'"
                if bs.length != sp.pDumpsRaw.length then
                  throw s!"[{lEnvF.fnName}] perform '{ef}.{op}' arity mismatch"
                let flexTvs := if sp.neverRet then [] else sp.opInfo.tyVars
                let flexRvs := sp.opInfo.rowVars
                let initTm := if sp.neverRet then sp.opInfo.tyVars.map (fun tv => (tv, pt)) else []
                let (tmOut, rmOut) ← liftPure (unifySchemeTys 128 flexTvs flexRvs
                  (sp.pDumpsRaw ++ [sp.retDumpRaw]) (bs.map (·.2.2) ++ [pt]) (initTm, []))
                let instTys ← flexTvs.mapM (fun tv => do
                  let dt ← match tmOut.find? (fun (v, _) => v == tv) with
                    | some (_, bTy) => pure bTy
                    | none => pure .unit
                  let ctArg := lowerDumpTyFull 64 lEnvF.cfg dt
                  if !WfTy [] ctArg then
                    throw s!"[{lEnvF.fnName}] region-scoped type cannot instantiate op-poly '{ef}.{op}'"
                  return ctArg)
                let instRows ← flexRvs.mapM (fun rv => do
                  let dr ← match rmOut.find? (fun (v, _) => v == rv) with
                    | some (_, bRow) => pure bRow
                    | none => pure .empty
                  let crArg := lowerDataRowFull 64 lEnvF.cfg dr
                  if !WfRow [] crArg then
                    throw s!"[{lEnvF.fnName}] region-scoped row cannot instantiate op-poly '{ef}.{op}'"
                  return crArg)
                let instParams := sp.pCoresInner.map (applyPolySubst instTys instRows)
                let instRet :=
                  if sp.neverRet then CoreTy.variant .empty
                  else applyPolySubst instTys instRows sp.retCoreInner
                let coercedArgs ← (bs.zip instParams).mapM (fun ((nm, actC, _), expC) => do
                  let vIdx ← match findLocalVar lEnvF.locals nm with
                    | some (i, _, _) => pure i
                    | none => throw s!"[{lEnvF.fnName}] op-poly arg temporary out of scope"
                  liftPure (coerceAnn 16 actC expC (.var vIdx)))
                let clIdx ← match findLocalVar lEnvF.locals sp.clVarName with
                  | some (i, _, _) => pure i
                  | none => throw s!"[{lEnvF.fnName}] op-poly clause binding out of scope"
                let withTys := instTys.foldl (fun acc τ => AnnotatedExpr.tyApp τ acc) (.var clIdx)
                let polyInst := instRows.foldl (fun acc r => AnnotatedExpr.rowApp r acc) withTys
                let contLam ←
                  if sp.neverRet then
                    pure (AnnotatedExpr.lam (.variant .empty) cOutK (.absurdVar ct (.var 0)))
                  else do
                    let retTarget := lowerDumpTyFull 64 lEnvF.cfg pt
                    let coercedRes ← liftPure (coerceAnn 16 instRet retTarget (.var 0))
                    let vResNm := s!"$opres{lEnvF.locals.length}"
                    let envK := {
                      lEnvF with
                      locals := (vResNm, retTarget, pt) :: ("$opraw", instRet, pt) :: lEnvF.locals
                    }
                    let kBody ← k envK (.var 0) retTarget pt
                    pure (AnnotatedExpr.lam instRet cOutK (.letIn coercedRes (.conv ct kBody)))
                return .app (.app polyInst (tupleAnnExpr coercedArgs)) contLam)
        | .letIn x v vt b _ =>
            lowerOpPolyBody lowerDirect g clSpecs ct resDump cOutK outEff cFuel' curH curEnv v
              (fun env1 lv vc _ => do
                let cvt := lowerDumpTyFull 64 env1.cfg vt
                let lvC ← liftPure (coerceAnn 16 vc cvt lv)
                let env2 := { env1 with locals := (x, cvt, vt) :: env1.locals }
                let bAnn ← lowerOpPolyBody lowerDirect g clSpecs ct resDump cOutK outEff cFuel' curH env2 b k
                return .letIn lvC bAnn)
        | .ifElse c tb eb it =>
            lowerOpPolyBody lowerDirect g clSpecs ct resDump cOutK outEff cFuel' curH curEnv c
              (fun env1 lc cc _ => do
                let lcB ← liftPure (coerceAnn 16 cc .bool lc)
                let itCore := lowerDumpTyFull 64 env1.cfg it
                let kJoinNm := s!"$kif{env1.locals.length}"
                let kJoinTy := CoreTy.arrow itCore ct cOutK
                let kJoinArgNm := s!"$kifv{env1.locals.length}"
                let kJoinBody ← k { env1 with locals := (kJoinArgNm, itCore, it) :: env1.locals }
                  (.var 0) itCore it
                let envJ := { env1 with locals := (kJoinNm, kJoinTy, .unit) :: env1.locals }
                let callJoin := fun (jEnv : LowerEnv) (brAnn : AnnotatedExpr) (brC : CoreTy) (_ : DumpTy) => do
                  let brC' ← liftPure (coerceAnn 16 brC itCore brAnn)
                  match findLocalVar jEnv.locals kJoinNm with
                  | some (ji, _, _) => return AnnotatedExpr.app (.var ji) brC'
                  | none => throw s!"[{jEnv.fnName}] op-poly if join continuation out of scope"
                let tbAnn ← lowerOpPolyBody lowerDirect g clSpecs ct resDump cOutK outEff cFuel' curH envJ tb callJoin
                let ebAnn ← lowerOpPolyBody lowerDirect g clSpecs ct resDump cOutK outEff cFuel' curH envJ eb callJoin
                return .letIn (.lam itCore cOutK kJoinBody) (.ifElse lcB tbAnn ebAnn))
        | .prim pop elOpt pArgs pt =>
            evalList curEnv pArgs (fun lEnvF bs => do
              let vEs := bs.map (fun (nm, _, dt) => DumpExpr.var nm dt)
              let (ann, actC, actD) ← directInOut lEnvF (.prim pop elOpt vEs pt)
              k lEnvF ann actC actD)
        | .app f aArgs aEff at_ =>
            let (efItems, _) := flattenDumpRow aEff
            if efItems.any (fun (l, _) => curH.contains l) then
              throw s!"[{curEnv.fnName}] indirect call with operation-polymorphic effect"
            evalList curEnv (f :: aArgs) (fun lEnvF bs => do
              match bs with
              | (fnm, _, fdt) :: argBs =>
                  let vEs := argBs.map (fun (nm, _, dt) => DumpExpr.var nm dt)
                  let (ann, actC, actD) ← directInOut lEnvF (.app (.var fnm fdt) vEs aEff at_)
                  k lEnvF ann actC actD
              | [] => throw s!"[{lEnvF.fnName}] unreachable empty app evalList")
        | .traitCall tr mn stTy exTys rArgs tArgs tEf tt =>
            let (efItems, _) := flattenDumpRow tEf
            if efItems.any (fun (l, _) => curH.contains l) then
              throw s!"[{curEnv.fnName}] traitCall with operation-polymorphic effect"
            evalList curEnv tArgs (fun lEnvF bs => do
              let vEs := bs.map (fun (nm, _, dt) => DumpExpr.var nm dt)
              let (ann, actC, actD) ← directInOut lEnvF (.traitCall tr mn stTy exTys rArgs vEs tEf tt)
              k lEnvF ann actC actD)
        | .field tg lbl ft =>
            evalList curEnv [tg] (fun lEnvF bs => do
              match bs with
              | [(nm, _, dt)] =>
                  let (ann, actC, actD) ← directInOut lEnvF (.field (.var nm dt) lbl ft)
                  k lEnvF ann actC actD
              | _ => throw s!"[{lEnvF.fnName}] unreachable field evalList")
        | .variant ctor pay vt =>
            evalList curEnv [pay] (fun lEnvF bs => do
              match bs with
              | [(nm, _, dt)] =>
                  let (ann, actC, actD) ← directInOut lEnvF (.variant ctor (.var nm dt) vt)
                  k lEnvF ann actC actD
              | _ => throw s!"[{lEnvF.fnName}] unreachable variant evalList")
        | .enumCtor en cn cArgs et =>
            evalList curEnv cArgs (fun lEnvF bs => do
              let vEs := bs.map (fun (nm, _, dt) => DumpExpr.var nm dt)
              let (ann, actC, actD) ← directInOut lEnvF (.enumCtor en cn vEs et)
              k lEnvF ann actC actD)
        | .recLit fs rt =>
            evalList curEnv (fs.map Prod.snd) (fun lEnvF bs => do
              let vFs := (fs.map Prod.fst).zip (bs.map (fun (nm, _, dt) => DumpExpr.var nm dt))
              let (ann, actC, actD) ← directInOut lEnvF (.recLit vFs rt)
              k lEnvF ann actC actD)
        | .recUpdate base ups rt =>
            evalList curEnv (base :: ups.map Prod.snd) (fun lEnvF bs => do
              match bs with
              | (bnm, _, bdt) :: upBs =>
                  let vUps := (ups.map Prod.fst).zip (upBs.map (fun (nm, _, dt) => DumpExpr.var nm dt))
                  let (ann, actC, actD) ← directInOut lEnvF (.recUpdate (.var bnm bdt) vUps rt)
                  k lEnvF ann actC actD
              | [] => throw s!"[{lEnvF.fnName}] unreachable recUpdate evalList")
        | .mutSet x v vt =>
            evalList curEnv [v] (fun lEnvF bs => do
              match bs with
              | [(nm, _, dt)] =>
                  let (ann, actC, actD) ← directInOut lEnvF (.mutSet x (.var nm dt) vt)
                  k lEnvF ann actC actD
              | _ => throw s!"[{lEnvF.fnName}] unreachable mutSet evalList")
        | .mask mef mbody _ =>
            lowerOpPolyBody lowerDirect g clSpecs ct resDump cOutK outEff cFuel' (curH.erase mef) curEnv mbody k
        | .matchExpr scr arms mt =>
            lowerOpPolyBody lowerDirect g clSpecs ct resDump cOutK outEff cFuel' curH curEnv scr
              (fun env1 lscr scrC scrD => do
                if arms.isEmpty then
                  throw s!"[{env1.fnName}] match must have at least one arm"
                let mtCore := lowerDumpTyFull 64 env1.cfg mt
                let kJoinNm := s!"$kmat{env1.locals.length}"
                let kJoinTy := CoreTy.arrow mtCore ct cOutK
                let kJoinArgNm := s!"$kmatv{env1.locals.length}"
                let kJoinBody ← k { env1 with locals := (kJoinArgNm, mtCore, mt) :: env1.locals }
                  (.var 0) mtCore mt
                let envWithJ := { env1 with locals := (kJoinNm, kJoinTy, .unit) :: env1.locals }
                let scrOcc := s!"$ops{envWithJ.locals.length}"
                let armData ← (arms.zipIdx).mapM (fun ((pat, gOpt, armBody), i) => do
                  let verifiedBinds ← liftPure (checkDumpPat 128 g scrD pat)
                  let binds := verifiedBinds.map (fun (nm, pt) => (nm, lowerDumpTyFull 64 envWithJ.cfg pt, pt))
                  let jn := s!"$opj{envWithJ.locals.length}_{i}"
                  let jTy := CoreTy.arrow (tupleCoreTy (binds.map (fun (_, c, _) => c))) ct cOutK
                  let mkLam := fun (locs : List (String × CoreTy × DumpTy)) =>
                    wrapLamParams binds cOutK locs (fun locs' =>
                      lowerOpPolyBody lowerDirect g clSpecs ct resDump cOutK outEff cFuel' curH
                        { envWithJ with locals := locs' } armBody
                        (fun jEnv brAnn brC _ => do
                          let brC' ← liftPure (coerceAnn 16 brC mtCore brAnn)
                          match findLocalVar jEnv.locals kJoinNm with
                          | some (ji, _, _) => return AnnotatedExpr.app (.var ji) brC'
                          | none => throw s!"[{jEnv.fnName}] op-poly match join continuation out of scope"))
                  let row : MatchRow :=
                    { pats := [(scrOcc, pat)], binds := [], guard := gOpt, join := jn,
                      joinArgs := binds.map (fun (nm, _, _) => nm) }
                  return ((jn, jTy, mkLam), row))
                let guardChk := fun (gEnv : LowerEnv) (ge : DumpExpr) (expC : CoreTy) (expD : DumpTy) => do
                  let (ga, gc, gd) ← directInOut gEnv ge
                  if !dumpTyEq 128 gd expD then
                    throw s!"[{gEnv.fnName}] match guard DumpTy mismatch"
                  liftPure (coerceAnn 16 gc expC ga)
                let tree ← bindArmJoins (armData.map Prod.fst) ((scrOcc, scrC, scrD) :: envWithJ.locals)
                  (fun locs' => compileMatchRows guardChk g ct resDump 256
                    { envWithJ with locals := locs', activeEff := cOutK, activeDumpEff := outEff } (armData.map Prod.snd))
                return .letIn (.lam mtCore cOutK kJoinBody) (.letIn lscr tree))
        | _ =>
            throw s!"[{curEnv.fnName}] unsupported construct inside operation-polymorphic handle body"

def lowerExprInfer : Nat → ValidatorGlobal → LowerEnv → DumpExpr → LowerM (AnnotatedExpr × CoreTy × DumpTy)
  | 0, _, env, _ =>
      throw s!"[{env.fnName}] lowerExprInfer: fuel exhausted"
  | fuel' + 1, g, env, e => do
      let dLen := env.locals.length
      let lTy (t : DumpTy) := lowerDumpTyFull 64 env.cfg t
      let lEff (r : DumpRow DumpTy) := lowerEffRowFull 64 env.cfg r
      let chk (env' : LowerEnv) (sub : DumpExpr) (expCore : CoreTy) (expDump : DumpTy) : LowerM AnnotatedExpr := do
        let (ann, actCore, actDump) ← lowerExprInfer fuel' g env' sub
        if !dumpTyEq 128 actDump expDump then
          throw s!"[{env'.fnName}] subexpression DumpTy mismatch"
        liftPure (coerceAnn 16 actCore expCore ann)
      match e with
      | .lit .unit => return (.unit, .unit, .unit)
      | .lit (.int n) => return (.lit n, .int, .int)
      | .lit (.int64 s) => return (.int64Lit s, .int64, .int64)
      | .lit (.float s) => return (.floatLit s, .float, .float)
      | .lit (.bool b) => return (.boolLit b, .bool, .bool)
      | .lit (.str s) => return (.strLit s, .str, .str)
      | .var x t =>
          match findLocalVar env.locals x with
          | some (idx, ltCore, ltDump) =>
              if !dumpTyEq 128 ltDump t then
                throw s!"[{env.fnName}] local variable '{x}' annotation mismatch"
              let ct := lTy t
              let c ← liftPure (coerceAnn 16 ltCore ct (.var idx))
              return (c, ct, ltDump)
          | none =>
              throw s!"[{env.fnName}] unbound local variable '{x}'"
      | .mutGet x t =>
          match env.muts.find? (fun m => m.name == x) with
          | some m =>
              if !dumpTyEq 128 m.dumpTy t then
                throw s!"[{env.fnName}] mutGet '{x}' annotation mismatch"
              let ct := lTy t
              let raw := AnnotatedExpr.perform m.effLabel (.inj (.extend "set" m.cellTy .empty) "get" .unit)
              let c ← liftPure (coerceAnn 16 m.cellTy ct raw)
              return (c, ct, m.dumpTy)
          | none =>
              throw s!"[{env.fnName}] unbound mutable variable '{x}' in mutGet"
      | .mutSet x v vt =>
          match env.muts.find? (fun m => m.name == x) with
          | some m =>
              if !dumpTyEq 128 m.dumpTy vt then
                throw s!"[{env.fnName}] mutSet '{x}' type mismatch"
              let lv ← chk env v m.cellTy m.dumpTy
              let req := AnnotatedExpr.conv (mutCellParamTy m.cellTy)
                (.inj (.extend "get" .unit .empty) "set" lv)
              return (.letIn (.perform m.effLabel req) .unit, .unit, .unit)
          | none =>
              throw s!"[{env.fnName}] unbound mutable variable '{x}' in mutSet"
      | .letIn x v vt b t =>
          let cvt := lTy vt
          let ct := lTy t
          let lv ← chk env v cvt vt
          let lb ← chk { env with locals := (x, cvt, vt) :: env.locals } b ct t
          return (.letIn lv lb, ct, t)
      | .letMut x v vt b t =>
          let cvt := lTy vt
          let ct := lTy t
          let lv ← chk env v cvt vt
          let label ← match localMutLabelIds x b with
            | [] => pure s!"Local({x})$direct"
            | [id] => pure s!"Local({x})${id}"
            | _ => throw s!"[{env.fnName}] 'let mut {x}' scope names several capture labels"
          let ε := env.activeEff
          registerEffSig label { paramTy := mutCellParamTy cvt, retTy := cvt, mode := .control }
          let initName := s!"$mutInit{dLen}"
          let env' := {
            env with
            locals := (initName, cvt, vt) :: env.locals
            muts := { name := x, cellTy := cvt, dumpTy := vt, effLabel := label } :: env.muts
            activeEff := .extend label .unit ε
            cfg := { env.cfg with keepLocals := label :: env.cfg.keepLocals }
          }
          let lb ← chk env' b (lowerDumpTyFull 64 env'.cfg t) t
          let answerTy := CoreTy.arrow cvt ct ε
          let handled := AnnotatedExpr.handle label answerTy (.conv ct lb)
            (mutCellRetClause cvt ct ε) (mutCellOpClause cvt ct ε)
          return (.letIn lv (.app handled (.var 0)), ct, t)
      | .ifElse c tb eb t =>
          let ct := lTy t
          let lc ← chk env c .bool .bool
          let ltb ← chk env tb ct t
          let leb ← chk env eb ct t
          return (.ifElse lc ltb leb, ct, t)
      | .lam ps b eff t =>
          let cPs := ps.map (fun (nm, pt) => (nm, lTy pt, pt))
          let cEff := lEff eff
          let mut bDumpRef : DumpTy := .unit
          let (lamAnn, bodyDumpTy) ← do
            let stBefore ← get
            -- Infer body once under parameter environment to obtain verified return type without trusting `t`
            let probeLocs := match cPs with
              | [] => ("_unit", .unit, .unit) :: env.locals
              | [(x, pct, pdt)] => (x, pct, pdt) :: env.locals
              | _ =>
                  let domTy := tupleCoreTy (cPs.map (fun (_, c, _) => c))
                  cPs.reverse ++ [("_tup", domTy, .unit)] ++ env.locals
            let (_, _, inferredBodyDump) ← lowerExprInfer fuel' g
              { env with locals := probeLocs, activeEff := cEff, activeDumpEff := eff, nestLabels := [] } b
            set stBefore
            let cCod := lTy inferredBodyDump
            let builtLam ← wrapLamParams cPs cEff env.locals (fun locs' =>
                chk { env with locals := locs', activeEff := cEff, activeDumpEff := eff, nestLabels := [] } b cCod inferredBodyDump
              )
            pure (builtLam, inferredBodyDump)
          let _ := bDumpRef
          let arrowDump := DumpTy.arrow (ps.map Prod.snd) bodyDumpTy eff
          if !dumpTyEq 128 arrowDump t then
            throw s!"[{env.fnName}] lam annotation does not match verified body type"
          let builtCore := CoreTy.arrow (tupleCoreTy (cPs.map (fun (_, c, _) => c))) (lTy bodyDumpTy) cEff
          let ct := lTy t
          let out ← liftPure (coerceAnn 16 builtCore ct lamAnn)
          return (out, ct, arrowDump)
      | .app f args eff t =>
          if !effCoversRow env.activeDumpEff eff then
            throw s!"[{env.fnName}] app effect row not covered by active effect row"
          let (lf, tfCore, tfDump) ← lowerExprInfer fuel' g env f
          match tfDump, tfCore with
          | .arrow psDump retDump fnEffDump, .arrow _ cRet cFnEff =>
              if psDump.length != args.length then
                throw s!"[{env.fnName}] app argument count mismatch"
              if !effCoversRow env.activeDumpEff fnEffDump || !dumpTyEq 128 retDump t then
                throw s!"[{env.fnName}] app return or effect mismatch"
              let cPs := psDump.map lTy
              let lArgs ← (args.zip (cPs.zip psDump)).mapM (fun (a, (pCore, pDump)) =>
                  chk env a pCore pDump
                )
              let callAnn := maskedCallAnn (callMasks env.nestLabels env.activeEff cFnEff) lf lArgs
              let ct := lTy t
              let out ← liftPure (coerceAnn 16 cRet ct callAnn)
              return (out, ct, retDump)
          | _, _ =>
              throw s!"[{env.fnName}] app callee is not an arrow"
      | .recLit fs t =>
          let ct := lTy t
          let (_, _, loweredRev, dumpFsRev) ← fs.foldlM
            (fun (curLocs, idx, accCore, accDump) (lbl, fe) => do
                let (lfe, fCore, fDump) ← lowerExprInfer fuel' g { env with locals := curLocs } fe
                let nextLocs := (s!"_rf{idx}", fCore, fDump) :: curLocs
                return (nextLocs, idx + 1, (lbl, lfe, fCore) :: accCore, (lbl, fDump) :: accDump)
              ) (env.locals, 0, [], [])
          let builtDumpRow := dumpFsRev.reverse.foldr (fun (l, ft) acc => DumpRow.extend l ft acc) DumpRow.empty
          if !dumpTyEq 128 (.record builtDumpRow) t then
            throw s!"[{env.fnName}] recLit annotation mismatch"
          let out ← packSortedRecordLet loweredRev.reverse dLen [] ct
          return (out, ct, .record builtDumpRow)
      | .field tg lbl t =>
          let (ltg, tTgCore, tTgDump) ← lowerExprInfer fuel' g env tg
          let fieldDump ← match tTgDump with
            | .record rDump =>
                match deleteFirstDumpRow lbl rDump with
                | some (fd, _) =>
                    if dumpTyEq 128 fd t then pure fd
                    else throw s!"[{env.fnName}] field '{lbl}' type mismatch"
                | none => throw s!"[{env.fnName}] missing field '{lbl}' in DumpTy record"
            | _ => throw s!"[{env.fnName}] field projection on non-record DumpTy"
          match tTgCore with
          | .record rowCore =>
              match lookupRowDec lbl rowCore with
              | some ftCore =>
                  let ct := lTy t
                  let out ← liftPure (coerceAnn 16 ftCore ct (.recSelect ltg lbl))
                  return (out, ct, fieldDump)
              | none => throw s!"[{env.fnName}] missing field '{lbl}' in lowered CoreTy record"
          | _ => throw s!"[{env.fnName}] field projection on non-record CoreTy"
      | .recUpdate base ups t =>
          let ct := lTy t
          let (lbase, tBaseCore, tBaseDump) ← lowerExprInfer fuel' g env base
          let rBaseDump ← match tBaseDump with
            | .record r => pure r
            | _ => throw s!"[{env.fnName}] recUpdate base is not a record"
          let rBaseCore ← match tBaseCore with
            | .record r => pure r
            | _ => throw s!"[{env.fnName}] recUpdate lowered base is not a record"
          let startLocs := ("_ru_base", tBaseCore, tBaseDump) :: env.locals
          let (finalLocs, _, upsRev, dumpUpsRev) ← ups.foldlM
            (fun (curLocs, idx, accCore, accDump) (lbl, ue) => do
                let bindDepth := curLocs.length
                let (lue, utCore, utDump) ← lowerExprInfer fuel' g { env with locals := curLocs } ue
                let nextLocs := (s!"_ru_{idx}", utCore, utDump) :: curLocs
                return (nextLocs, idx + 1, (lbl, lue, bindDepth, utCore) :: accCore, (lbl, utDump) :: accDump)
              ) (startLocs, 0, [], [])
          let expDumpRow ← match applyDumpRecUpdates rBaseDump dumpUpsRev.reverse with
            | some r => pure r
            | none => throw s!"[{env.fnName}] recUpdate updates missing field in base record"
          if !dumpTyEq 128 (.record expDumpRow) t then
            throw s!"[{env.fnName}] recUpdate result annotation mismatch"
          let out ← packRecUpdateLet lbase upsRev.reverse dLen finalLocs.length rBaseCore ct
          return (out, ct, .record expDumpRow)
      | .variant ctor pay t =>
          let (lpay, tPayCore, tPayDump) ← lowerExprInfer fuel' g env pay
          let _ ← match t with
            | .variant rDump =>
                match deleteFirstDumpRow ctor rDump with
                | some (cptDump, _) =>
                    if dumpTyEq 128 tPayDump cptDump then pure ()
                    else throw s!"[{env.fnName}] variant '{ctor}' payload mismatch"
                | none => throw s!"[{env.fnName}] variant '{ctor}' absent from DumpTy row"
            | _ => throw s!"[{env.fnName}] variant injection expects variant DumpTy"
          let ct := lTy t
          match ct with
          | .variant rowCore =>
              match deleteFirst ctor rowCore with
              | some (cptCore, restRow) =>
                  let cPay ← liftPure (coerceAnn 16 tPayCore cptCore lpay)
                  return (.conv ct (.inj restRow ctor cPay), ct, t)
              | none => throw s!"[{env.fnName}] variant '{ctor}' absent from lowered CoreTy row"
          | _ => throw s!"[{env.fnName}] variant injection expects variant CoreTy"
      | .topFn nm ts rs t =>
          let decl ← match g.fns.find? (fun f => f.name == nm) with
            | some d => pure d
            | none => throw s!"[{env.fnName}] unknown topFn '{nm}'"
          if ts.length != decl.tyVars.length || rs.length != decl.rowVars.length then
            throw s!"[{env.fnName}] topFn '{nm}' quantifier arity mismatch"
          let tm := decl.tyVars.zip ts
          let rm := decl.rowVars.zip rs
          let declArrow := DumpTy.arrow
            (decl.params.map (fun (_, pt) => substDumpTy 128 tm rm pt))
            (substDumpTy 128 tm rm decl.ret)
            (substDumpRow 128 tm rm decl.eff)
          if !dumpTyEq 128 declArrow t then
            throw s!"[{env.fnName}] topFn '{nm}' annotation mismatch against declaration table"
          let declCoreTy := lTy declArrow
          let ct := lTy t
          let refVar ← allocVerifiedVar dLen (.topFnRef nm declCoreTy)
          let out ← liftPure (coerceAnn 16 declCoreTy ct refVar)
          return (out, ct, declArrow)
      | .enumCtor en cn args t =>
          let tyArgs ← match t with
            | .enumTy nm as =>
                if nm == en then pure as
                else throw s!"[{env.fnName}] enumCtor '{en}' vs '{nm}'"
            | _ => throw s!"[{env.fnName}] enumCtor expects enum type"
          let eInfo ← match g.enums.find? (fun ei => ei.name == en) with
            | some i => pure i
            | none => throw s!"[{env.fnName}] unknown enum '{en}'"
          let cInfo ← match eInfo.ctors.find? (fun ci => ci.name == cn) with
            | some c => pure c
            | none => throw s!"[{env.fnName}] unknown constructor '{en}.{cn}'"
          if tyArgs.length != eInfo.tyVars.length || args.length != cInfo.fields.length then
            throw s!"[{env.fnName}] enumCtor '{en}.{cn}' arity mismatch"
          let tm := eInfo.tyVars.zip tyArgs
          let expFieldDumps := cInfo.fields.map (substDumpTy 128 tm [])
          let expFieldCores := expFieldDumps.map lTy
          let lArgs ← (args.zip (expFieldCores.zip expFieldDumps)).mapM (fun (a, (fc, fd)) =>
              chk env a fc fd
            )
          let verifiedEnumDump := DumpTy.enumTy en tyArgs
          let verifiedEnumCore := lTy verifiedEnumDump
          let domCore := tupleCoreTy expFieldCores
          let ctorFn ← allocVerifiedVar dLen (.nominalIntro en cn (.arrow domCore verifiedEnumCore .empty))
          return (.app ctorFn (tupleAnnExpr lArgs), verifiedEnumCore, verifiedEnumDump)
      | .prim "add" none [a, b] .int =>
          let la ← chk env a .int .int
          let lb ← chk env b .int .int
          return (.add la lb, .int, .int)
      | .prim op elOpt args t =>
          let lArgs ← match op, args with
            | "runSt", [.lam ps b eff lamTy]
            | "asyncScope", [.lam ps b eff lamTy] => do
                let cPs := ps.map (fun (nm, pt) => (nm, lTy pt, pt))
                let cEff := withAmbientLocals env.activeEff (lEff eff)
                let stBefore ← get
                let probeLocs := match cPs with
                  | [] => ("_unit", .unit, .unit) :: env.locals
                  | [(x, pct, pdt)] => (x, pct, pdt) :: env.locals
                  | _ =>
                      let domTy := tupleCoreTy (cPs.map (fun (_, c, _) => c))
                      cPs.reverse ++ [("_tup", domTy, .unit)] ++ env.locals
                let (_, _, inferredBodyDump) ← lowerExprInfer fuel' g
                  { env with locals := probeLocs, activeEff := cEff, activeDumpEff := eff, nestLabels := [] } b
                set stBefore
                let cCod := lTy inferredBodyDump
                let builtLam ← wrapLamParams cPs cEff env.locals (fun locs' =>
                    chk { env with locals := locs', activeEff := cEff, activeDumpEff := eff, nestLabels := [] } b cCod inferredBodyDump
                  )
                let arrowDump := DumpTy.arrow (ps.map Prod.snd) inferredBodyDump eff
                if !dumpTyEq 128 arrowDump lamTy then
                  throw s!"[{env.fnName}] {op} thunk lam annotation does not match verified body type"
                let builtCore := CoreTy.arrow (tupleCoreTy (cPs.map (fun (_, c, _) => c))) cCod cEff
                pure [(builtLam, builtCore, arrowDump)]
            | _, _ => args.mapM (lowerExprInfer fuel' g env)
          let argDumps := lArgs.map (fun (_, _, dt) => dt)
          let argCores := lArgs.map (fun (_, ct, _) => ct)
          let verifiedRetDump ← liftPure (checkDumpPrim env.toValidatorCtx op elOpt argDumps t)
          let verifiedRetCore := lTy verifiedRetDump
          let domCore := tupleCoreTy argCores
          let pEff := primCoreEffect env op
          let primFn ← allocVerifiedVar dLen (.primIntrinsic op (.arrow domCore verifiedRetCore pEff))
          let rawCall := AnnotatedExpr.app primFn (tupleAnnExpr (lArgs.map (fun (a, _, _) => a)))
          let ct := lTy t
          let out ← liftPure (coerceAnn 16 verifiedRetCore ct rawCall)
          return (out, ct, verifiedRetDump)
      | .traitCall tr mn selfTy extraTys rowArgs args ef t =>
          let lArgs ← args.mapM (lowerExprInfer fuel' g env)
          let argDumps := lArgs.map (fun (_, _, dt) => dt)
          let (expParamsDump, expRetDump, expEffDump) ←
            liftPure (verifyTraitCallAgainstDecl g env.toValidatorCtx tr mn selfTy extraTys rowArgs argDumps ef t)
          let expParamCores := expParamsDump.map lTy
          let coercedArgs ← (lArgs.zip expParamCores).mapM (fun ((ann, actC, _), expC) =>
              liftPure (coerceAnn 16 actC expC ann)
            )
          let domCore := tupleCoreTy expParamCores
          let verifiedRetCore := lTy expRetDump
          let cEf := lEff expEffDump
          let trFn ← allocVerifiedVar dLen (.traitMethod tr mn (.arrow domCore verifiedRetCore cEf))
          let rawCall := maskedCallAnn (callMasks env.nestLabels env.activeEff cEf) trFn coercedArgs
          let ct := lTy t
          let out ← liftPure (coerceAnn 16 verifiedRetCore ct rawCall)
          return (out, ct, expRetDump)
      | .perform ef op args t =>
          let eInfo ← match g.effects.find? (fun ei => ei.name == ef) with
            | some i => pure i
            | none => throw s!"[{env.fnName}] unknown effect '{ef}'"
          let opInfo ← match eInfo.ops.find? (fun o => o.name == op) with
            | some o => pure o
            | none => throw s!"[{env.fnName}] unknown operation '{ef}.{op}'"
          let (actItems, _) := flattenDumpRow env.activeDumpEff
          let effArgs ← match actItems.find? (fun (l, _) => l == ef) with
            | some (_, .enumTy "$args" as) => pure as
            | some (_, _) => pure []
            | none => throw s!"[{env.fnName}] effect '{ef}' is not an explicit label of the active effect row"
          if effArgs.length != eInfo.tyParams.length then
            throw s!"[{env.fnName}] effect '{ef}' type argument count mismatch"
          if !opInfo.rowVars.isEmpty then
            throw s!"[{env.fnName}] unhandled row-polymorphic operation '{ef}.{op}'"
          let neverRet := isNeverRetOp opInfo
          if !opInfo.tyVars.isEmpty && !neverRet then
            throw s!"[{env.fnName}] unhandled operation-polymorphic '{ef}.{op}'"
          if args.length != opInfo.params.length then
            throw s!"[{env.fnName}] perform '{ef}.{op}' arity mismatch"
          let tm := eInfo.tyParams.zip effArgs
          let pDumps := opInfo.params.map (substDumpTy 128 tm [])
          let pCores := pDumps.map lTy
          let lArgs ← (args.zip (pCores.zip pDumps)).mapM (fun (a, (pc, pd)) => chk env a pc pd)
          let argKeys := effArgs.map (fun a => encodeCoreTyKey 32 (lTy a))
          let label := effOpLabel ef argKeys op
          let ct := lTy t
          let masks := env.nestLabels.filter (· == label)
          let performAnn :=
            if masks.isEmpty then AnnotatedExpr.perform label (tupleAnnExpr lArgs)
            else .letIn (tupleAnnExpr lArgs) (maskWrap masks (.perform label (.var 0)))
          if neverRet then
            registerEffSig label { paramTy := tupleCoreTy pCores, retTy := .variant .empty, mode := .control }
            return (.absurdVar ct performAnn, ct, t)
          else
            let retDump := substDumpTy 128 tm [] opInfo.ret
            if !dumpTyEq 128 retDump t then
              throw s!"[{env.fnName}] perform '{ef}.{op}' result annotation does not match its declaration"
            let retCore := lTy retDump
            registerEffSig label { paramTy := tupleCoreTy pCores, retTy := retCore, mode := .control }
            return (performAnn, retCore, t)
      | .matchExpr scr arms t =>
          if arms.isEmpty then
            throw s!"[{env.fnName}] match must have at least one arm"
          let ct := lTy t
          let (lscr, tScrCore, tScrDump) ← lowerExprInfer fuel' g env scr
          let scrOcc := s!"$s{dLen}"
          let armData ← (arms.zipIdx).mapM (fun ((pat, gOpt, body), i) => do
            let verifiedBinds ← liftPure (checkDumpPat 128 g tScrDump pat)
            let binds := verifiedBinds.map (fun (nm, pt) => (nm, lTy pt, pt))
            let jn := s!"$j{dLen}_{i}"
            let jTy := CoreTy.arrow (tupleCoreTy (binds.map (fun (_, c, _) => c))) ct env.activeEff
            let mkLam := fun (locs : List (String × CoreTy × DumpTy)) =>
              wrapLamParams binds env.activeEff locs (fun locs' => chk { env with locals := locs' } body ct t)
            let row : MatchRow :=
              { pats := [(scrOcc, pat)], binds := [], guard := gOpt, join := jn,
                joinArgs := binds.map (fun (nm, _, _) => nm) }
            return ((jn, jTy, mkLam), row))
          let tree ← bindArmJoins (armData.map Prod.fst) ((scrOcc, tScrCore, tScrDump) :: env.locals)
            (fun locs' => compileMatchRows chk g ct t 256 { env with locals := locs' } (armData.map Prod.snd))
          return (.letIn lscr tree, ct, t)
      | .handle handled body clauses outEff t =>
          if !effCoversRow env.activeDumpEff outEff then
            throw s!"[{env.fnName}] handle outerEff not covered by active effect row"
          let effPayloads ← liftPure (verifyHandleClausesAndPayloads g env.fnName handled clauses)
          let innerDump := effPayloads.foldr (fun (en, pay) acc => DumpRow.extend en pay acc) outEff
          let ct := lTy t
          let cOut := lEff outEff
          let cOutK := withAmbientLocals env.activeEff cOut
          let hasOpPoly ← effPayloads.anyM (fun (en, _) => do
            let eInfo ← match g.effects.find? (fun ei => ei.name == en) with
              | some i => pure i
              | none => throw s!"[{env.fnName}] handle references unknown effect '{en}'"
            return eInfo.ops.any (fun opInfo =>
              !opInfo.rowVars.isEmpty || (!opInfo.tyVars.isEmpty && !isNeverRetOp opInfo)))
          if !hasOpPoly then
            let specLists ← effPayloads.mapM (fun (en, pay) => do
              let eInfo ← match g.effects.find? (fun ei => ei.name == en) with
                | some i => pure i
                | none => throw s!"[{env.fnName}] handle references unknown effect '{en}'"
              let effArgs := match pay with
                | .enumTy "$args" as => as
                | _ => []
              if effArgs.length != eInfo.tyParams.length then
                throw s!"[{env.fnName}] effect '{en}' type argument count mismatch in handle"
              let tm := eInfo.tyParams.zip effArgs
              let argKeys := effArgs.map (fun a => encodeCoreTyKey 32 (lTy a))
              eInfo.ops.mapM (fun opInfo => do
                let neverRet := isNeverRetOp opInfo
                let (ps, cb) ← match clauses.find? (fun (ce, co, _, _, _) => ce == en && co == opInfo.name) with
                  | some (_, _, ps, _, cb) => pure (ps, cb)
                  | none => throw s!"[{env.fnName}] handler for '{en}' missing clause '{opInfo.name}'"
                if ps.length != opInfo.params.length then
                  throw s!"[{env.fnName}] handler clause '{en}.{opInfo.name}' arity mismatch"
                let pDumps := opInfo.params.map (substDumpTy 128 tm [])
                let pCores := pDumps.map lTy
                let paramTy := tupleCoreTy pCores
                let retDump := substDumpTy 128 tm [] opInfo.ret
                let retTy := if neverRet then CoreTy.variant .empty else lTy retDump
                let label := effOpLabel en argKeys opInfo.name
                registerEffSig label { paramTy := paramTy, retTy := retTy, mode := .control }
                let psInfo := (ps.map Prod.fst).zip (pCores.zip pDumps)
                let resumeName := s!"$resume{dLen}"
                let mkClause := fun (outer : List String) (ε : Row CoreTy) => do
                  let kTy := CoreTy.arrow retTy ct ε
                  let clBody ← unpackTupleParams psInfo (fun locs' =>
                    chk {
                      env with
                      locals := locs'
                      activeEff := ε
                      activeDumpEff := outEff
                      resumeOpt := some (retTy, retDump, ct, t, ε)
                      resumeLocal := some resumeName
                      nestLabels := outer
                    } cb ct t
                  ) ((resumeName, kTy, .unit) :: ("$hp", paramTy, .unit) :: env.locals) 1
                  return AnnotatedExpr.lam paramTy ε (.lam kTy ε (.conv ct clBody))
                return ({ label := label, mkClause := mkClause } : HandleOpSpec)))
            let specs := specLists.flatten
            let tree ← lowerHandleNest ct (fun ε => do
              let b ← chk { env with activeEff := ε, activeDumpEff := innerDump, nestLabels := [] } body ct t
              return .conv ct b) specs [] cOutK
            let masks := callMasks env.nestLabels env.activeEff cOutK
            return (maskWrap masks (.subEff cOutK tree), ct, t)
          else
            let rawOps ← effPayloads.flatMapM (fun (en, pay) => do
              let eInfo ← match g.effects.find? (fun ei => ei.name == en) with
                | some i => pure i
                | none => throw s!"[{env.fnName}] handle references unknown effect '{en}'"
              let effArgs := match pay with
                | .enumTy "$args" as => as
                | _ => []
              if effArgs.length != eInfo.tyParams.length then
                throw s!"[{env.fnName}] effect '{en}' type argument count mismatch in handle"
              return eInfo.ops.map (fun opInfo => (en, eInfo, effArgs, opInfo)))
            let (finalLocs, clBindsRev, clSpecsRev) ← rawOps.foldlM
              (fun (curLocs, bindsAcc, specsAcc) (en, eInfo, effArgs, opInfo) => do
                let (ps, ort, cb) ← match clauses.find? (fun (ce, co, _, _, _) => ce == en && co == opInfo.name) with
                  | some (_, _, ps, ort, cb) => pure (ps, ort, cb)
                  | none => throw s!"[{env.fnName}] handler for '{en}' missing clause '{opInfo.name}'"
                if ps.length != opInfo.params.length then
                  throw s!"[{env.fnName}] handler clause '{en}.{opInfo.name}' arity mismatch"
                let effTm := eInfo.tyParams.zip effArgs
                let neverRet := isNeverRetOp opInfo
                let skTvs : List Int :=
                  if neverRet then []
                  else (List.range opInfo.tyVars.length).map (fun i => -100 - Int.ofNat i)
                let skRvs : List Int :=
                  (List.range opInfo.rowVars.length).map (fun j => -100 - Int.ofNat j)
                let nTy := skTvs.length
                let nRow := skRvs.length
                let opTm := effTm ++
                  (if neverRet then opInfo.tyVars.map (fun tv => (tv, DumpTy.var (-100)))
                   else opInfo.tyVars.zip (skTvs.map DumpTy.var))
                let opRm := opInfo.rowVars.zip (skRvs.map DumpRow.var)
                let pDumps := opInfo.params.map (substDumpTy 128 opTm opRm)
                let retDump := substDumpTy 128 opTm opRm opInfo.ret
                if !dumpTyListEq 128 pDumps (ps.map Prod.snd) || !dumpTyEq 128 retDump ort then
                  throw s!"[{env.fnName}] operation-polymorphic clause '{en}.{opInfo.name}' signature mismatch"
                let innerCfg : LowerConfig := {
                  env.cfg with
                  tyVars := skTvs.reverse ++ env.cfg.tyVars
                  rowVars := skRvs.reverse ++ env.cfg.rowVars
                }
                let shiftT (τ : CoreTy) : CoreTy := renameTy (· + nTy) (· + nRow) τ
                let shiftR (r : Row CoreTy) : Row CoreTy := renameRow (· + nTy) (· + nRow) r
                let ctInner := shiftT ct
                let εInner := shiftR cOutK
                let pCoresInner := pDumps.map (lowerDumpTyFull 64 innerCfg)
                let paramTyInner := tupleCoreTy pCoresInner
                let retTyInner := if neverRet then CoreTy.variant .empty else lowerDumpTyFull 64 innerCfg retDump
                let kTyInner := CoreTy.arrow retTyInner ctInner εInner
                let shiftedLocs := curLocs.map (fun (nm, lct, ldt) => (nm, shiftT lct, ldt))
                let shiftedMuts := env.muts.map (fun m => { m with cellTy := shiftT m.cellTy })
                let psInfo := (ps.map Prod.fst).zip (pCoresInner.zip pDumps)
                let resumeName := s!"$presume{curLocs.length}"
                let stBeforeCl ← get
                let aLen0 := stBeforeCl.assumptions.length
                let sLen0 := stBeforeCl.sigEntries.length
                let clBody ← unpackTupleParams psInfo (fun locs' =>
                  chk {
                    env with
                    cfg := innerCfg
                    locals := locs'
                    muts := shiftedMuts
                    activeEff := εInner
                    activeDumpEff := outEff
                    resumeOpt := some (retTyInner, retDump, ctInner, t, εInner)
                    resumeLocal := some resumeName
                    nestLabels := []
                  } cb ctInner t
                ) ((resumeName, kTyInner, .unit) :: ("$php", paramTyInner, .unit) :: shiftedLocs) 1
                if nTy > 0 || nRow > 0 then
                  let stAfterCl ← get
                  let newAs ← liftPure ((stAfterCl.assumptions.drop aLen0).mapM (unshiftAssumption nTy nRow))
                  let newSigs ← liftPure ((stAfterCl.sigEntries.drop sLen0).mapM (unshiftSigEntry nTy nRow))
                  set ({
                    assumptions := stAfterCl.assumptions.take aLen0 ++ newAs
                    sigEntries := stAfterCl.sigEntries.take sLen0 ++ newSigs
                  } : LowerState)
                let monoLam := AnnotatedExpr.lam paramTyInner εInner (.lam kTyInner εInner (.conv ctInner clBody))
                let monoTy := CoreTy.arrow paramTyInner (.arrow kTyInner ctInner εInner) εInner
                let polyExpr :=
                  (List.range nTy).foldr (fun _ acc => AnnotatedExpr.tyLam acc)
                    ((List.range nRow).foldr (fun _ acc => AnnotatedExpr.rowLam acc) monoLam)
                let polyTy :=
                  (List.range nTy).foldr (fun _ acc => CoreTy.forallTy acc)
                    ((List.range nRow).foldr (fun _ acc => CoreTy.forallRow acc) monoTy)
                let clVarName := s!"$hcl_{en}_{opInfo.name}_{curLocs.length}"
                let pDumpsRaw := opInfo.params.map (substDumpTy 128 effTm [])
                let retDumpRaw := substDumpTy 128 effTm [] opInfo.ret
                let spec : OpPolyClauseSpec := {
                  effName := en
                  opName := opInfo.name
                  clVarName := clVarName
                  opInfo := opInfo
                  neverRet := neverRet
                  pDumpsRaw := pDumpsRaw
                  retDumpRaw := retDumpRaw
                  pCoresInner := pCoresInner
                  retCoreInner := retTyInner
                }
                return ((clVarName, polyTy, .unit) :: curLocs, polyExpr :: bindsAcc, spec :: specsAcc)
              ) (env.locals, [], [])
            let clSpecs := clSpecsRev.reverse
            let cpsResult ← lowerOpPolyBody (lowerExprInfer fuel' g) g clSpecs ct t cOutK outEff
              512 handled { env with locals := finalLocs } body
              (fun _ bAnn bCore _ => liftPure (coerceAnn 16 bCore ct bAnn))
            let withClauses := clBindsRev.reverse.foldr (fun clAnn acc => AnnotatedExpr.letIn clAnn acc) cpsResult
            let masks := callMasks env.nestLabels env.activeEff cOutK
            return (maskWrap masks (.subEff cOutK withClauses), ct, t)
      | .resume arg t =>
          match env.resumeOpt, env.resumeLocal with
          | some (cOrt, dOrt, cRes, dRes, kEff), some nm =>
              if !dumpTyEq 128 dRes t then
                throw s!"[{env.fnName}] resume result type mismatch"
              let larg ← chk env arg cOrt dOrt
              let kVar ← match findLocalVar env.locals nm with
                | some (i, _, _) => pure (AnnotatedExpr.var i)
                | none => throw s!"[{env.fnName}] resume continuation out of scope"
              let raw := maskedCallAnn (callMasks [] env.activeEff kEff) kVar [larg]
              let ct := lTy t
              let out ← liftPure (coerceAnn 16 cRes ct raw)
              return (out, ct, dRes)
          | _, _ =>
              throw s!"[{env.fnName}] resume outside handler clause"
      | .mask ef body t =>
          let (pay, maskedDumpEff) ← match deleteFirstDumpRow ef env.activeDumpEff with
            | some hit => pure hit
            | none => throw s!"[{env.fnName}] mask of effect '{ef}' absent from active effect row"
          let argKeys := match pay with
            | .enumTy "$args" as => as.map (fun a => encodeCoreTyKey 32 (lTy a))
            | _ => []
          let opLabels := match env.cfg.effOps.find? (fun (en, _) => en == ef) with
            | some (_, ops) =>
                if ops.isEmpty then [effInstLabel ef argKeys] else ops.map (effOpLabel ef argKeys)
            | none => [effInstLabel ef argKeys]
          let maskedCoreEff ← liftPure (opLabels.foldlM (fun cur l =>
              match deleteFirst l cur with
              | some (_, rest) => .ok rest
              | none => .error s!"[{env.fnName}] mask kernel label '{l}' absent from lowered effect row"
            ) env.activeEff)
          let maskedNest := opLabels.foldl (fun cur l => cur.erase l) env.nestLabels
          let ct := lTy t
          let lb ← chk {
            env with
            activeEff := maskedCoreEff
            activeDumpEff := maskedDumpEff
            nestLabels := maskedNest
          } body ct t
          return (maskWrap opLabels lb, ct, t)

def lowerExprChecked (fuel : Nat) (g : ValidatorGlobal) (env : LowerEnv)
    (e : DumpExpr) (expCore : CoreTy) (expDump : DumpTy) : LowerM AnnotatedExpr := do
  let (ann, actCore, actDump) ← lowerExprInfer fuel g env e
  if !dumpTyEq 128 actDump expDump then
    throw s!"[{env.fnName}] function body DumpTy does not match declared return type"
  liftPure (coerceAnn 16 actCore expCore ann)

/-- A lowered function body together with everything the kernel checker needs to judge it. -/
structure LoweredFn where
  /-- Core types of the parameters, innermost first. -/
  params      : List CoreTy
  assumptions : List VerifiedAssumption
  sigEntries  : List (String × EffEntry)
  eff         : Row CoreTy
  ret         : CoreTy
  term        : AnnotatedExpr

def LoweredFn.sig (c : LoweredFn) : EffSig := effSigOfEntries c.sigEntries

def LoweredFn.ctx (c : LoweredFn) : Ctx := c.params ++ c.assumptions.map VerifiedAssumption.ty

/-- Validates `decl` via `checkDumpExpr` and lowers its full body (including all `match` arms,
    `let mut` cells, and monomorphic or operation-polymorphic `handle` clauses) into `AnnotatedExpr`
    under the closed 5-constructor `VerifiedAssumption` interface algebra (zero gap constructors).
    Nothing here is trusted: `kernelAccept` judges the outcome. -/
def lowerDumpFn (g : ValidatorGlobal) (decl : DumpFnDecl) : Except String LoweredFn := do
  let ctx : ValidatorCtx := {
    fnName := decl.name
    constraints := decl.constraints
    locals := decl.params.reverse
    muts := []
    activeEff := decl.eff
    resumeOpt := none
  }
  let bodyTy ← checkDumpExpr 4096 g ctx decl.body
  if !dumpTyEq 128 bodyTy decl.ret then
    throw s!"[{decl.name}] body type does not match declared return type"
  let tvs0 := decl.params.foldl (fun a (_, pt) => collectTyVarsInTy 64 pt a) decl.tyVars
  let tvs1 := collectTyVarsInTy 64 decl.ret (collectTyVarsInRow 64 decl.eff tvs0)
  let rvs0 := decl.params.foldl (fun a (_, pt) => collectRowVarsInTy 64 pt a) decl.rowVars
  let rvs1 := collectRowVarsInTy 64 decl.ret (collectRowVarsInRow 64 decl.eff rvs0)
  let (allTvs, allRvs) := collectExprVars 2048 decl.body tvs1 rvs1
  let lcfg : LowerConfig := {
    tyVars := allTvs
    rowVars := allRvs
    effOps := g.effects.map (fun ei => (ei.name, ei.ops.map (fun o => o.name)))
  }
  let cParams := decl.params.map (fun (nm, pt) => (nm, lowerDumpTyFull 64 lcfg pt, pt))
  let cRet := lowerDumpTyFull 64 lcfg decl.ret
  let cEff := lowerEffRowFull 64 lcfg decl.eff
  let initEnv : LowerEnv := {
    fnName := decl.name
    constraints := decl.constraints
    cfg := lcfg
    locals := cParams.reverse
    muts := []
    activeEff := cEff
    activeDumpEff := decl.eff
    resumeOpt := none
  }
  let (resExcept, st) := (lowerExprChecked 2048 g initEnv decl.body cRet decl.ret).run {}
  let ann ← resExcept
  return {
    params := cParams.reverse.map (fun (_, c, _) => c)
    assumptions := st.assumptions
    sigEntries := st.sigEntries
    eff := cEff
    ret := cRet
    term := ann
  }

/-- The only gate between the unproved lowering and a certificate: the proved checker must accept
    the lowered term under the certificate's own signature, context and effect row. -/
def kernelAccept (fnName : String) (c : LoweredFn) : Except String LoweredFn :=
  match checkCalculusExpr c.sig c.ctx c.eff c.term with
  | .ok checkedTy =>
      if checkTyEquiv checkedTy c.ret then .ok c
      else .error s!"[{fnName}] kernel calculus return type mismatch after lowering"
  | .error msg => .error s!"[{fnName}] kernel calculus checker rejected lowered body: {msg}"

theorem kernelAccept_sound {fnName : String} {c c' : LoweredFn}
    (h : kernelAccept fnName c = .ok c') :
    HasType c'.sig emptyStore c'.ctx c'.eff c'.term.erase c'.ret := by
  unfold kernelAccept at h
  cases hChk : checkCalculusExpr c.sig c.ctx c.eff c.term with
  | error msg => simp [hChk] at h
  | ok τ =>
      simp only [hChk] at h
      cases hEq : checkTyEquiv τ c.ret with
      | false => simp [hEq] at h
      | true =>
          simp only [hEq, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact .conv (checkTyEquiv_sound hEq) (checkCalculusExpr_sound hChk)

theorem kernelAccept_bind_sound {fnName : String} {x : Except String LoweredFn} {c : LoweredFn}
    (h : x.bind (kernelAccept fnName) = .ok c) :
    HasType c.sig emptyStore c.ctx c.eff c.term.erase c.ret := by
  cases x with
  | error e => simp [Except.bind] at h
  | ok c₀ => exact kernelAccept_sound (fnName := fnName) (c := c₀) h

/-- Certifies `decl` and returns the accepted kernel lowering (with zero gap fallback).
    Every `.ok` result has passed `kernelAccept`. -/
def certifyDumpFnCert (g : ValidatorGlobal) (decl : DumpFnDecl) : Except String LoweredFn :=
  (lowerDumpFn g decl).bind (kernelAccept decl.name)

/-- **Top-level connection theorem**: whatever the unproved validator and lowering did, a
    certificate returned by `certifyDumpFnCert` carries a term that satisfies `HasType` under its
    own effect signature and the context `params ++ assumptions`. -/
theorem certifyDumpFnCert_sound {g : ValidatorGlobal} {decl : DumpFnDecl} {c : LoweredFn}
    (h : certifyDumpFnCert g decl = .ok c) :
    HasType c.sig emptyStore c.ctx c.eff c.term.erase c.ret := by
  unfold certifyDumpFnCert at h
  exact kernelAccept_bind_sound h

/-- The assumption context `Γ_ext` of the accepted lowering; `classifyTier` derives the
    function's `CertTier` from it. -/
def certifyDumpFn (g : ValidatorGlobal) (decl : DumpFnDecl) :
    Except String (List VerifiedAssumption) :=
  (certifyDumpFnCert g decl).map (·.assumptions)

def certifyDumpProgram (prog : DumpProgram) : Except String CertReport := do
  let g : ValidatorGlobal := {
    enums := prog.enums
    effects := prog.effects
    traits := prog.traits
    impls := prog.impls
    fns := prog.fns
  }
  let mut report : CertReport := {}
  for decl in prog.fns do
    let assumptions ← certifyDumpFn g decl
    report := report.record assumptions
  return report

end Rowa.Check
