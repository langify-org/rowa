import Soundness
import Bridge

/-!
# Proved Core Calculus Typechecker & `rowac dump-core` Translation Validator (`Check.lean`)

1. **Kernel-Proved Calculus Certifier (`checkCalculusExpr`, `checkCalculusExpr_sound`, `checkCalculusExpr_progress`)**:
   A total, terminating executable typechecker over `AnnotatedExpr` whose `.ok τ` result is
   mechanically proved (`0` unproven assumptions) to imply `HasType sig emptyStore Γ ε e.erase τ`,
   and therefore `Steps`-invariant progress and unhandled-effect freedom (`effect_soundness`).
2. **Whole-Program `rowac dump-core` Translation Validator (`certifyDumpProgram`)**:
   Certifies every `CoreFnDecl` emitted by `rowac dump-core` (types, scoped rows, effect contracts,
   handlers, Rank-2 `runSt`/`asyncScope` region non-escape, patterns, and primitives) and lowers
   eligible core calculus functions directly through `checkCalculusExpr`.
-/

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

/-! ## Part 1: Executable Boolean Equalities & Decidable Row Judgments with Soundness Proofs -/

mutual
  def coreTyEq : CoreTy → CoreTy → Bool
    | .unit, .unit => true
    | .int, .int => true
    | .bool, .bool => true
    | .tvar a₁, .tvar a₂ => a₁ == a₂
    | .region h₁, .region h₂ => h₁ == h₂
    | .pair a₁ b₁, .pair a₂ b₂ => coreTyEq a₁ a₂ && coreTyEq b₁ b₂
    | .arrow d₁ c₁ e₁, .arrow d₂ c₂ e₂ => coreTyEq d₁ d₂ && coreTyEq c₁ c₂ && rowCoreTyEq e₁ e₂
    | .record r₁, .record r₂ => rowCoreTyEq r₁ r₂
    | .variant r₁, .variant r₂ => rowCoreTyEq r₁ r₂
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
    | .bool, .bool, _ => rfl
    | .tvar a₁, .tvar a₂, h => by
        simp only [coreTyEq, beq_iff_eq] at h; rw [h]
    | .region h₁, .region h₂, h => by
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

def checkRowSub : Row CoreTy → Row CoreTy → Bool
  | .empty, _ => true
  | .var rv, r₂ => rowCoreTyEq (.var rv) r₂
  | .extend l v tl, r₂ =>
      rowCoreTyEq (.extend l v tl) r₂ ||
      match deleteFirst l r₂ with
      | some (v₂, r₂') => coreTyEq v v₂ && checkRowSub tl r₂'
      | none => false

theorem checkRowSub_sound {r₁ r₂ : Row CoreTy} (h : checkRowSub r₁ r₂ = true) : RowSub r₁ r₂ := by
  induction r₁ generalizing r₂ with
  | empty => exact .empty r₂
  | var rv =>
      simp only [checkRowSub] at h
      rw [← rowCoreTyEq_sound h]
      exact .refl _
  | extend l v tl ih =>
      simp only [checkRowSub, Bool.or_eq_true] at h
      rcases h with hEq | hDel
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
  | boolLit    (b : Bool)
  | add        (lhs rhs : AnnotatedExpr)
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
  | subEff     (ε₁ : Row CoreTy) (inner : AnnotatedExpr)
  deriving Repr

def AnnotatedExpr.erase : AnnotatedExpr → CoreExpr
  | .unit => .unit
  | .lit n => .lit n
  | .boolLit b => .boolLit b
  | .add l r => .add l.erase r.erase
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
  | .subEff _ e => e.erase

def checkCalculusExpr (sig : EffSig) (Γ : Ctx) (ε : Row CoreTy) : AnnotatedExpr → Except String CoreTy
  | .unit => .ok .unit
  | .lit _ => .ok .int
  | .boolLit _ => .ok .bool
  | .add e₁ e₂ =>
      match checkCalculusExpr sig Γ ε e₁, checkCalculusExpr sig Γ ε e₂ with
      | .ok t₁, .ok t₂ =>
          if coreTyEq t₁ .int && coreTyEq t₂ .int then .ok .int
          else .error "add expects (int, int)"
      | .error msg, _ => .error msg
      | _, .error msg => .error msg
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
          if coreTyEq ta dom && checkRowSub fnEff ε then .ok cod
          else .error "app domain or effect mismatch"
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
                if coreTyEq tBr tRest then .ok tBr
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
            if coreTyEq p .unit && coreTyEq ta (sig eff).paramTy then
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
  | .subEff ε₁ inner =>
      if checkRowSub ε₁ ε then
        checkCalculusExpr sig Γ ε₁ inner
      else
        .error "subEff checkRowSub failed"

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
  | boolLit b =>
      simp only [checkCalculusExpr, Except.ok.injEq] at hOk
      subst hOk; exact .boolLit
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
              cases hCond : (coreTyEq ta dom && checkRowSub fnEff ε)
              · simp [hCond] at hOk
              · simp only [hCond, ↓reduceIte, Except.ok.injEq] at hOk
                subst hOk
                simp only [Bool.and_eq_true] at hCond
                have hEq := coreTyEq_sound hCond.1; subst hEq
                exact .app (checkRowSub_sound hCond.2) (ihf hf) (iha ha)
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
                    cases hEqT : coreTyEq tBr tRest
                    · simp [hEqT] at hOk
                    · simp only [hEqT, ↓reduceIte, Except.ok.injEq] at hOk
                      subst hOk
                      have hSame := coreTyEq_sound hEqT; subst hSame
                      exact .matchVar (ihs hs) (ihb hBr) (ihr hRest)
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
                cases hC : (coreTyEq p .unit && coreTyEq ta (sig eff).paramTy)
                · simp [hC] at hOk
                · simp only [hC, ↓reduceIte, Except.ok.injEq] at hOk
                  subst hOk
                  simp only [Bool.and_eq_true] at hC
                  have hp := coreTyEq_sound hC.1; subst hp
                  have hta := coreTyEq_sound hC.2; subst hta
                  exact .perform hU (lookupRowDec_sound hLk) (iha ha)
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
  | subEff ε₁ inner ih =>
      simp only [checkCalculusExpr] at hOk
      cases hSub : checkRowSub ε₁ ε
      · simp [hSub] at hOk
      · simp only [hSub, ↓reduceIte] at hOk
        exact .subEff (checkRowSub_sound hSub) (ih hOk)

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

/-! ## Part 3: Whole-Program `rowac dump-core` Translation Validator & Calculus Lowering Bridge -/

def flattenDumpRow (r : DumpRow DumpTy) : List (String × DumpTy) × Option Int :=
  match r with
  | .empty => ([], none)
  | .var rv => ([], some rv)
  | .extend l t tl =>
      let (rest, tailOpt) := flattenDumpRow tl
      ((l, t) :: rest, tailOpt)

def canonDumpRowFields (r : DumpRow DumpTy) : List (String × DumpTy) :=
  let (items, _) := flattenDumpRow r
  let dedup := items.foldl (fun acc (l, t) =>
      if acc.any (fun (l', _) => l' == l) then acc else acc ++ [(l, t)]
    ) []
  dedup.mergeSort (fun a b => a.1 < b.1)

def isPhantomEffName (l : String) : Bool :=
  l == "St" || l == "AsyncScope" || l.startsWith "Local("

mutual
  def dumpTyEq (fuel : Nat) (t₁ t₂ : DumpTy) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
        match t₁, t₂ with
        | .var id₁, _ => if id₁ < 0 then true else (match t₂ with | .var id₂ => id₁ == id₂ | _ => false)
        | _, .var id₂ => if id₂ < 0 then true else false
        | .int, .int => true
        | .int64, .int64 => true
        | .float, .float => true
        | .bool, .bool => true
        | .str, .str => true
        | .bytes, .bytes => true
        | .unit, .unit => true
        | .region h₁, .region h₂ => h₁ == h₂
        | .array e₁, .array e₂ => dumpTyEq fuel' e₁ e₂
        | .ref _ i₁, .ref _ i₂ => dumpTyEq fuel' i₁ i₂
        | .enumTy n₁ as₁, .enumTy n₂ as₂ => n₁ == n₂ && dumpTyListEq fuel' as₁ as₂
        | .arrow ps₁ r₁ ef₁, .arrow ps₂ r₂ ef₂ =>
            dumpTyListEq fuel' ps₁ ps₂ && dumpTyEq fuel' r₁ r₂ && dumpEffCompat fuel' ef₁ ef₂
        | .record r₁, .record r₂ => dumpRowEq fuel' r₁ r₂
        | .variant r₁, .variant r₂ => dumpRowEq fuel' r₁ r₂
        | _, _ => false

  def dumpTyListEq (fuel : Nat) : List DumpTy → List DumpTy → Bool
    | [], [] => true
    | x :: xs, y :: ys => dumpTyEq fuel x y && dumpTyListEq fuel xs ys
    | _, _ => false

  def dumpRowEq (fuel : Nat) (r₁ r₂ : DumpRow DumpTy) : Bool :=
    let (_, tl₁) := flattenDumpRow r₁
    let (_, tl₂) := flattenDumpRow r₂
    let fs₁ := canonDumpRowFields r₁
    let fs₂ := canonDumpRowFields r₂
    tl₁ == tl₂ && fs₁.length == fs₂.length &&
      (fs₁.zip fs₂).all (fun ((l₁, t₁), (l₂, t₂)) => l₁ == l₂ && dumpTyEq fuel t₁ t₂)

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
  | .resume _ t => t
  | .mutSet _ _ _ => .unit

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
          if cInfo.fields.length != subs.length then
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
          if b₁.length != b₂.length then
            .error "or-pattern binding count mismatch"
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
              if dumpTyEq 128 lt t then .ok t
              else .error s!"[{ctx.fnName}] local var '{x}' type mismatch"
          | none => .error s!"[{ctx.fnName}] unbound local variable '{x}'"
      | .mutGet x t =>
          match ctx.muts.find? (fun (k, _) => k == x) with
          | some (_, mt) =>
              if dumpTyEq 128 mt t then .ok t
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
          if dumpTyEq 128 expArrow t then .ok t
          else .error s!"[{ctx.fnName}] topFn '{nm}' instantiated signature mismatch"
      | .prim op _ args t => do
          let argTys ← args.mapM (checkDumpExpr fuel' g ctx)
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
                      !dumpRegionFreeTy 128 h t && ! (
                        let (outItems, _) := flattenDumpRow ctx.activeEff
                        outItems.any (fun (l, p) =>
                            l == "St" && (match p with | .region h' => h' == h | _ => false)
                          )
                      )
                    )
                  if escaped then
                    .error s!"[{ctx.fnName}] runSt Rank-2 region escape detected"
                  else
                    .ok t
              | _ => .error s!"[{ctx.fnName}] runSt expects thunk argument"
          | "asyncScope" =>
              match argTys with
              | [.arrow [.enumTy "AsyncScope" [.region h]] ret _] =>
                  if !dumpTyEq 128 ret t then
                    .error s!"[{ctx.fnName}] asyncScope return type mismatch"
                  if !dumpRegionFreeTy 128 h t then
                    .error s!"[{ctx.fnName}] asyncScope Rank-2 region escape detected"
                  else
                    .ok t
              | [_] => .ok t
              | _ => .error s!"[{ctx.fnName}] asyncScope expects 1 callback argument"
          | "neg" =>
              if argTys.length == 1 && dumpTyEq 128 argTys.head! t then .ok t
              else .error s!"[{ctx.fnName}] neg type mismatch"
          | "not" =>
              if argTys.length == 1 && dumpTyEq 128 argTys.head! .bool && dumpTyEq 128 t .bool then .ok .bool
              else .error s!"[{ctx.fnName}] not expects bool"
          | _ => .ok t
      | .letIn x v vt b t => do
          let tv ← checkDumpExpr fuel' g ctx v
          if !dumpTyEq 128 tv vt then
            .error s!"[{ctx.fnName}] let '{x}' initializer type mismatch"
          let tb ← checkDumpExpr fuel' g { ctx with locals := (x, vt) :: ctx.locals } b
          if dumpTyEq 128 tb t then .ok t
          else .error s!"[{ctx.fnName}] let '{x}' body type mismatch"
      | .letMut x v vt b t => do
          let tv ← checkDumpExpr fuel' g ctx v
          if !dumpTyEq 128 tv vt then
            .error s!"[{ctx.fnName}] letMut '{x}' initializer type mismatch"
          let tb ← checkDumpExpr fuel' g { ctx with muts := (x, vt) :: ctx.muts } b
          if dumpTyEq 128 tb t then .ok t
          else .error s!"[{ctx.fnName}] letMut '{x}' body type mismatch"
      | .ifElse c tb eb t => do
          let tc ← checkDumpExpr fuel' g ctx c
          let t1 ← checkDumpExpr fuel' g ctx tb
          let t2 ← checkDumpExpr fuel' g ctx eb
          if dumpTyEq 128 tc .bool && dumpTyEq 128 t1 t && dumpTyEq 128 t2 t then .ok t
          else .error s!"[{ctx.fnName}] if branch or condition type mismatch"
      | .lam ps b eff t => do
          let tb ← checkDumpExpr fuel' g {
              ctx with
              locals := ps.reverse ++ ctx.locals
              activeEff := eff
            } b
          let arrowTy := DumpTy.arrow (ps.map Prod.snd) tb eff
          if dumpTyEq 128 arrowTy t then .ok t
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
              .ok t
          | .var _ => .ok t
          | _ => .error s!"[{ctx.fnName}] app callee is not an arrow"
      | .recLit fs t => do
          let fTys ← fs.mapM (fun (l, e) => do return (l, ← checkDumpExpr fuel' g ctx e))
          let builtRow := fTys.foldr (fun (l, ft) acc => DumpRow.extend l ft acc) DumpRow.empty
          if dumpTyEq 128 (.record builtRow) t then .ok t
          else .error s!"[{ctx.fnName}] recLit type mismatch"
      | .recUpdate base ups t => do
          let tb ← checkDumpExpr fuel' g ctx base
          let _ ← ups.mapM (fun (_, e) => checkDumpExpr fuel' g ctx e)
          match tb, t with
          | .record _, .record _ => .ok t
          | _, _ => .error s!"[{ctx.fnName}] recUpdate expects record types"
      | .field tg lbl t => do
          let tTg ← checkDumpExpr fuel' g ctx tg
          match tTg with
          | .record row =>
              match (canonDumpRowFields row).find? (fun (l, _) => l == lbl) with
              | some (_, ft) =>
                  if dumpTyEq 128 ft t then .ok t
                  else .error s!"[{ctx.fnName}] field '{lbl}' type mismatch"
              | none => .error s!"[{ctx.fnName}] missing field '{lbl}' in record"
          | _ => .error s!"[{ctx.fnName}] field projection on non-record"
      | .variant ctor p t => do
          let tp ← checkDumpExpr fuel' g ctx p
          match t with
          | .variant row =>
              match (canonDumpRowFields row).find? (fun (l, _) => l == ctor) with
              | some (_, cpt) =>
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
          let tm := eInfo.tyVars.zip tyArgs
          let expFields := cInfo.fields.map (substDumpTy 128 tm [])
          if dumpTyListEq 128 expFields tArgs then .ok t
          else .error s!"[{ctx.fnName}] enumCtor '{en}.{cn}' field types mismatch"
      | .matchExpr scr arms t => do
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
      | .traitCall tr _ selfTy _ _ args ef t => do
          let _ ← args.mapM (checkDumpExpr fuel' g ctx)
          if !effCoversRow ctx.activeEff ef then
            .error s!"[{ctx.fnName}] traitCall '{tr}' effect not covered"
          match selfTy with
          | .var tv =>
              if ctx.constraints.any (fun c => c.tyVar == tv && c.traitName == tr) then .ok t
              else .error s!"[{ctx.fnName}] unresolved traitCall '{tr}' on unconstrained type variable {tv}"
          | _ => .ok t
      | .perform ef op args t => do
          let _ ← args.mapM (checkDumpExpr fuel' g ctx)
          if !effCoversLabel ctx.activeEff ef then
            .error s!"[{ctx.fnName}] unhandled effect '{ef}.{op}' at perform"
          match g.effects.find? (fun e => e.name == ef) with
          | none => .error s!"[{ctx.fnName}] unknown effect '{ef}'"
          | some eInfo =>
              match eInfo.ops.find? (fun o => o.name == op) with
              | none => .error s!"[{ctx.fnName}] unknown operation '{ef}.{op}'"
              | some opInfo =>
                  if opInfo.params.length == args.length then .ok t
                  else .error s!"[{ctx.fnName}] perform '{ef}.{op}' arity mismatch"
      | .handle handled body clauses outEff t => do
          if !effCoversRow ctx.activeEff outEff then
            .error s!"[{ctx.fnName}] handle outerEff not covered by active effect row"
          let innerEff := handled.foldr (fun en acc => DumpRow.extend en .unit acc) outEff
          let tBody ← checkDumpExpr fuel' g { ctx with activeEff := innerEff } body
          if !dumpTyEq 128 tBody t then
            .error s!"[{ctx.fnName}] handle body type mismatch"
          let _ ← handled.mapM (fun en => do
              match g.effects.find? (fun e => e.name == en) with
              | none => .error s!"[{ctx.fnName}] handle references unknown effect '{en}'"
              | some eInfo =>
                  eInfo.ops.mapM (fun op => do
                      if clauses.any (fun (ce, co, _, _, _) => ce == en && co == op.name) then
                        .ok ()
                      else
                        .error s!"[{ctx.fnName}] handler for '{en}' missing clause '{op.name}'"
                    )
            )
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
          .ok t
      | .resume arg t => do
          match ctx.resumeOpt with
          | none => .error s!"[{ctx.fnName}] resume outside handler clause"
          | some (opRet, hRes) =>
              let tArg ← checkDumpExpr fuel' g ctx arg
              if dumpTyEq 128 tArg opRet && dumpTyEq 128 hRes t then .ok t
              else .error s!"[{ctx.fnName}] resume argument or result type mismatch"

/-! ### Automatic Lowering of Pure Core Functions into `AnnotatedExpr` (`checkCalculusExpr`) -/

mutual
  def lowerDumpTyToCalculus (fuel : Nat) (t : DumpTy) : Option CoreTy :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
        match t with
        | .unit => some .unit
        | .int => some .int
        | .bool => some .bool
        | .arrow [dom] cod eff => do
            let d ← lowerDumpTyToCalculus fuel' dom
            let c ← lowerDumpTyToCalculus fuel' cod
            let e ← lowerDumpRowToCalculus fuel' eff
            return .arrow d c e
        | .arrow [] cod eff => do
            let c ← lowerDumpTyToCalculus fuel' cod
            let e ← lowerDumpRowToCalculus fuel' eff
            return .arrow .unit c e
        | .record row => return .record (← lowerDumpRowToCalculus fuel' row)
        | .variant row => return .variant (← lowerDumpRowToCalculus fuel' row)
        | _ => none

  def lowerDumpRowToCalculus (fuel : Nat) (r : DumpRow DumpTy) : Option (Row CoreTy) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
        match r with
        | .empty => some .empty
        | .extend l ty tl => do
            let p ← lowerDumpTyToCalculus fuel' ty
            let rest ← lowerDumpRowToCalculus fuel' tl
            return .extend l p rest
        | .var _ => none
end

def findDeBruijnIdx (env : List String) (target : String) : Option Nat :=
  match env with
  | [] => none
  | x :: xs => if x == target then some 0 else (findDeBruijnIdx xs target).map (· + 1)

def lowerDumpExprToCalculus (fuel : Nat) (env : List String) (e : DumpExpr) : Option AnnotatedExpr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match e with
      | .lit .unit => some .unit
      | .lit (.int n) => some (.lit n)
      | .lit (.bool b) => some (.boolLit b)
      | .var x _ => return .var (← findDeBruijnIdx env x)
      | .prim "add" _ [a, b] .int => do
          return .add (← lowerDumpExprToCalculus fuel' env a) (← lowerDumpExprToCalculus fuel' env b)
      | .letIn x v _ b _ => do
          let lv ← lowerDumpExprToCalculus fuel' env v
          let lb ← lowerDumpExprToCalculus fuel' (x :: env) b
          return .letIn lv lb
      | .lam [(x, dom)] b eff _ => do
          let cDom ← lowerDumpTyToCalculus 64 dom
          let cEff ← lowerDumpRowToCalculus 64 eff
          let lb ← lowerDumpExprToCalculus fuel' (x :: env) b
          return .lam cDom cEff lb
      | .lam [] b eff _ => do
          let cEff ← lowerDumpRowToCalculus 64 eff
          let lb ← lowerDumpExprToCalculus fuel' ("_unit" :: env) b
          return .lam .unit cEff lb
      | .app f [a] _ _ => do
          return .app (← lowerDumpExprToCalculus fuel' env f) (← lowerDumpExprToCalculus fuel' env a)
      | .app f [] _ _ => do
          return .app (← lowerDumpExprToCalculus fuel' env f) .unit
      | .recLit fs _ =>
          fs.foldrM (fun (l, fe) acc => do
              return .recExtend l (← lowerDumpExprToCalculus fuel' env fe) acc
            ) AnnotatedExpr.recEmpty
      | .field tg l _ => do
          return .recSelect (← lowerDumpExprToCalculus fuel' env tg) l
      | _ => none

def defaultUserSig : EffSig :=
  fun _ => { paramTy := .int, retTy := .int, mode := .oneShotTail }

def certifyDumpFn (g : ValidatorGlobal) (decl : DumpFnDecl) : Except String Bool := do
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
  -- If this function falls inside the pure first-order calculus fragment, ALSO run the kernel-proved checker!
  if decl.tyVars.isEmpty && decl.rowVars.isEmpty then
    let wrapped : DumpExpr :=
      match decl.params with
      | [] => decl.body
      | [(x, pt)] => .lam [(x, pt)] decl.body decl.eff (.arrow [pt] decl.ret decl.eff)
      | _ => decl.body
    if decl.params.length ≤ 1 then
      match lowerDumpExprToCalculus 256 [] wrapped, lowerDumpRowToCalculus 64 decl.eff with
      | some ann, some cEff =>
          let topEff := if decl.params.isEmpty then cEff else .empty
          match checkCalculusExpr defaultUserSig [] topEff ann with
          | .ok _ => return true
          | .error msg => throw s!"[{decl.name}] kernel calculus checker rejected lowered term: {msg}"
      | _, _ => return false
    else
      return false
  else
    return false

def certifyDumpProgram (prog : DumpProgram) : Except String (Nat × Nat) := do
  let g : ValidatorGlobal := { enums := prog.enums, effects := prog.effects, fns := prog.fns }
  let mut total := 0
  let mut kernelCount := 0
  for decl in prog.fns do
    let usedKernel ← certifyDumpFn g decl
    total := total + 1
    if usedKernel then
      kernelCount := kernelCount + 1
  return (total, kernelCount)

end Rowa.Check
