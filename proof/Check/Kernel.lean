import Check.RowDec

/-!
# Proved Kernel Typechecker (`Check/Kernel.lean`)

`AnnotatedExpr` is the kernel calculus with the type annotations a checker needs, and
`checkCalculusExpr` is a total, terminating typechecker over it (including `strLit`, `ifElse`,
scoped row projections/restrictions/variants, delimited `handle`/`handleTail`, scoped row
masking `mask`, polymorphism, and row-permutation `conv` backed by `checkTyEquiv_sound`).
`checkCalculusExpr_sound` proves that an `.ok τ` result implies
`HasType sig emptyStore Γ ε e.erase τ`.

Proved kernel: this module does not import `Bridge` and cannot see the dump format. It is the
only judge of a lowered term (`Check/Pipeline.lean`).
-/

namespace Rowa.Check

open Rowa.Soundness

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
    (IsValue cfg.main ∧ (∀ t ∈ cfg.tasks, IsValue t.expr) ∧
      ∃ S, HasType sig S [] .empty cfg.main τ) ∨
    ∃ cfg', ConfigStep cfg cfg' :=
  effect_soundness hSource (checkCalculusExpr_sound hCheck) hSteps

end Rowa.Check
