import Check.Prim

/-!
# `DumpTy`-Level Validator of `rowac dump-core` Output (`Check/Validate.lean`)

`checkDumpExpr` is the only place where the type annotations of a `DumpExpr` are checked. It
synthesizes the type of every node bottom-up from its children and the declaration tables
(`Check/Decl.lean`), and compares it with the annotation the compiler wrote on the node. It never
reads the annotation of a child in place of the child's synthesized type: `dumpTyEq` is not an
equality on arrows (`dumpEffCompat` ignores payloads and phantom labels), so the annotation may
say less than the synthesized type, and rules such as the `runSt` region escape check need the
latter.

The kernel lowering (`Check/Lower/*.lean`) takes a `ValidatedFn`, which only `validateFn`
constructs, and reads annotations without checking them again. The validator is not proved; the
proved kernel checker judges the lowered term afterwards (`Check/Pipeline.lean`).

## Rigid variables of handler clauses (`Σ`)

A clause of an operation-polymorphic operation binds rigid type and row variables
(`DumpClause.tyVars`, `DumpClause.rowVars`). They are the only negative variable ids of a dumped
program, and they are lexically scoped:

1. the binder counts equal the declared counts of the operation (`resolveHandle`);
2. every binder is negative, and every id declared by a table or a function is non-negative;
3. the binders of one clause are pairwise distinct;
4. a clause never rebinds a variable of an enclosing clause;
5. a negative id occurs only in the parameter types, the result type and the body of a clause
   that binds it, never in the handled body, the handler's answer type or outer row, a sibling
   clause, or a declaration;
6. the clause's parameter and result types are the declared ones at those binders
   (`resolveHandle`).
-/

namespace Rowa.Check

open Rowa.Bridge

/-! ### Scope of rigid variables -/

def hasDupInt : List Int → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDupInt xs

mutual
  /-- Every negative type or row variable of `t` is bound in `rigid`, and every `.forallTy`
      binder list is non-empty, negative, duplicate-free, and disjoint from enclosing `rigid`. -/
  def rigidScopedTy (fuel : Nat) (rigid : List Int) (t : DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match t with
        | .var id => id ≥ 0 || rigid.contains id
        | .array el => rigidScopedTy fuel' rigid el
        | .ref h inn => rigidScopedTy fuel' rigid h && rigidScopedTy fuel' rigid inn
        | .enumTy _ args => args.all (rigidScopedTy fuel' rigid)
        | .arrow ps ret eff =>
            ps.all (rigidScopedTy fuel' rigid) && rigidScopedTy fuel' rigid ret &&
              rigidScopedRow fuel' rigid eff
        | .forallTy qs ps ret eff =>
            !qs.isEmpty && qs.all (· < 0) && !hasDupInt qs && !qs.any rigid.contains &&
            let scope := qs ++ rigid
            ps.all (rigidScopedTy fuel' scope) && rigidScopedTy fuel' scope ret &&
              rigidScopedRow fuel' scope eff
        | .record r | .variant r => rigidScopedRow fuel' rigid r
        | _ => true

  def rigidScopedRow (fuel : Nat) (rigid : List Int) (r : DumpRow DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match r with
        | .empty => true
        | .var rv => rv ≥ 0 || rigid.contains rv
        | .extend _ ty tl => rigidScopedTy fuel' rigid ty && rigidScopedRow fuel' rigid tl
end

mutual
  def occursVarInDumpTy : Nat → Int → DumpTy → Bool
    | 0, _, _ => false
    | _ + 1, qv, .var id => id == qv
    | f + 1, qv, .array el => occursVarInDumpTy f qv el
    | f + 1, qv, .ref h inn => occursVarInDumpTy f qv h || occursVarInDumpTy f qv inn
    | f + 1, qv, .enumTy _ as => as.any (occursVarInDumpTy f qv)
    | f + 1, qv, .arrow ps ret eff =>
        ps.any (occursVarInDumpTy f qv) || occursVarInDumpTy f qv ret || occursVarInDumpRow f qv eff
    | f + 1, qv, .forallTy qs ps ret eff =>
        if qs.contains qv then false
        else ps.any (occursVarInDumpTy f qv) || occursVarInDumpTy f qv ret || occursVarInDumpRow f qv eff
    | f + 1, qv, .record r | f + 1, qv, .variant r => occursVarInDumpRow f qv r
    | _ + 1, _, _ => false

  def occursVarInDumpRow : Nat → Int → DumpRow DumpTy → Bool
    | 0, _, _ => false
    | _ + 1, _, .empty | _ + 1, _, .var _ => false
    | f + 1, qv, .extend _ ty tl => occursVarInDumpTy f qv ty || occursVarInDumpRow f qv tl
end

mutual
  /-- Verifies from `g.enums` and `g.effects` that Rank-2 binder `qv` appears only in
      phantom/region positions (never carrying a runtime value). -/
  def isPhantomOnlyDumpTy (fuel : Nat) (g : ValidatorGlobal) (visEnums visEffs : List String)
      (qv : Int) (t : DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match t with
        | .var id => id != qv
        | .int | .int64 | .float | .bool | .str | .bytes | .unit | .region _ => true
        | .array el => isPhantomOnlyDumpTy fuel' g visEnums visEffs qv el
        | .ref _ inn => isPhantomOnlyDumpTy fuel' g visEnums visEffs qv inn
        | .arrow ps ret eff =>
            ps.all (isPhantomOnlyDumpTy fuel' g visEnums visEffs qv) &&
            isPhantomOnlyDumpTy fuel' g visEnums visEffs qv ret &&
            isPhantomOnlyDumpRow fuel' g visEnums visEffs qv eff
        | .forallTy qs ps ret eff =>
            if qs.contains qv then true
            else
              ps.all (isPhantomOnlyDumpTy fuel' g visEnums visEffs qv) &&
              isPhantomOnlyDumpTy fuel' g visEnums visEffs qv ret &&
              isPhantomOnlyDumpRow fuel' g visEnums visEffs qv eff
        | .record r | .variant r =>
            let (items, _) := flattenDumpRow r
            items.all (fun (_, ft) => isPhantomOnlyDumpTy fuel' g visEnums visEffs qv ft)
        | .enumTy nm args =>
            if !args.any (occursVarInDumpTy dumpTyFuel qv) then true
            else if nm == "Stream" || nm == "StreamWriter" || nm == "Future" || nm == "FutureWriter" then false
            else if nm == "AsyncScope" || nm == "WasmI8Array" then true
            else if (nm == "Task" || nm == "WasmArray") && args.length == 2 then
              match args with
              | [_, valTy] => isPhantomOnlyDumpTy fuel' g visEnums visEffs qv valTy
              | _ => false
            else if visEnums.contains nm then true
            else
              match g.enums.find? (fun e => e.name == nm) with
              | none => false
              | some ei =>
                  if ei.tyVars.length != args.length then false
                  else
                    let tm := ei.tyVars.zip args
                    let vis1 := nm :: visEnums
                    ei.ctors.all (fun c =>
                      c.fields.all (fun ft =>
                        isPhantomOnlyDumpTy fuel' g vis1 visEffs qv (substDumpTy dumpTyFuel tm [] ft)))

  def isPhantomOnlyDumpRow (fuel : Nat) (g : ValidatorGlobal) (visEnums visEffs : List String)
      (qv : Int) (r : DumpRow DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        let (items, _) := flattenDumpRow r
        items.all (fun (lbl, pay) =>
          if lbl == "St" || lbl == "AsyncScope" then true
          else if !occursVarInDumpTy dumpTyFuel qv pay then true
          else
            match g.effects.find? (fun e => e.name == lbl) with
            | none => isPhantomOnlyDumpTy fuel' g visEnums visEffs qv pay
            | some ei =>
                let argTys := match pay with
                  | .enumTy "$args" as => as
                  | _ => if ei.tyParams.length == 1 then [pay] else []
                if visEffs.contains lbl || argTys.length != ei.tyParams.length then true
                else
                  let tm := ei.tyParams.zip argTys
                  let vis1 := lbl :: visEffs
                  ei.ops.all (fun op =>
                    let tmOp := tm.filter (fun (k, _) => !op.tyVars.contains k)
                    op.params.all (fun pt =>
                      isPhantomOnlyDumpTy fuel' g visEnums vis1 qv (substDumpTy dumpTyFuel tmOp [] pt)) &&
                    isPhantomOnlyDumpTy fuel' g visEnums vis1 qv (substDumpTy dumpTyFuel tmOp [] op.ret)))
end

mutual
  /-- Every `.forallTy` inside `t` uses its bound variables strictly in phantom/region positions. -/
  def wfPhantomRank2Ty (fuel : Nat) (g : ValidatorGlobal) (t : DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match t with
        | .array el => wfPhantomRank2Ty fuel' g el
        | .ref h inn => wfPhantomRank2Ty fuel' g h && wfPhantomRank2Ty fuel' g inn
        | .enumTy _ as => as.all (wfPhantomRank2Ty fuel' g)
        | .arrow ps ret eff =>
            ps.all (wfPhantomRank2Ty fuel' g) && wfPhantomRank2Ty fuel' g ret &&
              wfPhantomRank2Row fuel' g eff
        | .forallTy qs ps ret eff =>
            qs.all (fun qv =>
              ps.all (isPhantomOnlyDumpTy dumpTyFuel g [] [] qv) &&
              isPhantomOnlyDumpTy dumpTyFuel g [] [] qv ret &&
              isPhantomOnlyDumpRow dumpTyFuel g [] [] qv eff) &&
            ps.all (wfPhantomRank2Ty fuel' g) && wfPhantomRank2Ty fuel' g ret &&
              wfPhantomRank2Row fuel' g eff
        | .record r | .variant r => wfPhantomRank2Row fuel' g r
        | _ => true

  def wfPhantomRank2Row (fuel : Nat) (g : ValidatorGlobal) (r : DumpRow DumpTy) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match r with
        | .empty | .var _ => true
        | .extend _ ty tl => wfPhantomRank2Ty fuel' g ty && wfPhantomRank2Row fuel' g tl
end

/-- Type annotations written on a pattern and its sub-patterns. -/
def patAnnTys : Nat → DumpPat → List DumpTy
  | 0, _ => []
  | _ + 1, .wild t | _ + 1, .var _ t => [t]
  | _ + 1, .lit _ => []
  | fuel' + 1, .record rt fs => rt :: fs.flatMap (fun (_, sp, ft) => ft :: patAnnTys fuel' sp)
  | fuel' + 1, .variant vt _ sp pt => vt :: pt :: patAnnTys fuel' sp
  | fuel' + 1, .enumPat et _ _ subs => et :: subs.flatMap (fun (sp, ft) => ft :: patAnnTys fuel' sp)
  | fuel' + 1, .orPat p q t => t :: (patAnnTys fuel' p ++ patAnnTys fuel' q)

/-- Types and rows written on one node itself, excluding its sub-expressions and the clauses of
    a `handle` (a clause is checked under its own binders). -/
def exprAnnTys : DumpExpr → List DumpTy × List (DumpRow DumpTy)
  | .lit _ => ([], [])
  | .var _ t | .mutGet _ t | .ifElse _ _ _ t | .recLit _ t | .recUpdate _ _ t | .field _ _ t
  | .variant _ _ t | .enumCtor _ _ _ t | .perform _ _ _ t | .resume _ t | .mask _ _ t
  | .tyLam _ _ t => ([t], [])
  | .tyApp _ ts t => (t :: ts, [])
  | .mutSet _ _ vt => ([vt], [])
  | .topFn _ ts rs t => (t :: ts, rs)
  | .prim _ elOpt _ t => (t :: elOpt.toList, [])
  | .letIn _ _ vt _ t | .letMut _ _ vt _ t => ([vt, t], [])
  | .lam ps _ eff t => (t :: ps.map Prod.snd, [eff])
  | .app _ _ eff t => ([t], [eff])
  | .matchExpr _ arms t => (t :: arms.flatMap (fun (p, _, _) => patAnnTys patFuel p), [])
  | .traitCall _ _ selfTy extraTys rowArgs _ ef t => (t :: selfTy :: extraTys, ef :: rowArgs)
  | .handle _ _ _ outEff t => ([t], [outEff])

def exprAnnWf (g : ValidatorGlobal) (rigid : List Int) (e : DumpExpr) : Bool :=
  let (ts, rs) := exprAnnTys e
  ts.all (fun t => rigidScopedTy dumpTyFuel rigid t && wfPhantomRank2Ty dumpTyFuel g t) &&
    rs.all (fun r => rigidScopedRow dumpTyFuel rigid r && wfPhantomRank2Row dumpTyFuel g r)

/-- Rules 2 to 5 for the binders of one clause; returns the scope of the clause body. -/
def checkClauseBinders (fnName : String) (rigid : List Int) (cl : DumpClause) :
    Except String (List Int) := do
  let binders := cl.tyVars ++ cl.rowVars
  if binders.any (· ≥ 0) then
    .error s!"[{fnName}] handler clause '{cl.eff}.{cl.op}' binds a non-negative rigid variable"
  if hasDupInt binders then
    .error s!"[{fnName}] handler clause '{cl.eff}.{cl.op}' binds a rigid variable twice"
  if binders.any rigid.contains then
    .error s!"[{fnName}] handler clause '{cl.eff}.{cl.op}' rebinds a rigid variable of an enclosing clause"
  let scope := binders ++ rigid
  if !(cl.params.all (fun (_, pt) => rigidScopedTy dumpTyFuel scope pt) &&
       rigidScopedTy dumpTyFuel scope cl.ret) then
    .error s!"[{fnName}] handler clause '{cl.eff}.{cl.op}' signature uses an unbound rigid variable"
  return scope

/-! ### Patterns -/

def checkDumpPat (fuel : Nat) (g : ValidatorGlobal) (scrTy : DumpTy) (pat : DumpPat) :
    Except String (List (String × DumpTy)) :=
  match fuel with
  | 0 => .error "checkDumpPat: fuel exhausted"
  | fuel' + 1 =>
      match pat with
      | .wild pt =>
          if dumpTyEq dumpTyFuel pt scrTy then .ok []
          else .error "wild pattern type mismatch"
      | .var x pt =>
          if dumpTyEq dumpTyFuel pt scrTy then .ok [(x, pt)]
          else .error s!"var pattern '{x}' type mismatch"
      | .lit l =>
          let lt := dumpExprTy (.lit l)
          if dumpTyEq dumpTyFuel lt scrTy then .ok []
          else .error "literal pattern type mismatch"
      | .record rt fs => do
          if !dumpTyEq dumpTyFuel rt scrTy then
            .error "record pattern type mismatch"
          let row ← match rt with
            | .record r => .ok r
            | _ => .error "record pattern on non-record type"
          let rowFields := canonDumpRowFields row
          fs.foldlM (fun acc (lbl, sub, ft) => do
              match rowFields.find? (fun (l, _) => l == lbl) with
              | none => .error s!"record pattern missing field '{lbl}'"
              | some (_, rft) =>
                  if !dumpTyEq dumpTyFuel ft rft then
                    .error s!"record pattern field '{lbl}' type mismatch"
                  let subBinds ← checkDumpPat fuel' g ft sub
                  return acc ++ subBinds
            ) []
      | .variant vt ctor sub pt => do
          if !dumpTyEq dumpTyFuel vt scrTy then
            .error "variant pattern type mismatch"
          match vt with
          | .variant row =>
              let cases := canonDumpRowFields row
              match cases.find? (fun (l, _) => l == ctor) with
              | none => .error s!"variant pattern constructor '{ctor}' absent from row"
              | some (_, cpt) =>
                  if !dumpTyEq dumpTyFuel pt cpt then
                    .error s!"variant pattern '{ctor}' payload type mismatch"
                  checkDumpPat fuel' g pt sub
          | _ => .error "variant pattern on non-variant type"
      | .enumPat et en cn subs => do
          if !dumpTyEq dumpTyFuel et scrTy then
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
              let expFt := substDumpTy dumpTyFuel tm [] cft
              if !dumpTyEq dumpTyFuel expFt pft then
                .error s!"enum pattern '{en}.{cn}' field type mismatch"
              let b ← checkDumpPat fuel' g pft subP
              return acc ++ b
            ) []
      | .orPat p₁ p₂ t => do
          if !dumpTyEq dumpTyFuel t scrTy then
            .error "or-pattern type mismatch"
          let b₁ ← checkDumpPat fuel' g scrTy p₁
          let b₂ ← checkDumpPat fuel' g scrTy p₂
          let sameBinds :=
            b₁.length == b₂.length &&
            b₁.all (fun (n₁, t₁) =>
              match b₂.find? (fun (n₂, _) => n₁ == n₂) with
              | some (_, t₂) => dumpTyEq dumpTyFuel t₁ t₂
              | none => false)
          if !sameBinds then
            .error "or-pattern branch bindings mismatch"
          return b₁

/-! ### Declaration-directed checks -/

def checkPerform (g : ValidatorGlobal) (ctx : ValidatorCtx)
    (ef op : String) (argTys : List DumpTy) (t : DumpTy) : Except String Unit := do
  if !effCoversLabel ctx.activeEff ef then
    .error s!"[{ctx.fnName}] unhandled effect '{ef}.{op}' at perform"
  let (eInfo, opInfo) ← findEffectOp g ctx.fnName ef op
  if opInfo.params.length != argTys.length then
    .error s!"[{ctx.fnName}] perform '{ef}.{op}' arity mismatch"
  let (actItems, actTail) := flattenDumpRow ctx.activeEff
  let (initTm, extraFlex) ← match actItems.find? (fun (l, _) => l == ef) with
    | some (_, payTy) =>
        if eInfo.tyParams.isEmpty then
          if dumpTyEq dumpTyFuel payTy .unit then .ok ([], [])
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
  let _ ← unifySchemeTys dumpTyFuel (extraFlex ++ opInfo.tyVars) opInfo.rowVars
    (opInfo.params ++ [opInfo.ret]) (argTys ++ [t]) (initTm, [])
  return ()

def checkTraitCall (g : ValidatorGlobal) (ctx : ValidatorCtx)
    (tr mn : String) (selfTy : DumpTy) (extraTys : List DumpTy) (rowArgs : List (DumpRow DumpTy))
    (argTys : List DumpTy) (ef : DumpRow DumpTy) (t : DumpTy) : Except String DumpTy := do
  if !effCoversRow ctx.activeEff ef then
    .error s!"[{ctx.fnName}] traitCall '{tr}.{mn}' effect not covered"
  let _ ← match selfTy with
    | .var tv =>
        if ctx.constraints.any (fun c => c.tyVar == tv && c.traitName == tr) then .ok ()
        else .error s!"[{ctx.fnName}] unresolved traitCall '{tr}.{mn}' on unconstrained type variable {tv}"
    | _ => .ok ()
  let inst ← instTraitMethod g ctx.fnName tr mn selfTy extraTys rowArgs argTys.length
  if !dumpTyListEq dumpTyFuel argTys inst.params then
    .error s!"[{ctx.fnName}] traitCall '{tr}.{mn}' argument types mismatch"
  if !dumpTyEq dumpTyFuel inst.ret t then
    .error s!"[{ctx.fnName}] traitCall '{tr}.{mn}' return type mismatch"
  if !effCoversRow ctx.activeEff inst.eff then
    .error s!"[{ctx.fnName}] traitCall '{tr}.{mn}' declared method effect not covered"
  return inst.ret

/-! ### Expressions -/

/-- Synthesizes the `DumpTy` of `expr`, checking every annotation on the way. -/
def checkDumpExpr (fuel : Nat) (g : ValidatorGlobal) (ctx : ValidatorCtx) (expr : DumpExpr) :
    Except String DumpTy :=
  match fuel with
  | 0 => .error s!"[{ctx.fnName}] checkDumpExpr: fuel exhausted"
  | fuel' + 1 =>
      if !exprAnnWf g ctx.rigid expr then
        .error s!"[{ctx.fnName}] out-of-scope rigid variable or non-phantom Rank-2 binder on expression"
      else
      match expr with
      | .lit l => .ok (dumpExprTy (.lit l))
      | .var x t =>
          match ctx.locals.find? (fun (k, _) => k == x) with
          | some (_, lt) =>
              if dumpTyEq dumpTyFuel lt t then .ok lt
              else .error s!"[{ctx.fnName}] local var '{x}' type mismatch"
          | none => .error s!"[{ctx.fnName}] unbound local variable '{x}'"
      | .mutGet x t =>
          match ctx.muts.find? (fun (k, _) => k == x) with
          | some (_, mt) =>
              if dumpTyEq dumpTyFuel mt t then .ok mt
              else .error s!"[{ctx.fnName}] mutGet '{x}' type mismatch"
          | none => .error s!"[{ctx.fnName}] unbound mutable variable '{x}'"
      | .mutSet x v vt => do
          let mt ← match ctx.muts.find? (fun (k, _) => k == x) with
            | some (_, mt) => .ok mt
            | none => .error s!"[{ctx.fnName}] unbound mutable variable '{x}' in mutSet"
          let tv ← checkDumpExpr fuel' g ctx v
          if dumpTyEq dumpTyFuel mt vt && dumpTyEq dumpTyFuel tv vt then .ok .unit
          else .error s!"[{ctx.fnName}] mutSet '{x}' type mismatch"
      | .topFn nm ts rs t => do
          let expArrow ← instTopFn g ctx.fnName nm ts rs
          if dumpTyEq dumpTyFuel expArrow t then .ok expArrow
          else .error s!"[{ctx.fnName}] topFn '{nm}' instantiated signature mismatch"
      | .prim op elOpt args t => do
          let argTys ← args.mapM (checkDumpExpr fuel' g ctx)
          checkDumpPrim ctx op elOpt argTys t
      | .letIn x v vt b t => do
          let tv ← checkDumpExpr fuel' g ctx v
          if !dumpTyEq dumpTyFuel tv vt then
            .error s!"[{ctx.fnName}] let '{x}' initializer type mismatch"
          let tb ← checkDumpExpr fuel' g { ctx with locals := (x, vt) :: ctx.locals } b
          if dumpTyEq dumpTyFuel tb t then .ok tb
          else .error s!"[{ctx.fnName}] let '{x}' body type mismatch"
      | .letMut x v vt b t => do
          let tv ← checkDumpExpr fuel' g ctx v
          if !dumpTyEq dumpTyFuel tv vt then
            .error s!"[{ctx.fnName}] letMut '{x}' initializer type mismatch"
          let tb ← checkDumpExpr fuel' g { ctx with muts := (x, vt) :: ctx.muts } b
          if dumpTyEq dumpTyFuel tb t then .ok tb
          else .error s!"[{ctx.fnName}] letMut '{x}' body type mismatch"
      | .ifElse c tb eb t => do
          let tc ← checkDumpExpr fuel' g ctx c
          let t1 ← checkDumpExpr fuel' g ctx tb
          let t2 ← checkDumpExpr fuel' g ctx eb
          if dumpTyEq dumpTyFuel tc .bool && dumpTyEq dumpTyFuel t1 t && dumpTyEq dumpTyFuel t2 t then .ok t1
          else .error s!"[{ctx.fnName}] if branch or condition type mismatch"
      | .lam ps b eff t => do
          let tb ← checkDumpExpr fuel' g {
              ctx with
              locals := ps.reverse ++ ctx.locals
              activeEff := eff
            } b
          let arrowTy := DumpTy.arrow (ps.map Prod.snd) tb eff
          if dumpTyEq dumpTyFuel arrowTy t then .ok arrowTy
          else .error s!"[{ctx.fnName}] lam signature mismatch"
      | .tyLam qs body t => do
          if qs.isEmpty || qs.any (· ≥ 0) || hasDupInt qs || qs.any ctx.rigid.contains then
            .error s!"[{ctx.fnName}] tyLam binds invalid or duplicate rigid variable"
          match body, t with
          | .lam _ _ _ _, .forallTy fQs fPs fRet fEff =>
              if qs != fQs then
                .error s!"[{ctx.fnName}] tyLam binder list does not match forall type"
              let tb ← checkDumpExpr fuel' g { ctx with rigid := qs ++ ctx.rigid } body
              if dumpTyEq dumpTyFuel tb (.arrow fPs fRet fEff) then .ok t
              else .error s!"[{ctx.fnName}] tyLam body does not match forall arrow type"
          | _, _ => .error s!"[{ctx.fnName}] tyLam expects lam body and forall type"
      | .tyApp poly tyArgs t => do
          let tPoly ← checkDumpExpr fuel' g ctx poly
          match tPoly with
          | .forallTy qVars qPs qRet qEff =>
              if tyArgs.length != qVars.length then
                .error s!"[{ctx.fnName}] tyApp type argument count mismatch"
              let instArrow := substDumpTy dumpTyFuel (qVars.zip tyArgs) [] (.arrow qPs qRet qEff)
              if dumpTyEq dumpTyFuel instArrow t then .ok instArrow
              else .error s!"[{ctx.fnName}] tyApp instantiated type mismatch"
          | _ => .error s!"[{ctx.fnName}] tyApp operand is not a forall type"
      | .app f args eff t => do
          let tf ← checkDumpExpr fuel' g ctx f
          let tArgs ← args.mapM (checkDumpExpr fuel' g ctx)
          match tf with
          | .arrow ps ret fnEff =>
              if !dumpTyListEq dumpTyFuel ps tArgs || !dumpTyEq dumpTyFuel ret t then
                .error s!"[{ctx.fnName}] app argument or return type mismatch"
              if !effCoversRow ctx.activeEff fnEff || !effCoversRow ctx.activeEff eff then
                .error s!"[{ctx.fnName}] app effect row not covered by active effect row"
              .ok ret
          | _ => .error s!"[{ctx.fnName}] app callee is not an arrow"
      | .recLit fs t => do
          let fTys ← fs.mapM (fun (l, e) => do return (l, ← checkDumpExpr fuel' g ctx e))
          let builtRow := fTys.foldr (fun (l, ft) acc => DumpRow.extend l ft acc) DumpRow.empty
          if dumpTyEq dumpTyFuel (.record builtRow) t then .ok (.record builtRow)
          else .error s!"[{ctx.fnName}] recLit type mismatch"
      | .recUpdate base ups t => do
          let tb ← checkDumpExpr fuel' g ctx base
          let upTys ← ups.mapM (fun (l, e) => do return (l, ← checkDumpExpr fuel' g ctx e))
          match tb, t with
          | .record rBase, .record rOut =>
              match applyDumpRecUpdates rBase upTys with
              | some expRow =>
                  if dumpRowEq dumpTyFuel expRow rOut then .ok (.record expRow)
                  else .error s!"[{ctx.fnName}] recUpdate row mismatch against base record"
              | none => .error s!"[{ctx.fnName}] recUpdate updates missing field in base record"
          | _, _ => .error s!"[{ctx.fnName}] recUpdate expects record types"
      | .field tg lbl t => do
          let tTg ← checkDumpExpr fuel' g ctx tg
          match tTg with
          | .record row =>
              match deleteFirstDumpRow lbl row with
              | some (ft, _) =>
                  if dumpTyEq dumpTyFuel ft t then .ok ft
                  else .error s!"[{ctx.fnName}] field '{lbl}' type mismatch"
              | none => .error s!"[{ctx.fnName}] missing field '{lbl}' in record"
          | _ => .error s!"[{ctx.fnName}] field projection on non-record"
      | .variant ctor p t => do
          let tp ← checkDumpExpr fuel' g ctx p
          match t with
          | .variant row =>
              match deleteFirstDumpRow ctor row with
              | some (cpt, _) =>
                  if dumpTyEq dumpTyFuel tp cpt then .ok t
                  else .error s!"[{ctx.fnName}] variant '{ctor}' payload mismatch"
              | none => .error s!"[{ctx.fnName}] variant '{ctor}' absent from row"
          | _ => .error s!"[{ctx.fnName}] variant injection expects variant type"
      | .enumCtor en cn args t => do
          let tArgs ← args.mapM (checkDumpExpr fuel' g ctx)
          let (tyArgs, expFields) ← instEnumCtor g ctx.fnName en cn t args.length
          if dumpTyListEq dumpTyFuel expFields tArgs then .ok (.enumTy en tyArgs)
          else .error s!"[{ctx.fnName}] enumCtor '{en}.{cn}' field types mismatch"
      | .matchExpr scr arms t => do
          if arms.isEmpty then
            .error s!"[{ctx.fnName}] match must have at least one arm"
          let tScr ← checkDumpExpr fuel' g ctx scr
          let _ ← arms.mapM (fun (pat, gOpt, body) => do
              let binds ← checkDumpPat patFuel g tScr pat
              let armCtx := { ctx with locals := binds.reverse ++ ctx.locals }
              match gOpt with
              | some ge =>
                  let tg ← checkDumpExpr fuel' g armCtx ge
                  if !dumpTyEq dumpTyFuel tg .bool then
                    throw s!"[{ctx.fnName}] match guard must be Bool"
              | none => pure ()
              let tb ← checkDumpExpr fuel' g armCtx body
              if !dumpTyEq dumpTyFuel tb t then
                throw s!"[{ctx.fnName}] match arm body type mismatch"
            )
          .ok t
      | .traitCall tr mn selfTy extraTys rowArgs args ef t => do
          let argTys ← args.mapM (checkDumpExpr fuel' g ctx)
          checkTraitCall g ctx tr mn selfTy extraTys rowArgs argTys ef t
      | .perform ef op args t => do
          let argTys ← args.mapM (checkDumpExpr fuel' g ctx)
          checkPerform g ctx ef op argTys t
          .ok t
      | .handle handled body clauses outEff t => do
          if !effCoversRow ctx.activeEff outEff then
            .error s!"[{ctx.fnName}] handle outerEff not covered by active effect row"
          let res ← resolveHandle g ctx.fnName handled clauses
          let tBody ← checkDumpExpr fuel' g { ctx with activeEff := res.innerEff outEff } body
          if !dumpTyEq dumpTyFuel tBody t then
            .error s!"[{ctx.fnName}] handle body type mismatch"
          let _ ← clauses.mapM (fun cl => do
              let scope ← checkClauseBinders ctx.fnName ctx.rigid cl
              let clCtx : ValidatorCtx := {
                ctx with
                locals := cl.params.reverse ++ ctx.locals
                activeEff := outEff
                resumeOpt := some (cl.ret, t)
                rigid := scope
              }
              let tCb ← checkDumpExpr fuel' g clCtx cl.body
              if !dumpTyEq dumpTyFuel tCb t then
                throw s!"[{ctx.fnName}] handler clause '{cl.eff}.{cl.op}' result mismatch"
            )
          .ok tBody
      | .resume arg t => do
          match ctx.resumeOpt with
          | none => .error s!"[{ctx.fnName}] resume outside handler clause"
          | some (opRet, hRes) =>
              let tArg ← checkDumpExpr fuel' g ctx arg
              if dumpTyEq dumpTyFuel tArg opRet && dumpTyEq dumpTyFuel hRes t then .ok hRes
              else .error s!"[{ctx.fnName}] resume argument or result type mismatch"
      | .mask ef body t => do
          let (_, maskedEff) ← match deleteFirstDumpRow ef ctx.activeEff with
            | some hit => .ok hit
            | none => .error s!"[{ctx.fnName}] mask of effect '{ef}' absent from active effect row"
          let tb ← checkDumpExpr fuel' g { ctx with activeEff := maskedEff } body
          if dumpTyEq dumpTyFuel tb t then .ok tb
          else .error s!"[{ctx.fnName}] mask body type mismatch"

/-! ### Declarations and functions -/

/-- Rules 2 and 5 for the declaration tables: every declared variable id is non-negative and no
    declared signature mentions a negative id. -/
def checkDeclIds (g : ValidatorGlobal) : Except String Unit := do
  let neg (xs : List Int) : Bool := xs.any (· < 0)
  let closedTy (t : DumpTy) : Bool := rigidScopedTy dumpTyFuel [] t && wfPhantomRank2Ty dumpTyFuel g t
  let closedRow (r : DumpRow DumpTy) : Bool := rigidScopedRow dumpTyFuel [] r && wfPhantomRank2Row dumpTyFuel g r
  if g.enums.any (fun e => neg e.tyVars || e.ctors.any (fun c => !c.fields.all closedTy)) then
    .error "enum declaration uses a negative type variable id"
  if g.effects.any (fun e => neg e.tyParams || e.ops.any (fun o =>
      neg o.tyVars || neg o.rowVars || !o.params.all closedTy || !closedTy o.ret)) then
    .error "effect declaration uses a negative type or row variable id"
  if g.traits.any (fun t => t.paramVar < 0 || t.methods.any (fun m =>
      m.selfTyVar < 0 || neg m.extraTyVars || neg m.rowVars ||
        !m.params.all closedTy || !closedTy m.ret || !closedRow m.eff)) then
    .error "trait declaration uses a negative type or row variable id"
  if g.impls.any (fun i => neg i.tyVars || !closedTy i.targetTy) then
    .error "impl declaration uses a negative type variable id"
  if g.fns.any (fun f => neg f.tyVars || neg f.rowVars ||
      !f.params.all (fun (_, pt) => closedTy pt) || !closedTy f.ret || !closedRow f.eff) then
    .error "function declaration uses a negative type or row variable id"

/-- A function whose body passed `checkDumpExpr` against the tables `g`. Only `validateFn`
    constructs it, so the kernel lowering cannot be run on a body that was not validated. -/
structure ValidatedFn (g : ValidatorGlobal) where
  private mk ::
  decl : DumpFnDecl

def validateFn (g : ValidatorGlobal) (decl : DumpFnDecl) : Except String (ValidatedFn g) := do
  let closedTy (t : DumpTy) : Bool := rigidScopedTy dumpTyFuel [] t && wfPhantomRank2Ty dumpTyFuel g t
  let closedRow (r : DumpRow DumpTy) : Bool := rigidScopedRow dumpTyFuel [] r && wfPhantomRank2Row dumpTyFuel g r
  if (decl.tyVars ++ decl.rowVars).any (· < 0) ||
     !decl.params.all (fun (_, pt) => closedTy pt) ||
     !closedTy decl.ret || !closedRow decl.eff then
    .error s!"[{decl.name}] function signature uses an out-of-scope rigid variable or non-phantom Rank-2 binder"
  let ctx : ValidatorCtx := {
    fnName := decl.name
    constraints := decl.constraints
    locals := decl.params.reverse
    muts := []
    activeEff := decl.eff
    resumeOpt := none
  }
  let bodyTy ← checkDumpExpr validateFuel g ctx decl.body
  if !dumpTyEq dumpTyFuel bodyTy decl.ret then
    .error s!"[{decl.name}] body type does not match declared return type"
  return ⟨decl⟩

end Rowa.Check
