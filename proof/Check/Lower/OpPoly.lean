import Check.Lower.Match
import Check.Lower.Handle

/-!
# Operation-Polymorphic Handlers (`Check/Lower/OpPoly.lean`)

A handler of an operation `op<a, r>(..) -> ..` cannot be a kernel `handle`: the kernel gives one
effect label one monomorphic signature. Each clause is instead lowered to a System F function
quantified over the clause's rigid binders, and the handled body to selective CPS that applies
it at every `perform` site. The kernel checker's `tyLam` / `rowLam` scoping then enforces that
no binder reaches the handler's answer type, its outer row, or the assumption context.
-/

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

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

def unshiftAssumption (nTy nRow : Nat) : VerifiedAssumption → Except String VerifiedAssumption :=
  VerifiedAssumption.mapTyM (unshiftCoreTy 0 nTy 0 nRow)

def shiftSigEntry (nTy nRow : Nat) (entry : String × EffEntry) : String × EffEntry :=
  let (lbl, e) := entry
  (lbl, {
    e with
    paramTy := renameTy (· + nTy) (· + nRow) e.paramTy
    retTy   := renameTy (· + nTy) (· + nRow) e.retTy
  })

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
  | _ + 1, .lit _ | _ + 1, .var _ _ | _ + 1, .topFn _ _ _ _ | _ + 1, .mutGet _ _
  | _ + 1, .lam _ _ _ _ | _ + 1, .tyLam _ _ _ => false
  | fuel + 1, .perform ef _ args _ =>
      handled.contains ef || args.any (exprUsesHandled handled fuel)
  | fuel + 1, .mask ef body _ =>
      let handled' := handled.erase ef
      !handled'.isEmpty && exprUsesHandled handled' fuel body
  | fuel + 1, .prim _ _ args _ | fuel + 1, .enumCtor _ _ args _ =>
      args.any (exprUsesHandled handled fuel)
  | fuel + 1, .letIn _ v _ b _ | fuel + 1, .letMut _ v _ b _ =>
      exprUsesHandled handled fuel v || exprUsesHandled handled fuel b
  | fuel + 1, .mutSet _ v _ | fuel + 1, .field v _ _ | fuel + 1, .variant _ v _
  | fuel + 1, .resume v _ | fuel + 1, .tyApp v _ _ =>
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
        cs.any (fun cl => exprUsesHandled handled fuel cl.body)

/-- Selective CPS of the body of an operation-polymorphic handler.

    `curH` is the set of handled effects still in scope. A sub-expression that uses none of them
    is lowered directly in the handler's outer row. Otherwise its evaluation order is made
    explicit: operands are bound to temporaries, and a `perform` of a handled operation becomes
    an application of the clause's let-bound polymorphic function to the type and row arguments
    inferred at that site, to the operands, and to the rest of the computation `k`. -/
def lowerOpPolyBody
    (rec : LowerRec) (g : ValidatorGlobal) (clSpecs : List OpPolyClauseSpec)
    (ct : CoreTy) (cOutK : Row CoreTy) (outEff : DumpRow DumpTy) :
    Nat → List String → LowerEnv → DumpExpr →
    (LowerEnv → Lowered → LowerM AnnotatedExpr) →
    LowerM AnnotatedExpr
  | 0, _, curEnv, _, _ =>
      throw s!"[{curEnv.fnName}] operation-polymorphic handler CPS fuel exhausted"
  | cFuel' + 1, curH, curEnv, subE, k => do
      let directInOut (dEnv : LowerEnv) (de : DumpExpr) :=
        rec.infer { dEnv with activeEff := cOutK, activeDumpEff := outEff, nestLabels := [] } de
      let cps := lowerOpPolyBody rec g clSpecs ct cOutK outEff cFuel'
      let varOf (b : LocalBind) : DumpExpr := .var b.name b.dump
      if curH.isEmpty || !exprUsesHandled curH cpsFuel subE then
        k curEnv (← directInOut curEnv subE)
      else
        -- Binds every operand to a temporary, left to right, then continues with their bindings.
        let evalList (lEnv0 : LowerEnv) (es : List DumpExpr)
            (after : LowerEnv → Locals → LowerM AnnotatedExpr) : LowerM AnnotatedExpr :=
          let chain := es.foldr
            (fun a nextStep => fun curLEnv (revBs : Locals) =>
              cps curH curLEnv a
                (fun lEnv1 la => do
                  let tmp : LocalBind := ⟨s!"$opa{lEnv1.locals.length}", la.ty, dumpExprTy a⟩
                  let restAnn ← nextStep (lEnv1.bind tmp) (tmp :: revBs)
                  return .letIn la.ann restAnn))
            (fun finalLEnv revBs => after finalLEnv revBs.reverse)
          chain lEnv0 []
        -- Operands in temporaries, the node itself lowered directly.
        let atomized (es : List DumpExpr) (rebuild : List DumpExpr → Option DumpExpr) :
            LowerM AnnotatedExpr :=
          evalList curEnv es (fun lEnvF bs => do
            match rebuild (bs.map varOf) with
            | some node => k lEnvF (← directInOut lEnvF node)
            | none => throw s!"[{lEnvF.fnName}] operand count changed during operation-polymorphic CPS")
        match subE with
        | .perform ef op pArgs pt =>
            if !curH.contains ef then
              atomized pArgs (fun vs => some (.perform ef op vs pt))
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
                let (tmOut, rmOut) ← liftPure (unifySchemeTys dumpTyFuel flexTvs flexRvs
                  (sp.pDumpsRaw ++ [sp.retDumpRaw]) (bs.map (·.dump) ++ [pt]) (initTm, []))
                let instTys ← flexTvs.mapM (fun tv => do
                  let dt := match tmOut.find? (fun (v, _) => v == tv) with
                    | some (_, bTy) => bTy
                    | none => .unit
                  let ctArg := lEnvF.lowerTy dt
                  if !WfTy [] ctArg then
                    throw s!"[{lEnvF.fnName}] region-scoped type cannot instantiate op-poly '{ef}.{op}'"
                  return ctArg)
                let instRows ← flexRvs.mapM (fun rv => do
                  let dr := match rmOut.find? (fun (v, _) => v == rv) with
                    | some (_, bRow) => bRow
                    | none => .empty
                  let crArg := lowerDataRowFull tyWalkFuel lEnvF.cfg dr
                  if !WfRow [] crArg then
                    throw s!"[{lEnvF.fnName}] region-scoped row cannot instantiate op-poly '{ef}.{op}'"
                  return crArg)
                let instParams := sp.pCoresInner.map (applyPolySubst instTys instRows)
                let instRet :=
                  if sp.neverRet then CoreTy.variant .empty
                  else applyPolySubst instTys instRows sp.retCoreInner
                let coercedArgs ← (bs.zip instParams).mapM (fun (b, expC) => do
                  let vIdx ← match findLocalVar lEnvF.locals b.name with
                    | some (i, _, _) => pure i
                    | none => throw s!"[{lEnvF.fnName}] op-poly arg temporary out of scope"
                  liftPure (coerceAnn coerceFuel b.core expC (.var vIdx)))
                let clIdx ← match findLocalVar lEnvF.locals sp.clVarName with
                  | some (i, _, _) => pure i
                  | none => throw s!"[{lEnvF.fnName}] op-poly clause binding out of scope"
                let withTys := instTys.foldl (fun acc τ => AnnotatedExpr.tyApp τ acc) (.var clIdx)
                let polyInst := instRows.foldl (fun acc r => AnnotatedExpr.rowApp r acc) withTys
                let contLam ←
                  if sp.neverRet then
                    pure (AnnotatedExpr.lam (.variant .empty) cOutK (.absurdVar ct (.var 0)))
                  else do
                    let retTarget := lEnvF.lowerTy pt
                    let coercedRes ← liftPure (coerceAnn coerceFuel instRet retTarget (.var 0))
                    let envK := {
                      lEnvF with
                      locals := ⟨s!"$opres{lEnvF.locals.length}", retTarget, pt⟩ ::
                        ⟨"$opraw", instRet, pt⟩ :: lEnvF.locals
                    }
                    let kBody ← k envK ⟨.var 0, retTarget⟩
                    pure (AnnotatedExpr.lam instRet cOutK (.letIn coercedRes (.conv ct kBody)))
                return .app (.app polyInst (tupleAnnExpr coercedArgs)) contLam)
        | .letIn x v vt b _ =>
            cps curH curEnv v
              (fun env1 lv => do
                let cvt := env1.lowerTy vt
                let lvC ← liftPure (coerceAnn coerceFuel lv.ty cvt lv.ann)
                let bAnn ← cps curH (env1.bind ⟨x, cvt, vt⟩) b k
                return .letIn lvC bAnn)
        | .ifElse c tb eb it =>
            cps curH curEnv c
              (fun env1 lc => do
                let lcB ← liftPure (coerceAnn coerceFuel lc.ty .bool lc.ann)
                let itCore := env1.lowerTy it
                let kJoinNm := s!"$kif{env1.locals.length}"
                let kJoinTy := CoreTy.arrow itCore ct cOutK
                let kJoinBody ← k (env1.bind ⟨s!"$kifv{env1.locals.length}", itCore, it⟩) ⟨.var 0, itCore⟩
                let envJ := env1.bind ⟨kJoinNm, kJoinTy, .unit⟩
                let callJoin := fun (jEnv : LowerEnv) (br : Lowered) => do
                  let brC ← liftPure (coerceAnn coerceFuel br.ty itCore br.ann)
                  match findLocalVar jEnv.locals kJoinNm with
                  | some (ji, _, _) => return AnnotatedExpr.app (.var ji) brC
                  | none => throw s!"[{jEnv.fnName}] op-poly if join continuation out of scope"
                let tbAnn ← cps curH envJ tb callJoin
                let ebAnn ← cps curH envJ eb callJoin
                return .letIn (.lam itCore cOutK kJoinBody) (.ifElse lcB tbAnn ebAnn))
        | .prim pop elOpt pArgs pt =>
            atomized pArgs (fun vs => some (.prim pop elOpt vs pt))
        | .app f aArgs aEff at_ =>
            let (efItems, _) := flattenDumpRow aEff
            if efItems.any (fun (l, _) => curH.contains l) then
              throw s!"[{curEnv.fnName}] indirect call with operation-polymorphic effect"
            atomized (f :: aArgs) (fun vs =>
              match vs with
              | fv :: argVs => some (.app fv argVs aEff at_)
              | [] => none)
        | .traitCall tr mn stTy exTys rArgs tArgs tEf tt =>
            let (efItems, _) := flattenDumpRow tEf
            if efItems.any (fun (l, _) => curH.contains l) then
              throw s!"[{curEnv.fnName}] traitCall with operation-polymorphic effect"
            atomized tArgs (fun vs => some (.traitCall tr mn stTy exTys rArgs vs tEf tt))
        | .field tg lbl ft =>
            atomized [tg] (fun vs =>
              match vs with
              | [v] => some (.field v lbl ft)
              | _ => none)
        | .variant ctor pay vt =>
            atomized [pay] (fun vs =>
              match vs with
              | [v] => some (.variant ctor v vt)
              | _ => none)
        | .enumCtor en cn cArgs et =>
            atomized cArgs (fun vs => some (.enumCtor en cn vs et))
        | .recLit fs rt =>
            atomized (fs.map Prod.snd) (fun vs => some (.recLit ((fs.map Prod.fst).zip vs) rt))
        | .recUpdate base ups rt =>
            atomized (base :: ups.map Prod.snd) (fun vs =>
              match vs with
              | bv :: upVs => some (.recUpdate bv ((ups.map Prod.fst).zip upVs) rt)
              | [] => none)
        | .mutSet x v vt =>
            atomized [v] (fun vs =>
              match vs with
              | [v'] => some (.mutSet x v' vt)
              | _ => none)
        | .mask mef mbody _ =>
            cps (curH.erase mef) curEnv mbody k
        | .tyApp poly ts tt =>
            atomized [poly] (fun vs =>
              match vs with
              | [v] => some (.tyApp v ts tt)
              | _ => none)
        | .matchExpr scr arms mt =>
            cps curH curEnv scr
              (fun env1 lscr => do
                if arms.isEmpty then
                  throw s!"[{env1.fnName}] match must have at least one arm"
                let mtCore := env1.lowerTy mt
                let kJoinNm := s!"$kmat{env1.locals.length}"
                let kJoinTy := CoreTy.arrow mtCore ct cOutK
                let kJoinBody ← k (env1.bind ⟨s!"$kmatv{env1.locals.length}", mtCore, mt⟩) ⟨.var 0, mtCore⟩
                let envWithJ := env1.bind ⟨kJoinNm, kJoinTy, .unit⟩
                let scrOcc := s!"$ops{envWithJ.locals.length}"
                let armData := (arms.zipIdx).map (fun ((pat, gOpt, armBody), i) =>
                  let binds : Locals :=
                    (collectPatBindings patFuel pat).map (fun (nm, pt) => ⟨nm, envWithJ.lowerTy pt, pt⟩)
                  let jn := s!"$opj{envWithJ.locals.length}_{i}"
                  let jTy := CoreTy.arrow (tupleCoreTy (binds.map (·.core))) ct cOutK
                  let mkLam := fun (locs : Locals) =>
                    wrapLamParams binds cOutK locs (fun locs' =>
                      cps curH { envWithJ with locals := locs' } armBody
                        (fun jEnv br => do
                          let brC ← liftPure (coerceAnn coerceFuel br.ty mtCore br.ann)
                          match findLocalVar jEnv.locals kJoinNm with
                          | some (ji, _, _) => return AnnotatedExpr.app (.var ji) brC
                          | none => throw s!"[{jEnv.fnName}] op-poly match join continuation out of scope"))
                  let row : MatchRow :=
                    { pats := [(scrOcc, pat)], binds := [], guard := gOpt, join := jn,
                      joinArgs := binds.map (·.name) }
                  ((jn, jTy, mkLam), row))
                let guardChk := fun (gEnv : LowerEnv) (ge : DumpExpr) (expC : CoreTy) => do
                  let lg ← directInOut gEnv ge
                  liftPure (coerceAnn coerceFuel lg.ty expC lg.ann)
                let tree ← bindArmJoins (armData.map Prod.fst)
                  (⟨scrOcc, lscr.ty, dumpExprTy scr⟩ :: envWithJ.locals)
                  (fun locs' => compileMatchRows guardChk g ct matchFuel
                    { envWithJ with locals := locs', activeEff := cOutK, activeDumpEff := outEff }
                    (armData.map Prod.snd))
                return .letIn (.lam mtCore cOutK kJoinBody) (.letIn lscr.ann tree))
        | _ =>
            throw s!"[{curEnv.fnName}] unsupported construct inside operation-polymorphic handle body"

/-- Lowers the clause of one operation of an operation-polymorphic handler to a function
    quantified over the clause's rigid binders,
    `Λ tyVars. Λ rowVars. λparams. λk. body`, to be let-bound under the name `clVarName`.

    The clause body is lowered with the binders as the innermost type and row variables, so
    every outer type is shifted past them. Assumptions and effect signatures recorded while
    lowering it live outside the quantifiers and are shifted back; one that mentions a binder
    has no type out there and is refused. -/
def lowerOpPolyClause (rec : LowerRec) (env : LowerEnv) (ct : CoreTy) (cOutK : Row CoreTy)
    (outEff : DumpRow DumpTy) (curLocs : Locals) (op : HandledOp) :
    LowerM (LocalBind × AnnotatedExpr × OpPolyClauseSpec) := do
  let cl := op.clause
  let opInfo := op.opInfo
  let neverRet := isNeverRetOp opInfo
  let skTvs : List Int := if neverRet then [] else cl.tyVars
  let skRvs : List Int := cl.rowVars
  let nTy := skTvs.length
  let nRow := skRvs.length
  let opTm := op.effTm ++ opInfo.tyVars.zip (cl.tyVars.map DumpTy.var)
  let opRm := opInfo.rowVars.zip (cl.rowVars.map DumpRow.var)
  let pDumps := opInfo.params.map (substDumpTy dumpTyFuel opTm opRm)
  let retDump := substDumpTy dumpTyFuel opTm opRm opInfo.ret
  let innerCfg : LowerConfig := {
    env.cfg with
    tyBinders := (skTvs.reverse.map TyBinder.tyVar) ++ env.cfg.tyBinders
    rowVars := skRvs.reverse ++ env.cfg.rowVars
    regQuantStack := List.replicate nTy false ++ env.cfg.regQuantStack
  }
  let shiftT (τ : CoreTy) : CoreTy := renameTy (· + nTy) (· + nRow) τ
  let shiftR (r : Row CoreTy) : Row CoreTy := renameRow (· + nTy) (· + nRow) r
  let ctInner := shiftT ct
  let εInner := shiftR cOutK
  let pCoresInner := pDumps.map (lowerDumpTyFull tyWalkFuel innerCfg)
  let paramTyInner := tupleCoreTy pCoresInner
  let retTyInner :=
    if neverRet then CoreTy.variant .empty else lowerDumpTyFull tyWalkFuel innerCfg retDump
  let kTyInner := CoreTy.arrow retTyInner ctInner εInner
  let shiftedLocs : Locals := curLocs.map (fun b => { b with core := shiftT b.core })
  let shiftedMuts := env.muts.map (fun m => { m with cellTy := shiftT m.cellTy })
  let params : Locals :=
    (cl.params.zip (pCoresInner.zip pDumps)).map (fun ((nm, _), (pc, pd)) => ⟨nm, pc, pd⟩)
  let resumeName := s!"$presume{curLocs.length}"
  let stBeforeCl ← get
  let aLen0 := stBeforeCl.assumptions.length
  if nTy > 0 || nRow > 0 then
    set { stBeforeCl with sigEntries := stBeforeCl.sigEntries.map (shiftSigEntry nTy nRow) }
  let clBody ← unpackTupleParams params (fun locs' =>
    rec.check {
      env with
      cfg := innerCfg
      locals := locs'
      muts := shiftedMuts
      activeEff := εInner
      activeDumpEff := outEff
      resume := some { name := resumeName, argTy := retTyInner, resTy := ctInner, eff := εInner }
      nestLabels := []
    } cl.body ctInner
  ) (⟨resumeName, kTyInner, .unit⟩ :: ⟨"$php", paramTyInner, .unit⟩ :: shiftedLocs) 1
  if nTy > 0 || nRow > 0 then
    let stAfterCl ← get
    let newAs ← liftPure ((stAfterCl.assumptions.drop aLen0).mapM (unshiftAssumption nTy nRow))
    let allSigs ← liftPure (stAfterCl.sigEntries.mapM (unshiftSigEntry nTy nRow))
    set ({
      stAfterCl with
      assumptions := stAfterCl.assumptions.take aLen0 ++ newAs
      sigEntries := allSigs
    } : LowerState)
  let monoLam := AnnotatedExpr.lam paramTyInner εInner (.lam kTyInner εInner (.conv ctInner clBody))
  let monoTy := CoreTy.arrow paramTyInner (.arrow kTyInner ctInner εInner) εInner
  let polyExpr :=
    (List.range nTy).foldr (fun _ acc => AnnotatedExpr.tyLam acc)
      ((List.range nRow).foldr (fun _ acc => AnnotatedExpr.rowLam acc) monoLam)
  let polyTy :=
    (List.range nTy).foldr (fun _ acc => CoreTy.forallTy acc)
      ((List.range nRow).foldr (fun _ acc => CoreTy.forallRow acc) monoTy)
  let clVarName := s!"$hcl_{op.effName}_{opInfo.name}_{curLocs.length}"
  let spec : OpPolyClauseSpec := {
    effName := op.effName
    opName := opInfo.name
    clVarName := clVarName
    opInfo := opInfo
    neverRet := neverRet
    pDumpsRaw := opInfo.params.map (substDumpTy dumpTyFuel op.effTm [])
    retDumpRaw := substDumpTy dumpTyFuel op.effTm [] opInfo.ret
    pCoresInner := pCoresInner
    retCoreInner := retTyInner
  }
  return (⟨clVarName, polyTy, .unit⟩, polyExpr, spec)

/-- A handler with an operation-polymorphic operation: every clause is let-bound as a
    quantified function and the handled body is lowered by selective CPS over them. -/
def lowerHandleOpPoly (rec : LowerRec) (g : ValidatorGlobal) (env : LowerEnv)
    (res : HandleResolution) (handled : List String) (body : DumpExpr)
    (outEff : DumpRow DumpTy) (ct : CoreTy) (cOutK : Row CoreTy) : LowerM AnnotatedExpr := do
  let (finalLocs, clBindsRev, clSpecsRev) ← res.ops.foldlM
    (fun (curLocs, bindsAcc, specsAcc) op => do
      let (clBind, clAnn, spec) ← lowerOpPolyClause rec env ct cOutK outEff curLocs op
      return (clBind :: curLocs, clAnn :: bindsAcc, spec :: specsAcc))
    (env.locals, ([] : List AnnotatedExpr), ([] : List OpPolyClauseSpec))
  let cpsResult ← lowerOpPolyBody rec g clSpecsRev.reverse ct cOutK outEff
    cpsFuel handled { env with locals := finalLocs } body
    (fun _ b => liftPure (coerceAnn coerceFuel b.ty ct b.ann))
  return clBindsRev.reverse.foldr (fun clAnn acc => AnnotatedExpr.letIn clAnn acc) cpsResult

end Rowa.Check
