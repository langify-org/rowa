import Check.Lower.OpPoly
import Check.Lower.Mut

/-!
# Kernel Lowering of `DumpExpr` (`Check/Lower/Expr.lean`)

`lowerExpr` translates a validated `DumpExpr` into an `AnnotatedExpr` of the kernel calculus. It
is a dispatcher: each construct is lowered by a non-recursive helper that reaches its
sub-expressions through a `LowerRec`, here or in `Mut.lean`, `Match.lean`, `Handle.lean` and
`OpPoly.lean`.

Three conventions hold for every helper.

- **Annotations are read, not checked.** The input passed `checkDumpExpr`, so a helper takes
  shape information (the parameter types of a callee, the row of a record) from `dumpExprTy`
  and never compares `DumpTy`s. Kernel types come from the lowered sub-terms themselves.
- **The result is typed at the node's annotation.** A helper returns its term coerced to the
  lowering of the node's own annotation (`Lowered.coerceTo`), so a parent can rely on
  `l.ty = env.lowerTy (dumpExprTy e)` up to the declared type of a `perform`.
- **Assumption types come from declarations.** Every `VerifiedAssumption` is built from a
  resolver of `Check/Decl.lean` or, for a primitive, from the kernel types of its lowered
  operands and its validated result annotation; never from the annotation of an operand.

The lowering is not proved to preserve meaning (`TrustedComponent.kernelLowering`). The proved
kernel checker judges every term it produces (`Check/Pipeline.lean`).
-/

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

/-! ### Literals, variables and bindings -/

def lowerLit : DumpLit → Lowered
  | .unit => ⟨.unit, .unit⟩
  | .int n => ⟨.lit n, .int⟩
  | .int64 s => ⟨.int64Lit s, .int64⟩
  | .float s => ⟨.floatLit s, .float⟩
  | .bool b => ⟨.boolLit b, .bool⟩
  | .str s => ⟨.strLit s, .str⟩

def lowerVar (env : LowerEnv) (x : String) (t : DumpTy) : LowerM Lowered :=
  match findLocalVar env.locals x with
  | some (idx, core, _) => (⟨.var idx, core⟩ : Lowered).coerceTo env t
  | none => throw s!"[{env.fnName}] unbound local variable '{x}'"

def lowerLet (rec : LowerRec) (env : LowerEnv) (x : String) (v : DumpExpr) (vt : DumpTy)
    (b : DumpExpr) (t : DumpTy) : LowerM Lowered := do
  let cvt := env.lowerTy vt
  let ct := env.lowerTy t
  let lv ← rec.check env v cvt
  let lb ← rec.check (env.bind ⟨x, cvt, vt⟩) b ct
  return ⟨.letIn lv lb, ct⟩

def lowerIf (rec : LowerRec) (env : LowerEnv) (c tb eb : DumpExpr) (t : DumpTy) : LowerM Lowered := do
  let ct := env.lowerTy t
  let lc ← rec.check env c .bool
  let ltb ← rec.check env tb ct
  let leb ← rec.check env eb ct
  return ⟨.ifElse lc ltb leb, ct⟩

/-! ### Functions and calls -/

/-- A lambda whose body runs in the kernel effect row `cEff`. The body is lowered once, against
    the lowering of its own annotation. -/
def lowerLamIn (rec : LowerRec) (env : LowerEnv) (ps : List (String × DumpTy)) (b : DumpExpr)
    (eff : DumpRow DumpTy) (cEff : Row CoreTy) : LowerM Lowered := do
  let params : Locals := ps.map (fun (nm, pt) => ⟨nm, env.lowerTy pt, pt⟩)
  let cCod := env.lowerTy (dumpExprTy b)
  let lamAnn ← wrapLamParams params cEff env.locals (fun locs' =>
    rec.check { env with locals := locs', activeEff := cEff, activeDumpEff := eff, nestLabels := [] } b cCod)
  return ⟨lamAnn, .arrow (tupleCoreTy (params.map (·.core))) cCod cEff⟩

def lowerOneRank2Binder (env : LowerEnv) (qv : Int) (k : LowerEnv → LowerM Lowered) : LowerM Lowered := do
  let shiftT (τ : CoreTy) : CoreTy := renameTy (· + 1) id τ
  let shiftR (r : Row CoreTy) : Row CoreTy := renameRow (· + 1) id r
  let innerCfg : LowerConfig := {
    env.cfg with
    tyBinders     := (.tyVar qv) :: env.cfg.tyBinders
    rank2Vars     := qv :: env.cfg.rank2Vars
    regQuantStack := true :: env.cfg.regQuantStack
  }
  let shiftedLocs := env.locals.map (fun b => { b with core := shiftT b.core })
  let shiftedMuts := env.muts.map (fun m => { m with cellTy := shiftT m.cellTy })
  let stBefore ← get
  let aLen0 := stBefore.assumptions.length
  set { stBefore with sigEntries := stBefore.sigEntries.map (shiftSigEntry 1 0) }
  let innerEnv : LowerEnv := {
    env with
    cfg       := innerCfg
    locals    := shiftedLocs
    muts      := shiftedMuts
    activeEff := shiftR env.activeEff
  }
  let sub ← k innerEnv
  let stAfter ← get
  let wrappedNewAs := (stAfter.assumptions.drop aLen0).map (fun a => a.mapTy CoreTy.forallTy)
  let unshiftedSigs ← liftPure (stAfter.sigEntries.mapM (unshiftSigEntry 1 0))
  set {
    stAfter with
    assumptions := stAfter.assumptions.take aLen0 ++ wrappedNewAs
    sigEntries  := unshiftedSigs
  }
  return ⟨.tyLam sub.ann, .forallTy sub.ty⟩

def lowerRank2Binders (env : LowerEnv) : List Int → (LowerEnv → LowerM Lowered) → LowerM Lowered
  | [], k => k env
  | qv :: qvs, k => lowerOneRank2Binder env qv (fun env1 => lowerRank2Binders env1 qvs k)

def lowerLam (rec : LowerRec) (env : LowerEnv) (ps : List (String × DumpTy)) (b : DumpExpr)
    (eff : DumpRow DumpTy) (t : DumpTy) : LowerM Lowered := do
  (← lowerLamIn rec env ps b eff (env.lowerEff eff)).coerceTo env t

def lowerTyLam (rec : LowerRec) (env : LowerEnv) (qVars : List Int) (body : DumpExpr) (t : DumpTy) :
    LowerM Lowered := do
  let built ← lowerRank2Binders env qVars (fun innerEnv => rec.infer innerEnv body)
  built.coerceTo env t

def lowerTyApp (rec : LowerRec) (env : LowerEnv) (poly : DumpExpr) (tyArgs : List DumpTy) (t : DumpTy) :
    LowerM Lowered := do
  let lPoly ← rec.infer env poly
  let cArgs := tyArgs.map env.lowerTy
  let appliedAnn := cArgs.foldl (fun acc τ => .tyApp τ acc) lPoly.ann
  let appliedCore := cArgs.foldl (fun acc τ =>
      match acc with | .forallTy b => substTy0 τ b | other => other
    ) lPoly.ty
  (⟨appliedAnn, appliedCore⟩ : Lowered).coerceTo env t

def lowerApp (rec : LowerRec) (env : LowerEnv) (f : DumpExpr) (args : List DumpExpr) (t : DumpTy) :
    LowerM Lowered := do
  let lf ← rec.infer env f
  match dumpExprTy f, lf.ty with
  | .arrow psDump _ _, .arrow _ cRet cFnEff =>
      if psDump.length != args.length then
        throw s!"[{env.fnName}] app argument count mismatch"
      let lArgs ← (args.zip psDump).mapM (fun (a, pd) => rec.check env a (env.lowerTy pd))
      let call := maskedCallAnn (callMasks env.nestLabels env.activeEff cFnEff) lf.ann lArgs
      (⟨call, cRet⟩ : Lowered).coerceTo env t
  | _, _ => throw s!"[{env.fnName}] app callee is not an arrow"

def lowerTopFn (g : ValidatorGlobal) (env : LowerEnv) (nm : String) (ts : List DumpTy)
    (rs : List (DumpRow DumpTy)) (t : DumpTy) : LowerM Lowered := do
  let declCore := env.lowerTy (← liftPure (instTopFn g env.fnName nm ts rs))
  let ref ← allocVerifiedVar env (.topFnRef nm declCore)
  (⟨ref, declCore⟩ : Lowered).coerceTo env t

def lowerTraitCall (rec : LowerRec) (g : ValidatorGlobal) (env : LowerEnv) (tr mn : String)
    (selfTy : DumpTy) (extraTys : List DumpTy) (rowArgs : List (DumpRow DumpTy))
    (args : List DumpExpr) (t : DumpTy) : LowerM Lowered := do
  let inst ← liftPure (instTraitMethod g env.fnName tr mn selfTy extraTys rowArgs args.length)
  let paramCores := inst.params.map env.lowerTy
  let lArgs ← (args.zip paramCores).mapM (fun (a, pc) => rec.check env a pc)
  let retCore := env.lowerTy inst.ret
  let cEff := env.lowerEff inst.eff
  let method ← allocVerifiedVar env (.traitMethod tr mn (.arrow (tupleCoreTy paramCores) retCore cEff))
  let call := maskedCallAnn (callMasks env.nestLabels env.activeEff cEff) method lArgs
  (⟨call, retCore⟩ : Lowered).coerceTo env t

/-- Operation clause `λ_: Unit. λk: (Unit -> τ / ε). k ()` of a region-capability `handle` frame. -/
def regionNoopOpClause (resTy : CoreTy) (ε : Row CoreTy) : AnnotatedExpr :=
  .lam .unit ε (.lam (.arrow .unit resTy ε) ε (.app (.var 0) .unit))

/-- Extracts the newly introduced region id `h` for `"St"` or `"AsyncScope"` from a row. -/
def findFreshRegionInRow (effName : String) (alreadyBound : List Int) (r : DumpRow DumpTy) : Option Int :=
  let (items, _) := flattenDumpRow r
  items.findSome? (fun (l, p) =>
    if l == effName then
      match p with
      | .region h => if alreadyBound.contains h then none else some h
      | _ => none
    else none)

/-- Runs `kBody` inside a System F `tyLam` quantifying over region `h`, paired with a scoped
    kernel `handle` discharging capability label `regLabel`, and eliminates the `tyLam` + thunk
    via `(.tyApp .unit (.tyLam (.lam .unit εOuter (handle regLabel ...)))) ()`.
    Because `checkCalculusExpr` shifts the outer return type `ct` under `tyLam` (`shiftTy ct`),
    any `Ref<h, _>`, `AsyncScope<h>`, `Task<h, _>`, or `{ St<h> }` / `{ AsyncScope<h> }` closure
    attempting to escape into `t` is rejected by the proved kernel checker (`tvar 0 ≠ shiftTy ct`
    or unhandled `regLabel`). -/
def lowerInRegionScope (env : LowerEnv) (h : Int) (isScope : Bool) (regLabel : String)
    (innerDumpEff : DumpRow DumpTy) (t : DumpTy)
    (kBody : LowerEnv → CoreTy → LowerM AnnotatedExpr) : LowerM Lowered := do
  let ct := env.lowerTy t
  let shiftT (τ : CoreTy) : CoreTy := renameTy (· + 1) id τ
  let shiftR (r : Row CoreTy) : Row CoreTy := renameRow (· + 1) id r
  let ctInner := shiftT ct
  let εOuter := shiftR env.activeEff
  let εBody := Row.extend regLabel .unit εOuter
  let innerCfg : LowerConfig := {
    env.cfg with
    tyBinders        := (.region h) :: env.cfg.tyBinders
    keepStRegions    := if isScope then env.cfg.keepStRegions else h :: env.cfg.keepStRegions
    keepScopeRegions := if isScope then h :: env.cfg.keepScopeRegions else env.cfg.keepScopeRegions
    regQuantStack    := true :: env.cfg.regQuantStack
  }
  let shiftedLocs : Locals :=
    ⟨"$regUnit", .unit, .unit⟩ :: env.locals.map (fun b => { b with core := shiftT b.core })
  let shiftedMuts := env.muts.map (fun m => { m with cellTy := shiftT m.cellTy })
  let stBefore ← get
  let aLen0 := stBefore.assumptions.length
  set { stBefore with sigEntries := stBefore.sigEntries.map (shiftSigEntry 1 0) }
  registerEffSig regLabel { paramTy := .unit, retTy := .unit, mode := .control }
  let innerEnv : LowerEnv := {
    env with
    cfg           := innerCfg
    locals        := shiftedLocs
    muts          := shiftedMuts
    activeEff     := εBody
    activeDumpEff := innerDumpEff
  }
  let bodyAnn ← kBody innerEnv ctInner
  let stAfter ← get
  let wrappedNewAs := (stAfter.assumptions.drop aLen0).map (fun a => a.mapTy CoreTy.forallTy)
  let unshiftedSigs ← liftPure (stAfter.sigEntries.mapM (unshiftSigEntry 1 0))
  set {
    stAfter with
    assumptions := stAfter.assumptions.take aLen0 ++ wrappedNewAs
    sigEntries  := unshiftedSigs
  }
  let handled := AnnotatedExpr.handle regLabel ctInner (.conv ctInner bodyAnn)
    (.lam ctInner εOuter (.var 0)) (regionNoopOpClause ctInner εOuter)
  let polyThunk := AnnotatedExpr.tyLam (.lam .unit εOuter handled)
  return ⟨.app (.tyApp .unit polyThunk) .unit, ct⟩

def lowerRunSt (rec : LowerRec) (env : LowerEnv) (args : List DumpExpr) (t : DumpTy) :
    LowerM Lowered := do
  match args with
  | [.lam [] b eff _] =>
      let h := (findFreshRegionInRow "St" env.cfg.keepStRegions eff).getD (-1)
      let regLabel := s!"Region(St)$r{h}"
      lowerInRegionScope env h false regLabel (.extend "St" (.region h) env.activeDumpEff) t
        (fun innerEnv ctInner => rec.check innerEnv b ctInner)
  | [thunkExpr] =>
      let eff ← match dumpExprTy thunkExpr with
        | .arrow [] _ eff => pure eff
        | _ => throw s!"[{env.fnName}] runSt expects thunk argument"
      let h := (findFreshRegionInRow "St" env.cfg.keepStRegions eff).getD (-1)
      let regLabel := s!"Region(St)$r{h}"
      lowerInRegionScope env h false regLabel (.extend "St" (.region h) env.activeDumpEff) t
        (fun innerEnv ctInner => do
          let lth ← rec.infer innerEnv thunkExpr
          match lth.ty with
          | .arrow _ cRet cFnEff =>
              let call := maskedCallAnn (callMasks innerEnv.nestLabels innerEnv.activeEff cFnEff) lth.ann []
              liftPure (coerceAnn coerceFuel cRet ctInner call)
          | _ => throw s!"[{env.fnName}] runSt lowered operand is not an arrow")
  | _ => throw s!"[{env.fnName}] runSt expects 1 thunk argument"

def lowerRunStRawBuilder (rec : LowerRec) (env : LowerEnv) (opName : String)
    (mkRawDumpTy : Int → DumpTy) (args : List DumpExpr) (t : DumpTy) : LowerM Lowered := do
  match args with
  | [.lam [] b eff _] =>
      let h := (findFreshRegionInRow "St" env.cfg.keepStRegions eff).getD (-1)
      let regLabel := s!"Region(St)$r{h}"
      let rawDumpTy := mkRawDumpTy h
      lowerInRegionScope env h false regLabel (.extend "St" (.region h) env.activeDumpEff) t
        (fun innerEnv ctInner => do
          let rawCoreTy := innerEnv.lowerTy rawDumpTy
          let freezeTy := CoreTy.arrow rawCoreTy ctInner (.extend regLabel .unit .empty)
          let freeze ← allocVerifiedVar innerEnv (.primIntrinsic opName freezeTy)
          let rawAnn ← rec.check innerEnv b rawCoreTy
          return .app freeze rawAnn)
  | [thunkExpr] =>
      let eff ← match dumpExprTy thunkExpr with
        | .arrow [] _ eff => pure eff
        | _ => throw s!"[{env.fnName}] {opName} expects thunk argument"
      let h := (findFreshRegionInRow "St" env.cfg.keepStRegions eff).getD (-1)
      let regLabel := s!"Region(St)$r{h}"
      let rawDumpTy := mkRawDumpTy h
      lowerInRegionScope env h false regLabel (.extend "St" (.region h) env.activeDumpEff) t
        (fun innerEnv ctInner => do
          let rawCoreTy := innerEnv.lowerTy rawDumpTy
          let freezeTy := CoreTy.arrow rawCoreTy ctInner (.extend regLabel .unit .empty)
          let freeze ← allocVerifiedVar innerEnv (.primIntrinsic opName freezeTy)
          let lth ← rec.infer innerEnv thunkExpr
          match lth.ty with
          | .arrow _ cRet cFnEff =>
              let call := maskedCallAnn (callMasks innerEnv.nestLabels innerEnv.activeEff cFnEff) lth.ann []
              let rawAnn ← liftPure (coerceAnn coerceFuel cRet rawCoreTy call)
              return .app freeze rawAnn
          | _ => throw s!"[{env.fnName}] {opName} lowered operand is not an arrow")
  | _ => throw s!"[{env.fnName}] {opName} expects 1 thunk argument"

def lowerAsyncScope (rec : LowerRec) (env : LowerEnv) (opName : String) (args : List DumpExpr) (t : DumpTy) :
    LowerM Lowered := do
  match args with
  | [.lam [(sNm, sDumpTy)] b eff _] =>
      let hFromParam := match sDumpTy with
        | .enumTy "AsyncScope" [.region r] =>
            if env.cfg.keepScopeRegions.contains r then none else some r
        | _ => none
      let h := (hFromParam.orElse (fun () => findFreshRegionInRow "AsyncScope" env.cfg.keepScopeRegions eff)).getD (-1)
      let regLabel := s!"Region(AsyncScope)$r{h}"
      lowerInRegionScope env h true regLabel (.extend "AsyncScope" (.region h) env.activeDumpEff) t
        (fun innerEnv ctInner => do
          let sCoreTy := innerEnv.lowerTy sDumpTy
          let mkScopeTy := CoreTy.arrow .unit sCoreTy (.extend regLabel .unit .empty)
          let mkScope ← allocVerifiedVar innerEnv (.primIntrinsic opName mkScopeTy)
          let bodyAnn ← rec.check (innerEnv.bind ⟨sNm, sCoreTy, sDumpTy⟩) b ctInner
          return .letIn (.app mkScope .unit) bodyAnn)
  | [cbExpr] =>
      let (sDumpTy, eff) ← match dumpExprTy cbExpr with
        | .arrow [sDumpTy] _ eff => pure (sDumpTy, eff)
        | _ => throw s!"[{env.fnName}] asyncScope expects (AsyncScope<h>) -> T callback"
      let hFromParam := match sDumpTy with
        | .enumTy "AsyncScope" [.region r] =>
            if env.cfg.keepScopeRegions.contains r then none else some r
        | _ => none
      let h := (hFromParam.orElse (fun () => findFreshRegionInRow "AsyncScope" env.cfg.keepScopeRegions eff)).getD (-1)
      let regLabel := s!"Region(AsyncScope)$r{h}"
      lowerInRegionScope env h true regLabel (.extend "AsyncScope" (.region h) env.activeDumpEff) t
        (fun innerEnv ctInner => do
          let sCoreTy := innerEnv.lowerTy sDumpTy
          let mkScopeTy := CoreTy.arrow .unit sCoreTy (.extend regLabel .unit .empty)
          let mkScope ← allocVerifiedVar innerEnv (.primIntrinsic opName mkScopeTy)
          let lcb ← rec.infer innerEnv cbExpr
          match lcb.ty with
          | .arrow _ cRet cFnEff =>
              let call := maskedCallAnn (callMasks innerEnv.nestLabels innerEnv.activeEff cFnEff)
                lcb.ann [.app mkScope .unit]
              liftPure (coerceAnn coerceFuel cRet ctInner call)
          | _ => throw s!"[{env.fnName}] asyncScope lowered operand is not an arrow")
  | _ => throw s!"[{env.fnName}] asyncScope expects 1 callback argument"

/-- A primitive is an application of its `primIntrinsic` contract; Rank-2 region delimiters
    (`__rt_run_st*`, `__rt_async_scope`) are lowered to `tyLam` + scoped region-capability `handle` scopes above. -/
def lowerPrim (rec : LowerRec) (env : LowerEnv) (op : String) (args : List DumpExpr) (t : DumpTy) :
    LowerM Lowered := do
  match op with
  | "__rt_run_st" => lowerRunSt rec env args t
  | "__rt_run_st_array" =>
      let elemDumpTy ← match t with
        | .array el => pure el
        | _ => throw s!"[{env.fnName}] __rt_run_st_array must have Array<T> result type"
      lowerRunStRawBuilder rec env op (fun h => .enumTy "WasmArray" [.region h, elemDumpTy]) args t
  | "__rt_run_st_i8_array" =>
      lowerRunStRawBuilder rec env op (fun h => .enumTy "WasmI8Array" [.region h]) args t
  | "__rt_async_scope" => lowerAsyncScope rec env op args t
  | _ =>
      let lArgs ← args.mapM (rec.infer env)
      let retCore := env.lowerTy t
      let primEff := primCoreEffect env op (args.map dumpExprTy) t
      let contract := CoreTy.arrow (tupleCoreTy (lArgs.map (·.ty))) retCore primEff
      let prim ← allocVerifiedVar env (.primIntrinsic op contract)
      return ⟨.app prim (tupleAnnExpr (lArgs.map (·.ann))), retCore⟩

def lowerIntAdd (rec : LowerRec) (env : LowerEnv) (a b : DumpExpr) : LowerM Lowered := do
  let la ← rec.check env a .int
  let lb ← rec.check env b .int
  return ⟨.add la lb, .int⟩

/-! ### Records, variants and nominal enums -/

def lowerRecLit (rec : LowerRec) (env : LowerEnv) (fs : List (String × DumpExpr)) (t : DumpTy) :
    LowerM Lowered := do
  let (_, _, fieldsRev) ← fs.foldlM
    (fun (curLocs, idx, acc) (lbl, fe) => do
      let lfe ← rec.infer { env with locals := curLocs } fe
      return ((⟨s!"_rf{idx}", lfe.ty, dumpExprTy fe⟩ : LocalBind) :: curLocs, idx + 1,
        (lbl, lfe.ann, lfe.ty) :: acc))
    (env.locals, 0, ([] : List (String × AnnotatedExpr × CoreTy)))
  let ct := env.lowerTy t
  return ⟨← packSortedRecordLet fieldsRev.reverse env.locals.length [] ct, ct⟩

def lowerField (rec : LowerRec) (env : LowerEnv) (tg : DumpExpr) (lbl : String) (t : DumpTy) :
    LowerM Lowered := do
  let ltg ← rec.infer env tg
  match ltg.ty with
  | .record row =>
      match lookupRowDec lbl row with
      | some fieldCore => (⟨.recSelect ltg.ann lbl, fieldCore⟩ : Lowered).coerceTo env t
      | none => throw s!"[{env.fnName}] missing field '{lbl}' in lowered CoreTy record"
  | _ => throw s!"[{env.fnName}] field projection on non-record CoreTy"

def lowerRecUpdate (rec : LowerRec) (env : LowerEnv) (base : DumpExpr)
    (ups : List (String × DumpExpr)) (t : DumpTy) : LowerM Lowered := do
  let ct := env.lowerTy t
  let lbase ← rec.infer env base
  let baseRow ← match lbase.ty with
    | .record r => pure r
    | _ => throw s!"[{env.fnName}] recUpdate lowered base is not a record"
  let startLocs : Locals := ⟨"_ru_base", lbase.ty, dumpExprTy base⟩ :: env.locals
  let (finalLocs, _, upsRev) ← ups.foldlM
    (fun (curLocs, idx, acc) (lbl, ue) => do
      let lue ← rec.infer { env with locals := curLocs } ue
      return ((⟨s!"_ru_{idx}", lue.ty, dumpExprTy ue⟩ : LocalBind) :: curLocs, idx + 1,
        (lbl, lue.ann, curLocs.length, lue.ty) :: acc))
    (startLocs, 0, ([] : List (String × AnnotatedExpr × Nat × CoreTy)))
  let out ← packRecUpdateLet lbase.ann upsRev.reverse env.locals.length finalLocs.length baseRow ct
  return ⟨out, ct⟩

def lowerVariant (rec : LowerRec) (env : LowerEnv) (ctor : String) (pay : DumpExpr) (t : DumpTy) :
    LowerM Lowered := do
  let ct := env.lowerTy t
  match ct with
  | .variant row =>
      match deleteFirst ctor row with
      | some (payCore, restRow) =>
          let lpay ← rec.check env pay payCore
          return ⟨.conv ct (.inj restRow ctor lpay), ct⟩
      | none => throw s!"[{env.fnName}] variant '{ctor}' absent from lowered CoreTy row"
  | _ => throw s!"[{env.fnName}] variant injection expects variant CoreTy"

def lowerEnumCtor (rec : LowerRec) (g : ValidatorGlobal) (env : LowerEnv) (en cn : String)
    (args : List DumpExpr) (t : DumpTy) : LowerM Lowered := do
  let (tyArgs, fieldDumps) ← liftPure (instEnumCtor g env.fnName en cn t args.length)
  let fieldCores := fieldDumps.map env.lowerTy
  let lArgs ← (args.zip fieldCores).mapM (fun (a, fc) => rec.check env a fc)
  let enumCore := env.lowerTy (.enumTy en tyArgs)
  let ctor ← allocVerifiedVar env (.nominalIntro en cn (.arrow (tupleCoreTy fieldCores) enumCore .empty))
  return ⟨.app ctor (tupleAnnExpr lArgs), enumCore⟩

def lowerMatch (rec : LowerRec) (g : ValidatorGlobal) (env : LowerEnv) (scr : DumpExpr)
    (arms : List (DumpPat × Option DumpExpr × DumpExpr)) (t : DumpTy) : LowerM Lowered := do
  if arms.isEmpty then
    throw s!"[{env.fnName}] match must have at least one arm"
  let ct := env.lowerTy t
  let lscr ← rec.infer env scr
  let depth := env.locals.length
  let scrOcc := s!"$s{depth}"
  let armData := (arms.zipIdx).map (fun ((pat, gOpt, body), i) =>
    let binds : Locals :=
      (collectPatBindings patFuel pat).map (fun (nm, pt) => ⟨nm, env.lowerTy pt, pt⟩)
    let jn := s!"$j{depth}_{i}"
    let jTy := CoreTy.arrow (tupleCoreTy (binds.map (·.core))) ct env.activeEff
    let mkLam := fun (locs : Locals) =>
      wrapLamParams binds env.activeEff locs (fun locs' => rec.check { env with locals := locs' } body ct)
    let row : MatchRow :=
      { pats := [(scrOcc, pat)], binds := [], guard := gOpt, join := jn, joinArgs := binds.map (·.name) }
    ((jn, jTy, mkLam), row))
  let tree ← bindArmJoins (armData.map Prod.fst) (⟨scrOcc, lscr.ty, dumpExprTy scr⟩ :: env.locals)
    (fun locs' => compileMatchRows rec.check g ct matchFuel { env with locals := locs' } (armData.map Prod.snd))
  return ⟨.letIn lscr.ann tree, ct⟩

/-! ### Effects -/

/-- `perform` of a monomorphic operation: the kernel `perform` of the operation's own label,
    masked past the frames of the handler nest being lowered that carry the same label. -/
def lowerPerform (rec : LowerRec) (g : ValidatorGlobal) (env : LowerEnv) (ef op : String)
    (args : List DumpExpr) (t : DumpTy) : LowerM Lowered := do
  let (eInfo, opInfo) ← liftPure (findEffectOp g env.fnName ef op)
  let (actItems, _) := flattenDumpRow env.activeDumpEff
  let effArgs ← match actItems.find? (fun (l, _) => l == ef) with
    | some (_, pay) => pure (effArgsOfPayload pay)
    | none => throw s!"[{env.fnName}] effect '{ef}' is not an explicit label of the active effect row"
  if effArgs.length != eInfo.tyParams.length then
    throw s!"[{env.fnName}] effect '{ef}' type argument count mismatch"
  if isOpPolyOp opInfo then
    throw s!"[{env.fnName}] unhandled operation-polymorphic '{ef}.{op}'"
  if args.length != opInfo.params.length then
    throw s!"[{env.fnName}] perform '{ef}.{op}' arity mismatch"
  let tm := eInfo.tyParams.zip effArgs
  let paramCores := opInfo.params.map (fun p => env.lowerTy (substDumpTy dumpTyFuel tm [] p))
  let lArgs ← (args.zip paramCores).mapM (fun (a, pc) => rec.check env a pc)
  let label := effOpLabel ef (effArgs.map (encodeDumpTyKey env.cfg)) op
  let masks := env.nestLabels.filter (· == label)
  let performAnn :=
    if masks.isEmpty then AnnotatedExpr.perform label (tupleAnnExpr lArgs)
    else .letIn (tupleAnnExpr lArgs) (maskWrap masks (.perform label (.var 0)))
  if isNeverRetOp opInfo then
    let ct := env.lowerTy t
    registerEffSig label { paramTy := tupleCoreTy paramCores, retTy := .variant .empty, mode := .control }
    return ⟨.absurdVar ct performAnn, ct⟩
  else
    let retCore := env.lowerTy (substDumpTy dumpTyFuel tm [] opInfo.ret)
    registerEffSig label { paramTy := tupleCoreTy paramCores, retTy := retCore, mode := .control }
    return ⟨performAnn, retCore⟩

def lowerHandle (rec : LowerRec) (g : ValidatorGlobal) (env : LowerEnv) (handled : List String)
    (body : DumpExpr) (clauses : List DumpClause) (outEff : DumpRow DumpTy) (t : DumpTy) :
    LowerM Lowered := do
  let res ← liftPure (resolveHandle g env.fnName handled clauses)
  let ct := env.lowerTy t
  let cOutK := withAmbientLocals env.activeEff (env.lowerEff outEff)
  let tree ←
    if res.ops.any (fun op => isOpPolyOp op.opInfo) then
      lowerHandleOpPoly rec g env res handled body outEff ct cOutK
    else
      lowerHandleMono rec env res body outEff ct cOutK
  return ⟨maskWrap (callMasks env.nestLabels env.activeEff cOutK) (.subEff cOutK tree), ct⟩

def lowerResume (rec : LowerRec) (env : LowerEnv) (arg : DumpExpr) (t : DumpTy) : LowerM Lowered := do
  let cap ← match env.resume with
    | some cap => pure cap
    | none => throw s!"[{env.fnName}] resume outside handler clause"
  let larg ← rec.check env arg cap.argTy
  let k ← match findLocalVar env.locals cap.name with
    | some (i, _, _) => pure (AnnotatedExpr.var i)
    | none => throw s!"[{env.fnName}] resume continuation out of scope"
  (⟨maskedCallAnn (callMasks [] env.activeEff cap.eff) k [larg], cap.resTy⟩ : Lowered).coerceTo env t

/-- `mask<E> body`: one kernel `mask` per kernel label of the effect instance `E<args>`. -/
def lowerMask (rec : LowerRec) (env : LowerEnv) (ef : String) (body : DumpExpr) (t : DumpTy) :
    LowerM Lowered := do
  let (pay, maskedDumpEff) ← match deleteFirstDumpRow ef env.activeDumpEff with
    | some hit => pure hit
    | none => throw s!"[{env.fnName}] mask of effect '{ef}' absent from active effect row"
  let argKeys := (effArgsOfPayload pay).map (encodeDumpTyKey env.cfg)
  let opLabels := match env.cfg.effOps.find? (fun (en, _) => en == ef) with
    | some (_, ops) =>
        if ops.isEmpty then [effInstLabel ef argKeys] else ops.map (effOpLabel ef argKeys)
    | none => [effInstLabel ef argKeys]
  let maskedCoreEff ← liftPure (opLabels.foldlM (fun cur l =>
      match deleteFirst l cur with
      | some (_, rest) => .ok rest
      | none => .error s!"[{env.fnName}] mask kernel label '{l}' absent from lowered effect row"
    ) env.activeEff)
  let ct := env.lowerTy t
  let lb ← rec.check {
    env with
    activeEff := maskedCoreEff
    activeDumpEff := maskedDumpEff
    nestLabels := opLabels.foldl (fun cur l => cur.erase l) env.nestLabels
  } body ct
  return ⟨maskWrap opLabels lb, ct⟩

/-! ### Dispatcher -/

def lowerExpr : Nat → ValidatorGlobal → LowerEnv → DumpExpr → LowerM Lowered
  | 0, _, env, _ => throw s!"[{env.fnName}] lowerExpr: fuel exhausted"
  | fuel' + 1, g, env, e =>
      let rec' : LowerRec := ⟨lowerExpr fuel' g⟩
      match e with
      | .lit l => pure (lowerLit l)
      | .var x t => lowerVar env x t
      | .mutGet x t => lowerMutGet env x t
      | .mutSet x v _ => lowerMutSet rec' env x v
      | .letIn x v vt b t => lowerLet rec' env x v vt b t
      | .letMut x v vt b t => lowerLetMut rec' env x v vt b t
      | .ifElse c tb eb t => lowerIf rec' env c tb eb t
      | .lam ps b eff t => lowerLam rec' env ps b eff t
      | .app f args _ t => lowerApp rec' env f args t
      | .topFn nm ts rs t => lowerTopFn g env nm ts rs t
      | .traitCall tr mn selfTy extraTys rowArgs args _ t =>
          lowerTraitCall rec' g env tr mn selfTy extraTys rowArgs args t
      | .prim "__wasm_i32_add" none [a, b] .int => lowerIntAdd rec' env a b
      | .prim op _ args t => lowerPrim rec' env op args t
      | .recLit fs t => lowerRecLit rec' env fs t
      | .field tg lbl t => lowerField rec' env tg lbl t
      | .recUpdate base ups t => lowerRecUpdate rec' env base ups t
      | .variant ctor pay t => lowerVariant rec' env ctor pay t
      | .enumCtor en cn args t => lowerEnumCtor rec' g env en cn args t
      | .matchExpr scr arms t => lowerMatch rec' g env scr arms t
      | .perform ef op args t => lowerPerform rec' g env ef op args t
      | .handle handled body clauses outEff t => lowerHandle rec' g env handled body clauses outEff t
      | .resume arg t => lowerResume rec' env arg t
      | .mask ef body t => lowerMask rec' env ef body t
      | .tyLam qs body t => lowerTyLam rec' env qs body t
      | .tyApp poly ts t => lowerTyApp rec' env poly ts t

end Rowa.Check
