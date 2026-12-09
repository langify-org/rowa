import Check.Validate
import Check.Spawn
import Check.Lower.Expr

/-!
# Certification Pipeline (`Check/Pipeline.lean`)

The only module where the unproved validator and lowering meet the proved kernel checker:

    validateFn  ->  lowerDumpFn  ->  kernelAccept

`kernelAccept` is the gate. `certifyDumpFnCert_sound` states that whatever the two unproved
stages produced, an accepted function carries a term that satisfies `HasType`.
-/

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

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

/-- Lowers the body of a validated function (including all `match` arms, `let mut` cells, and
    monomorphic or operation-polymorphic `handle` clauses) into `AnnotatedExpr` under the closed
    5-constructor `VerifiedAssumption` interface algebra (zero gap constructors).
    Nothing here is trusted: `kernelAccept` judges the outcome. -/
def lowerDumpFn (g : ValidatorGlobal) (v : ValidatedFn g) : Except String LoweredFn := do
  let decl := v.decl
  let tvs0 := decl.params.foldl (fun a (_, pt) => collectTyVarsInTy tyWalkFuel pt a) decl.tyVars
  let tvs1 := collectTyVarsInTy tyWalkFuel decl.ret (collectTyVarsInRow tyWalkFuel decl.eff tvs0)
  let rvs0 := decl.params.foldl (fun a (_, pt) => collectRowVarsInTy tyWalkFuel pt a) decl.rowVars
  let rvs1 := collectRowVarsInTy tyWalkFuel decl.ret (collectRowVarsInRow tyWalkFuel decl.eff rvs0)
  let (allTvs, allRvs) := collectExprVars lowerFuel decl.body tvs1 rvs1
  let rootBinders := allTvs.map TyBinder.tyVar
  let lcfg : LowerConfig := {
    tyBinders := rootBinders
    keyTyBinders := rootBinders
    rowVars := allRvs
    effOps := g.effects.map (fun ei => (ei.name, ei.ops.map (fun o => o.name)))
  }
  let params : Locals :=
    decl.params.reverse.map (fun (nm, pt) => ⟨nm, lowerDumpTyFull tyWalkFuel lcfg pt, pt⟩)
  let cRet := lowerDumpTyFull tyWalkFuel lcfg decl.ret
  let cEff := lowerEffRowFull tyWalkFuel lcfg decl.eff
  let initEnv : LowerEnv := {
    fnName := decl.name
    cfg := lcfg
    locals := params
    muts := []
    activeEff := cEff
    activeDumpEff := decl.eff
  }
  let rec' : LowerRec := ⟨lowerExpr lowerFuel g⟩
  let (resExcept, st) := (rec'.check initEnv decl.body cRet).run {}
  let ann ← resExcept
  return {
    params := params.map (·.core)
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
  ((validateFn g decl).bind (lowerDumpFn g)).bind (kernelAccept decl.name)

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
  checkDeclIds g
  checkProgramSpawnSafety g
  let mut report : CertReport := {}
  for decl in prog.fns do
    let assumptions ← certifyDumpFn g decl
    report := report.record assumptions
  return report

end Rowa.Check
