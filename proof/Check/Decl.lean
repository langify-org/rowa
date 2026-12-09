import Check.DumpTy

/-!
# Declaration-Table Resolution (`Check/Decl.lean`)

The single place where a `DumpExpr` node is resolved against the declaration tables of a
`DumpProgram`: lookup, arity agreement and instantiation of the declared signature. Both the
`DumpTy` validator (`Check/Validate.lean`) and the kernel lowering (`Check/Lower/*.lean`) call
these resolvers, so the two traversals cannot disagree on what a declaration says.

A resolver never looks at the types of argument expressions. Comparing them with the resolved
signature is the validator's job; turning the resolved signature into kernel types is the
lowering's job.
-/

namespace Rowa.Check

open Rowa.Bridge

structure ValidatorGlobal where
  enums   : List DumpEnumInfo
  effects : List DumpEffectInfo
  traits  : List DumpTraitInfo := []
  impls   : List DumpImplInfo := []
  fns     : List DumpFnDecl

/-! ### Top-level functions, nominal enums and trait methods -/

/-- Declared arrow type of the top-level function `nm` at type arguments `ts` and row arguments `rs`. -/
def instTopFn (g : ValidatorGlobal) (fnName nm : String) (ts : List DumpTy)
    (rs : List (DumpRow DumpTy)) : Except String DumpTy := do
  let decl ← match g.fns.find? (fun f => f.name == nm) with
    | some d => .ok d
    | none => .error s!"[{fnName}] unknown topFn '{nm}'"
  if ts.length != decl.tyVars.length || rs.length != decl.rowVars.length then
    .error s!"[{fnName}] topFn '{nm}' quantifier arity mismatch"
  let tm := decl.tyVars.zip ts
  let rm := decl.rowVars.zip rs
  return .arrow
    (decl.params.map (fun (_, pt) => substDumpTy dumpTyFuel tm rm pt))
    (substDumpTy dumpTyFuel tm rm decl.ret)
    (substDumpRow dumpTyFuel tm rm decl.eff)

/-- Type arguments of the enum instance `t` and the declared field types of its constructor `cn`
    at those arguments. `nFields` is the number of fields the use site supplies. -/
def instEnumCtor (g : ValidatorGlobal) (fnName en cn : String) (t : DumpTy) (nFields : Nat) :
    Except String (List DumpTy × List DumpTy) := do
  let tyArgs ← match t with
    | .enumTy nm as =>
        if nm == en then .ok as else .error s!"[{fnName}] enumCtor '{en}' vs '{nm}'"
    | _ => .error s!"[{fnName}] enumCtor expects enum type"
  let eInfo ← match g.enums.find? (fun e => e.name == en) with
    | some i => .ok i
    | none => .error s!"[{fnName}] unknown enum '{en}'"
  let cInfo ← match eInfo.ctors.find? (fun c => c.name == cn) with
    | some c => .ok c
    | none => .error s!"[{fnName}] unknown constructor '{en}.{cn}'"
  if tyArgs.length != eInfo.tyVars.length || nFields != cInfo.fields.length then
    .error s!"[{fnName}] enumCtor '{en}.{cn}' arity mismatch"
  let tm := eInfo.tyVars.zip tyArgs
  return (tyArgs, cInfo.fields.map (substDumpTy dumpTyFuel tm []))

/-- Signature of one trait method at explicit type and row arguments. -/
structure TraitMethodInst where
  params : List DumpTy
  ret    : DumpTy
  eff    : DumpRow DumpTy

def instTraitMethod (g : ValidatorGlobal) (fnName tr mn : String) (selfTy : DumpTy)
    (extraTys : List DumpTy) (rowArgs : List (DumpRow DumpTy)) (nArgs : Nat) :
    Except String TraitMethodInst := do
  let trInfo ← match g.traits.find? (fun ti => ti.name == tr) with
    | some ti => .ok ti
    | none => .error s!"[{fnName}] unknown trait '{tr}' in traitCall"
  let mInfo ← match trInfo.methods.find? (fun mi => mi.name == mn) with
    | some mi => .ok mi
    | none => .error s!"[{fnName}] unknown method '{tr}.{mn}' in traitCall"
  if extraTys.length != mInfo.extraTyVars.length || rowArgs.length != mInfo.rowVars.length ||
     nArgs != mInfo.params.length then
    .error s!"[{fnName}] traitCall '{tr}.{mn}' quantifier or argument arity mismatch"
  let tm := (mInfo.selfTyVar, selfTy) :: (mInfo.extraTyVars.zip extraTys)
  let rm := mInfo.rowVars.zip rowArgs
  return {
    params := mInfo.params.map (substDumpTy dumpTyFuel tm rm)
    ret := substDumpTy dumpTyFuel tm rm mInfo.ret
    eff := substDumpRow dumpTyFuel tm rm mInfo.eff
  }

/-! ### Effects, operations and handlers -/

def findEffect (g : ValidatorGlobal) (fnName ef : String) : Except String DumpEffectInfo :=
  match g.effects.find? (fun e => e.name == ef) with
  | some i => .ok i
  | none => .error s!"[{fnName}] unknown effect '{ef}'"

def findEffectOp (g : ValidatorGlobal) (fnName ef op : String) :
    Except String (DumpEffectInfo × DumpEffectOp) := do
  let eInfo ← findEffect g fnName ef
  match eInfo.ops.find? (fun o => o.name == op) with
  | some o => .ok (eInfo, o)
  | none => .error s!"[{fnName}] unknown operation '{ef}.{op}'"

/-- Type arguments of an effect instance, read from the payload its label carries in an effect
    row: `$args<..>` for a parameterized effect, anything else for an unparameterized one. -/
def effArgsOfPayload : DumpTy → List DumpTy
  | .enumTy "$args" as => as
  | _ => []

/-- An operation `op<a>(..) -> a` whose result variable occurs in no parameter can never be
    resumed with a value; it is treated as returning the empty variant. -/
def isNeverRetOp (opInfo : DumpEffectOp) : Bool :=
  match opInfo.tyVars, opInfo.ret with
  | [v], .var r =>
      v == r && !(opInfo.params.foldl (fun acc pt => collectTyVarsInTy tyWalkFuel pt acc) []).contains v
  | _, _ => false

/-- An operation whose clause must be quantified: it has row parameters, or type parameters that
    a `resume` can observe. -/
def isOpPolyOp (opInfo : DumpEffectOp) : Bool :=
  !opInfo.rowVars.isEmpty || (!opInfo.tyVars.isEmpty && !isNeverRetOp opInfo)

/-- One operation of a handled effect instance together with the clause that handles it. -/
structure HandledOp where
  effName  : String
  /-- Type parameters of the effect bound to the type arguments of the handled instance. -/
  effTm    : List (Int × DumpTy)
  effArgs  : List DumpTy
  opInfo   : DumpEffectOp
  clause   : DumpClause

/-- A `handle` node resolved against the effect declarations. -/
structure HandleResolution where
  /-- Handled effect instances in `handled` order, each with the payload of its row label. -/
  payloads : List (String × DumpTy)
  /-- Every operation of every handled instance, effects in `handled` order and operations in
      declaration order. -/
  ops      : List HandledOp

/-- Effect row of the handled body: the handled instances on top of the handler's outer row. -/
def HandleResolution.innerEff (r : HandleResolution) (outEff : DumpRow DumpTy) : DumpRow DumpTy :=
  r.payloads.foldr (fun (en, pay) acc => DumpRow.extend en pay acc) outEff

/-- Resolves the clauses of a `handle` against the declarations of its handled effects.

    Every operation must have a clause whose parameter count and binder counts match the
    declaration, and whose parameter and result types are the declared ones with the operation's
    own type and row parameters replaced by the clause's rigid binders. The type arguments of
    each handled effect instance are inferred from those clause types. -/
def resolveHandle (g : ValidatorGlobal) (fnName : String) (handled : List String)
    (clauses : List DumpClause) : Except String HandleResolution := do
  if clauses.isEmpty then
    .error s!"[{fnName}] handle must have at least one clause"
  if clauses.any (fun cl => !handled.contains cl.eff) then
    .error s!"[{fnName}] handler clause references effect outside handled list"
  let perEff ← handled.mapM (fun en => do
      let eInfo ← match g.effects.find? (fun e => e.name == en) with
        | some i => .ok i
        | none => .error s!"[{fnName}] handle references unknown effect '{en}'"
      let opClauses ← eInfo.ops.mapM (fun op =>
          match clauses.find? (fun cl => cl.eff == en && cl.op == op.name) with
          | some cl => .ok (op, cl)
          | none => .error s!"[{fnName}] handler for '{en}' missing clause '{op.name}'"
        )
      let effClauses := clauses.filter (fun cl => cl.eff == en)
      let effTm ← effClauses.foldlM (fun curEffTm cl => do
          let opInfo ← match eInfo.ops.find? (fun o => o.name == cl.op) with
            | some o => .ok o
            | none => .error s!"[{fnName}] handler for '{en}' has unknown operation '{cl.op}'"
          if cl.params.length != opInfo.params.length then
            .error s!"[{fnName}] handler clause '{en}.{cl.op}' arity mismatch"
          if cl.tyVars.length != opInfo.tyVars.length || cl.rowVars.length != opInfo.rowVars.length then
            .error s!"[{fnName}] handler clause '{en}.{cl.op}' quantifier arity mismatch"
          let opRigidTm := opInfo.tyVars.zip (cl.tyVars.map DumpTy.var)
          let opRigidRm := opInfo.rowVars.zip (cl.rowVars.map DumpRow.var)
          let (tmOut, _) ← unifySchemeTys dumpTyFuel eInfo.tyParams []
            (opInfo.params ++ [opInfo.ret]) (cl.params.map Prod.snd ++ [cl.ret])
            (curEffTm ++ opRigidTm, opRigidRm)
          return tmOut.filter (fun (k, _) => eInfo.tyParams.contains k)
        ) ([] : List (Int × DumpTy))
      let effArgs := eInfo.tyParams.map (fun tv =>
          match effTm.find? (fun (k, _) => k == tv) with
          | some (_, bTy) => bTy
          | none => .unit
        )
      let payload : DumpTy := if eInfo.tyParams.isEmpty then .unit else .enumTy "$args" effArgs
      let ops := opClauses.map (fun (op, cl) =>
          ({ effName := en, effTm := eInfo.tyParams.zip effArgs, effArgs := effArgs,
             opInfo := op, clause := cl } : HandledOp))
      return ((en, payload), ops)
    )
  return { payloads := perEff.map Prod.fst, ops := perEff.flatMap Prod.snd }

end Rowa.Check
