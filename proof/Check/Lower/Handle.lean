import Check.Lower.Coerce
import Check.Decl

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

/-!
# Monomorphic Handlers (`Check/Lower/Handle.lean`)

Lowering of `handle` into nested kernel `handle`.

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

/-- Kernel label, signature and clause builder of one monomorphic operation of a handled effect
    instance. The label's signature is registered from the declaration, not from the clause. -/
def monoHandleOpSpec (rec : LowerRec) (env : LowerEnv) (ct : CoreTy) (outEff : DumpRow DumpTy)
    (op : HandledOp) : LowerM HandleOpSpec := do
  let pDumps := op.opInfo.params.map (substDumpTy dumpTyFuel op.effTm [])
  let pCores := pDumps.map env.lowerTy
  let paramTy := tupleCoreTy pCores
  let retTy :=
    if isNeverRetOp op.opInfo then CoreTy.variant .empty
    else env.lowerTy (substDumpTy dumpTyFuel op.effTm [] op.opInfo.ret)
  let argKeys := op.effArgs.map (fun a => encodeCoreTyKey tyKeyFuel (env.lowerTy a))
  let label := effOpLabel op.effName argKeys op.opInfo.name
  registerEffSig label { paramTy := paramTy, retTy := retTy, mode := .control }
  let params : Locals :=
    (op.clause.params.zip (pCores.zip pDumps)).map (fun ((nm, _), (pc, pd)) => ⟨nm, pc, pd⟩)
  let resumeName := s!"$resume{env.locals.length}"
  let mkClause := fun (outer : List String) (ε : Row CoreTy) => do
    let kTy := CoreTy.arrow retTy ct ε
    let clBody ← unpackTupleParams params (fun locs' =>
      rec.check {
        env with
        locals := locs'
        activeEff := ε
        activeDumpEff := outEff
        resume := some { name := resumeName, argTy := retTy, resTy := ct, eff := ε }
        nestLabels := outer
      } op.clause.body ct
    ) (⟨resumeName, kTy, .unit⟩ :: ⟨"$hp", paramTy, .unit⟩ :: env.locals) 1
    return AnnotatedExpr.lam paramTy ε (.lam kTy ε (.conv ct clBody))
  return { label := label, mkClause := mkClause }

/-- A handler all of whose operations are monomorphic: one kernel `handle` per operation around
    the body, typed in the outer row `cOutK`. -/
def lowerHandleMono (rec : LowerRec) (env : LowerEnv) (res : HandleResolution) (body : DumpExpr)
    (outEff : DumpRow DumpTy) (ct : CoreTy) (cOutK : Row CoreTy) : LowerM AnnotatedExpr := do
  let specs ← res.ops.mapM (monoHandleOpSpec rec env ct outEff)
  lowerHandleNest ct (fun ε => do
    let b ← rec.check
      { env with activeEff := ε, activeDumpEff := res.innerEff outEff, nestLabels := [] } body ct
    return .conv ct b) specs [] cOutK

end Rowa.Check
