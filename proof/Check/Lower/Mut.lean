import Check.Lower.Coerce

/-!
# Mutable Cells (`Check/Lower/Mut.lean`)

`let mut`, reads and writes of a mutable cell, lowered to a kernel state handler.
-/

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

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
row lacks the label) is rejected by the kernel checker: there is no fallback assumption. -/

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

/-- Ambient lexical `let mut` and `Region(...)` capability labels of an effect row. A `handle`
    is not a closure boundary, so its body and clauses may touch enclosing mutable cells and
    enclosing `runSt` / `asyncScope` regions directly: these labels of the ambient row are carried
    into the handler's outer row. -/
def ambientLocalLabels : Row CoreTy → List String
  | .extend l _ tl =>
      if hasLocalPrefix l || hasRegionPrefix l then l :: ambientLocalLabels tl
      else ambientLocalLabels tl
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
    collected; the kernel check then rejects the scope. -/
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
          clauses.foldl (fun a cl => go cl.body a) (go body (rowLocalIds pre outEff acc))
      | .resume arg _ => go arg acc
      | .mask _ body _ | .tyLam _ body _ | .tyApp body _ _ => go body acc

/-- Distinct capture ids `id` of the labels `Local(x)$id` that occur in the dumped scope `body`. -/
def localMutLabelIds (x : String) (body : DumpExpr) : List String :=
  exprLocalIds s!"Local({x})$" scanFuel body []

def findMutCell (env : LowerEnv) (x : String) : LowerM MutCellCap :=
  match env.muts.find? (fun m => m.name == x) with
  | some m => pure m
  | none => throw s!"[{env.fnName}] unbound mutable variable '{x}'"

def lowerMutGet (env : LowerEnv) (x : String) (t : DumpTy) : LowerM Lowered := do
  let m ← findMutCell env x
  let read := AnnotatedExpr.perform m.effLabel (.inj (.extend "set" m.cellTy .empty) "get" .unit)
  (⟨read, m.cellTy⟩ : Lowered).coerceTo env t

def lowerMutSet (rec : LowerRec) (env : LowerEnv) (x : String) (v : DumpExpr) : LowerM Lowered := do
  let m ← findMutCell env x
  let lv ← rec.check env v m.cellTy
  let req := AnnotatedExpr.conv (mutCellParamTy m.cellTy) (.inj (.extend "get" .unit .empty) "set" lv)
  return ⟨.letIn (.perform m.effLabel req) .unit, .unit⟩

/-- `let mut x = v; b`: the scope `b` under a state handler for the cell's label, applied to the
    initial value. -/
def lowerLetMut (rec : LowerRec) (env : LowerEnv) (x : String) (v : DumpExpr) (vt : DumpTy)
    (b : DumpExpr) (t : DumpTy) : LowerM Lowered := do
  let cvt := env.lowerTy vt
  let ct := env.lowerTy t
  let lv ← rec.check env v cvt
  let label ← match localMutLabelIds x b with
    | [] => do
        let did ← freshDirectMutId
        pure s!"Local({x})$direct_{did}"
    | [id] => pure s!"Local({x})${id}"
    | _ => throw s!"[{env.fnName}] 'let mut {x}' scope names several capture labels"
  let ε := env.activeEff
  registerEffSig label { paramTy := mutCellParamTy cvt, retTy := cvt, mode := .control }
  let scope : LowerEnv := {
    env with
    locals := ⟨s!"$mutInit{env.locals.length}", cvt, vt⟩ :: env.locals
    muts := { name := x, cellTy := cvt, effLabel := label } :: env.muts
    activeEff := .extend label .unit ε
    cfg := { env.cfg with keepLocals := label :: env.cfg.keepLocals }
  }
  let lb ← rec.check scope b (scope.lowerTy t)
  let handled := AnnotatedExpr.handle label (.arrow cvt ct ε) (.conv ct lb)
    (mutCellRetClause cvt ct ε) (mutCellOpClause cvt ct ε)
  return ⟨.letIn lv (.app handled (.var 0)), ct⟩

end Rowa.Check
