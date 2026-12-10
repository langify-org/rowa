import Check.Lower.Coerce
import Check.Decl

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

/-!
# Decision-Tree Lowering of `match` (`Check/Lower/Match.lean`)

Lowering of `match` into kernel `matchVar` / `absurdVar` / `ifElse`.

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
    (normMatchPats patNormFuel r.pats [] r.binds).map (fun (ps, bs) => { r with pats := ps, binds := bs }))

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

def variantRowOfCtorSpecs (tail : Row CoreTy) : List (String × Locals) → Row CoreTy
  | [] => tail
  | (c, fs) :: rest =>
      .extend c (tupleCoreTy (fs.map (·.core))) (variantRowOfCtorSpecs tail rest)

/-- `matchVar` chain over constructors in row order. The variant value under test is the
    innermost local (`var 0`) of `locs`. On a closed row (`tail = .empty`) the chain ends in
    `absurdVar` on the empty variant. On an open row the residual value is not inspected and
    `onOpenTail` supplies the default branch. -/
def lowerCtorChain (resTy : CoreTy) (tail : Row CoreTy)
    (onCtor : String → Locals → Locals → LowerM AnnotatedExpr)
    (onOpenTail : Locals → LowerM AnnotatedExpr) :
    List (String × Locals) → Locals → LowerM AnnotatedExpr
  | [], locs =>
      match tail with
      | .empty => return .absurdVar resTy (.var 0)
      | _ => onOpenTail locs
  | (c, fields) :: rest, locs => do
      let payTy := tupleCoreTy (fields.map (·.core))
      let br ← unpackTupleParams fields (fun locs' => onCtor c fields locs') (⟨"$pay", payTy, .unit⟩ :: locs) 0
      let restTree ← lowerCtorChain resTy tail onCtor onOpenTail rest
        (⟨"$var", .variant (variantRowOfCtorSpecs tail rest), .unit⟩ :: locs)
      return .matchVar (.var 0) c br restTree

def bindMatchVars : List (String × String) → Locals →
    (Locals → LowerM AnnotatedExpr) → LowerM AnnotatedExpr
  | [], locs, k => k locs
  | (x, o) :: bs, locs, k =>
      match findLocalVar locs o with
      | some (idx, ct, dt) => do
          let b ← bindMatchVars bs (⟨x, ct, dt⟩ :: locs) k
          return .letIn (.var idx) b
      | none => throw s!"match occurrence '{o}' is not in scope"

def bindRecordFieldOccs (o : String) : List (String × String × CoreTy × DumpTy) →
    Locals →
    (Locals → LowerM AnnotatedExpr) → LowerM AnnotatedExpr
  | [], locs, k => k locs
  | (lbl, occ, ct, dt) :: fs, locs, k =>
      match findLocalVar locs o with
      | some (idx, _, _) => do
          let b ← bindRecordFieldOccs o fs (⟨occ, ct, dt⟩ :: locs) k
          return .letIn (.recSelect (.var idx) lbl) b
      | none => throw s!"match occurrence '{o}' is not in scope"

/-- Constructor specs of a structural variant row in row order, with its tail (`.empty` or a row variable). -/
def variantCtorSpecs (base : Nat) (dumpCases : List (String × DumpTy)) :
    Nat → Row CoreTy → List (String × Locals) × Row CoreTy
  | _, .empty => ([], .empty)
  | _, .var rv => ([], .var rv)
  | i, .extend l pt tl =>
      let dt := match dumpCases.find? (fun (l', _) => l' == l) with
        | some (_, d) => d
        | none => .unit
      let (rest, tail) := variantCtorSpecs base dumpCases (i + 1) tl
      ((l, [⟨s!"$f{base}_{i}_0", pt, dt⟩]) :: rest, tail)

/-- Rows that do not inspect occurrence `o`: the default rows for an open variant's residual. -/
def defaultRowsAt (o : String) (rows : List MatchRow) : List MatchRow :=
  rows.filter (fun r => (splitPatAt o r.pats).isNone)

def compileMatchRows
    (lowerSub : LowerEnv → DumpExpr → CoreTy → LowerM AnnotatedExpr)
    (g : ValidatorGlobal) (resTy : CoreTy) :
    Nat → LowerEnv → List MatchRow → LowerM AnnotatedExpr
  | 0, env, _ => throw s!"[{env.fnName}] match lowering: fuel exhausted"
  | fuel + 1, env, rows0 => do
      let rows := normMatchRows rows0
      match rows with
      | [] => throw s!"[{env.fnName}] match is not exhaustive: an uncovered case has no kernel term"
      | r :: restRows =>
          match r.pats with
          | [] =>
              let callJoin := fun (locs : Locals) => do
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
                  let restThunkBody ← compileMatchRows lowerSub g resTy fuel
                    (env.bind ⟨"$unit", .unit, .unit⟩) restRows
                  let kName := s!"$k{env.locals.length}"
                  let kTy := CoreTy.arrow .unit resTy env.activeEff
                  let inner ← bindMatchVars r.binds (⟨kName, kTy, .unit⟩ :: env.locals) (fun locs' => do
                    let lg ← lowerSub { env with locals := locs' } ge .bool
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
                  let onCtor := fun (c : String) (fields : Locals)
                      (locs' : Locals) => do
                    let rows' ← liftPure (specializeCtorRows o c (fields.map (·.name)) rows)
                    compileMatchRows lowerSub g resTy fuel { env with locals := locs' } rows'
                  let onOpenTail := fun (locs' : Locals) =>
                    compileMatchRows lowerSub g resTy fuel { env with locals := locs' } (defaultRowsAt o rows)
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
                          let fd := substDumpTy dumpTyFuel tm [] f
                          (⟨s!"$f{base}_{ci}_{fi}", env.lowerTy fd, fd⟩ : LocalBind))))
                      let nominalCore := env.lowerTy (.enumTy en tyArgs)
                      if !coreTyEq nominalCore oCt then
                        throw s!"[{env.fnName}] enum occurrence type does not match its declaration instance"
                      let variantCore := CoreTy.variant (variantRowOfCtorSpecs .empty specs)
                      let elimRef ← allocVerifiedVar env (.nominalElim en (.arrow nominalCore variantCore .empty))
                      let chain ← lowerCtorChain resTy .empty onCtor onOpenTail specs
                        (⟨"$var", variantCore, .unit⟩ :: env.locals)
                      return .letIn (.app elimRef (.var oIdx)) chain
                  | .variant _ _ _ _ => do
                      let dumpCases := match oDt with
                        | .variant row => canonDumpRowFields row
                        | _ => []
                      let (specs, tail) ← match oCt with
                        | .variant row => pure (variantCtorSpecs base dumpCases 0 row)
                        | _ => throw s!"[{env.fnName}] variant pattern on non-variant occurrence"
                      let chain ← lowerCtorChain resTy tail onCtor onOpenTail specs
                        (⟨"$var", oCt, .unit⟩ :: env.locals)
                      return .letIn (.var oIdx) chain
                  | .lit (.bool _) => do
                      let rowsT ← liftPure (specializeBoolRows o true rows)
                      let rowsF ← liftPure (specializeBoolRows o false rows)
                      let treeT ← compileMatchRows lowerSub g resTy fuel env rowsT
                      let treeF ← compileMatchRows lowerSub g resTy fuel env rowsF
                      return .ifElse (.var oIdx) treeT treeF
                  | .lit .unit => do
                      let rowsEq ← liftPure (specializeLitRows o .unit true rows)
                      compileMatchRows lowerSub g resTy fuel env rowsEq
                  | .lit l => do
                      let eqOp := match l with
                        | .int _ => "__wasm_i32_eq"
                        | .int64 _ => "__wasm_i64_eq"
                        | .float _ => "__wasm_f64_eq"
                        | .str _ => "__rt_str_eq"
                        | .bool _ | .unit => "__wasm_i32_eq"
                      let cond ← lowerSub env (.prim eqOp none [.var o oDt, .lit l] .bool) .bool
                      let rowsEq ← liftPure (specializeLitRows o l true rows)
                      let rowsNe ← liftPure (specializeLitRows o l false rows)
                      let treeEq ← compileMatchRows lowerSub g resTy fuel env rowsEq
                      let treeNe ← compileMatchRows lowerSub g resTy fuel env rowsNe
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
                        compileMatchRows lowerSub g resTy fuel { env with locals := locs' } rows')
                  | _ => throw s!"[{env.fnName}] match lowering met an unnormalized pattern"

/-- Binds one join-point lambda per `match` arm, innermost last. -/
def bindArmJoins :
    List (String × CoreTy × (Locals → LowerM AnnotatedExpr)) →
    Locals →
    (Locals → LowerM AnnotatedExpr) → LowerM AnnotatedExpr
  | [], locs, k => k locs
  | (jn, jTy, mkLam) :: rest, locs, k => do
      let lam ← mkLam locs
      let b ← bindArmJoins rest (⟨jn, jTy, .unit⟩ :: locs) k
      return .letIn lam b

end Rowa.Check
