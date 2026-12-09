import Check.Lower.Monad

/-!
# Coercions, `mask` Insertion and Binder Packing (`Check/Lower/Coerce.lean`)

The construct-independent building blocks of the lowering: `coerceAnn` (the only way a lowered
term changes type, pinned as `Boundary.pureCoercion`), the `mask` wrapping of calls made under
surplus handler frames, and the encodings of multi-parameter lambdas and records over the
kernel's single-argument lambda and scoped rows.
-/

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

/-! ### Insertion of `mask` at call sites

A call is typed in the callee's effect row, and the caller's row may hold more user effect labels
than that: the label of an enclosing `let mut` cell, the labels of an enclosing handler, or the
outer kernel labels of the handler nest whose clause is being lowered. The calculus has no
weakening for a row with a variable tail, and a silent weakening of a closed row would bind a
label of the callee to the wrong kernel frame. The lowering therefore closes the difference with
`mask`: `mask<l> e` types `e` in the row without the first `l` and makes its `perform l` skip the
innermost `l` handler. The function and its arguments are bound outside the masks, since they are
evaluated in the caller's row. -/

/-- Shifts the free De Bruijn indices `≥ c` of an annotated term by `n`. -/
def AnnotatedExpr.shiftFrom (n : Nat) : Nat → AnnotatedExpr → AnnotatedExpr
  | c, .var i => .var (if i < c then i else i + n)
  | _, .unit => .unit
  | _, .lit k => .lit k
  | _, .int64Lit s => .int64Lit s
  | _, .floatLit s => .floatLit s
  | _, .boolLit b => .boolLit b
  | _, .strLit s => .strLit s
  | _, .recEmpty => .recEmpty
  | c, .add a b => .add (a.shiftFrom n c) (b.shiftFrom n c)
  | c, .ifElse a b d => .ifElse (a.shiftFrom n c) (b.shiftFrom n c) (d.shiftFrom n c)
  | c, .pair a b => .pair (a.shiftFrom n c) (b.shiftFrom n c)
  | c, .fst a => .fst (a.shiftFrom n c)
  | c, .snd a => .snd (a.shiftFrom n c)
  | c, .lam d ef b => .lam d ef (b.shiftFrom n (c + 1))
  | c, .app f a => .app (f.shiftFrom n c) (a.shiftFrom n c)
  | c, .letIn v b => .letIn (v.shiftFrom n c) (b.shiftFrom n (c + 1))
  | c, .tailBind ev v b => .tailBind ev (v.shiftFrom n c) (b.shiftFrom n (c + 1))
  | c, .tyLam b => .tyLam (b.shiftFrom n c)
  | c, .tyApp t a => .tyApp t (a.shiftFrom n c)
  | c, .rowLam b => .rowLam (b.shiftFrom n c)
  | c, .rowApp r a => .rowApp r (a.shiftFrom n c)
  | c, .recExtend l v r => .recExtend l (v.shiftFrom n c) (r.shiftFrom n c)
  | c, .recSelect r l => .recSelect (r.shiftFrom n c) l
  | c, .recRestrict r l => .recRestrict (r.shiftFrom n c) l
  | c, .inj rr l v => .inj rr l (v.shiftFrom n c)
  | c, .matchVar sc l br rest =>
      .matchVar (sc.shiftFrom n c) l (br.shiftFrom n (c + 1)) (rest.shiftFrom n (c + 1))
  | c, .absurdVar t sc => .absurdVar t (sc.shiftFrom n c)
  | c, .perform eff a => .perform eff (a.shiftFrom n c)
  | c, .handle eff t b r o => .handle eff t (b.shiftFrom n c) (r.shiftFrom n c) (o.shiftFrom n c)
  | c, .handleTail eff ec b o => .handleTail eff ec (b.shiftFrom n c) (o.shiftFrom n (c + 1))
  | c, .mask eff b => .mask eff (b.shiftFrom n c)
  | c, .subEff e₁ a => .subEff e₁ (a.shiftFrom n c)
  | c, .conv t a => .conv t (a.shiftFrom n c)

/-- Explicit labels of a row, head first, and whether its tail is a row variable. -/
def rowLabelsAndOpen : Row CoreTy → List String × Bool
  | .empty => ([], false)
  | .var _ => ([], true)
  | .extend l _ tl =>
      let (ls, isOpen) := rowLabelsAndOpen tl
      (l :: ls, isOpen)

/-- Labels to mask, innermost first, around a call to a function of effect row `callee` in the
    effect row `active`. For a user label that occurs more often in `active` than in `callee`:
    - the callee has a variable tail: every surplus occurrence is masked, as typing requires;
    - the callee is closed and does not name the label: nothing (closed-row weakening is exact);
    - the callee is closed and names the label: the occurrences that belong to the kernel frames
      of the handler nest being lowered (`nestLabels`), which the source handler does not have. -/
def callMasks (nestLabels : List String) (active callee : Row CoreTy) : List String :=
  -- Outside a handler nest, a call that the kernel accepts as it stands needs no mask.
  if nestLabels.isEmpty && checkRowSub callee active then [] else
  let (actLs, _) := rowLabelsAndOpen active
  let (calLs, calOpen) := rowLabelsAndOpen callee
  let cnt (ls : List String) (l : String) : Nat := (ls.filter (· == l)).length
  let need (l : String) : Nat :=
    if !IsUserEff l then 0
    else
      let surplus := cnt actLs l - cnt calLs l
      if calOpen then surplus
      else if cnt calLs l == 0 then 0
      else min surplus (cnt nestLabels l)
  let (masksRev, _) := actLs.foldl (fun (acc : List String × List String) l =>
      let (out, seen) := acc
      if cnt seen l < need l then (l :: out, l :: seen) else (out, l :: seen)) ([], [])
  masksRev.reverse

def maskWrap (masks : List String) (e : AnnotatedExpr) : AnnotatedExpr :=
  masks.foldr (fun l acc => .mask l acc) e

/-- `let f = fn; let a₁ = arg₁; …; mask<…> (f (a₁, …))`, or the plain call without masks. -/
def maskedCallAnn (masks : List String) (fnAnn : AnnotatedExpr) (args : List AnnotatedExpr) :
    AnnotatedExpr :=
  if masks.isEmpty then .app fnAnn (tupleAnnExpr args)
  else
    let n := args.length
    let call := AnnotatedExpr.app (.var n) (tupleAnnExpr ((List.range n).map (fun i => .var (n - 1 - i))))
    let rec bindArgs : Nat → List AnnotatedExpr → AnnotatedExpr
      | _, [] => maskWrap masks call
      | k, a :: rest => .letIn (a.shiftFrom k 0) (bindArgs (k + 1) rest)
    .letIn fnAnn (bindArgs 1 args)

/-- Pure, assumption-free kernel coercion (`Except String AnnotatedExpr` — cannot access `StateM`
    or fabricate external assumptions!). Succeeds **only** via exact equality (`coreTyEq`),
    proved Leijen scoped row permutation (`checkTyEquiv` -> `.conv`), or kernel-checked
    higher-order arrow/pair eta-expansion (`checkRowSub` -> `.letIn` + `.lam` + `.app`), where a
    wider effect row of the expected arrow is reached by `mask` around the inner call. -/
def coerceAnn : Nat → CoreTy → CoreTy → AnnotatedExpr → Except String AnnotatedExpr
  | _, actual, expected, e =>
      if coreTyEq actual expected then
        .ok e
      else if checkTyEquiv actual expected then
        .ok (.conv expected e)
      else
        coerceEta coerceFuel actual expected e
where
  coerceEta : Nat → CoreTy → CoreTy → AnnotatedExpr → Except String AnnotatedExpr
    | 0, actual, expected, _ =>
        .error s!"type mismatch: cannot coerce {repr actual} to {repr expected}"
    | fuel' + 1, actual, expected, e =>
        if coreTyEq actual expected then
          .ok e
        else if checkTyEquiv actual expected then
          .ok (.conv expected e)
        else
          match actual, expected with
          | .arrow d₁ c₁ ef₁, .arrow d₂ c₂ ef₂ => do
              let masks := callMasks [] ef₂ ef₁
              let inner := masks.foldl (fun (acc : Option (Row CoreTy)) l =>
                acc.bind (fun r => (deleteFirst l r).map Prod.snd)) (some ef₂)
              if !(match inner with | some r => checkRowSub ef₁ r | none => false) then
                .error s!"arrow effect mismatch: {repr ef₁} is not a sub-row of {repr ef₂}"
              let argCoerced ← coerceEta fuel' d₂ d₁ (.var 0)
              let rawCall := maskWrap masks (AnnotatedExpr.app (.var 1) argCoerced)
              let resCoerced ← coerceEta fuel' c₁ c₂ rawCall
              return .letIn e (.lam d₂ ef₂ resCoerced)
          | .pair a₁ b₁, .pair a₂ b₂ => do
              let ca ← coerceEta fuel' a₁ a₂ (.fst (.var 0))
              let cb ← coerceEta fuel' b₁ b₂ (.snd (.var 0))
              return .letIn e (.pair ca cb)
          | _, _ =>
              .error s!"type mismatch: cannot coerce {repr actual} to {repr expected}"

/-- Lowers `e` and coerces the result to the kernel type `expected`. -/
def LowerRec.check (r : LowerRec) (env : LowerEnv) (e : DumpExpr) (expected : CoreTy) :
    LowerM AnnotatedExpr := do
  let l ← r.infer env e
  liftPure (coerceAnn coerceFuel l.ty expected l.ann)

/-- Coerces a lowered expression to the kernel type of the annotation `t`. -/
def Lowered.coerceTo (l : Lowered) (env : LowerEnv) (t : DumpTy) : LowerM Lowered := do
  let ct := env.lowerTy t
  return { ann := ← liftPure (coerceAnn coerceFuel l.ty ct l.ann), ty := ct }

/-- Build nested `.fst`/`.snd` `.letIn` bindings unpacking a right-nested tuple at `var tupleIdx`
    into individual local parameters `ps`. -/
def unpackTupleParams : Locals → (Locals → LowerM AnnotatedExpr) → Locals → Nat → LowerM AnnotatedExpr
  | [], kBody, env, _ => kBody env
  | [p], kBody, env, tupleIdx => do
      let body ← kBody (p :: env)
      return .letIn (.var tupleIdx) body
  | p :: rest, kBody, env, tupleIdx => do
      let restTy := tupleCoreTy (rest.map (·.core))
      let inner ← unpackTupleParams rest kBody (⟨"_tl", restTy, .unit⟩ :: p :: env) 0
      return .letIn (.fst (.var tupleIdx)) (.letIn (.snd (.var (tupleIdx + 1))) inner)

/-- `λ(p₁, …, pₙ). body` over the kernel's single-argument lambda: no parameter is `λ_: Unit`,
    several are one tuple unpacked into locals. -/
def wrapLamParams (ps : Locals) (fnEff : Row CoreTy) (env0 : Locals)
    (kBody : Locals → LowerM AnnotatedExpr) : LowerM AnnotatedExpr := do
  match ps with
  | [] =>
      let b ← kBody (⟨"_unit", .unit, .unit⟩ :: env0)
      return .lam .unit fnEff b
  | [p] =>
      let b ← kBody (p :: env0)
      return .lam p.core fnEff b
  | _ =>
      let domTy := tupleCoreTy (ps.map (·.core))
      let unpacked ← unpackTupleParams ps kBody (⟨"_tup", domTy, .unit⟩ :: env0) 0
      return .lam domTy fnEff unpacked

def packSortedRecordLet : List (String × AnnotatedExpr × CoreTy) → Nat → List (String × Nat × CoreTy) → CoreTy →
    LowerM AnnotatedExpr
  | [], curDepth, boundRev, ct => do
      let sorted := boundRev.mergeSort (fun a b => decide (a.1 ≤ b.1))
      let recExpr := sorted.foldr (fun (lbl, depthAtBind, _) acc =>
          let relIdx := curDepth - 1 - depthAtBind
          AnnotatedExpr.recExtend lbl (.var relIdx) acc
        ) AnnotatedExpr.recEmpty
      let recRow := sorted.foldr (fun (lbl, _, fTy) acc =>
          Row.extend lbl fTy acc
        ) Row.empty
      liftPure (coerceAnn coerceFuel (.record recRow) ct recExpr)
  | (lbl, lfe, fTy) :: rest, curDepth, boundRev, ct => do
      let body ← packSortedRecordLet rest (curDepth + 1) ((lbl, curDepth, fTy) :: boundRev) ct
      return .letIn lfe body

def packRecUpdateLet : AnnotatedExpr → List (String × AnnotatedExpr × Nat × CoreTy) →
    Nat → Nat → Row CoreTy → CoreTy → LowerM AnnotatedExpr
  | lbase, ups, baseDepth, finalDepth, rBaseCore, ct => do
      let rStripped ← liftPure (ups.foldlM (fun curRow (lbl, _, _, _) =>
          match deleteFirst lbl curRow with
          | some (_, restRow) => .ok restRow
          | none => .error s!"recUpdate missing field '{lbl}' in lowered record row"
        ) rBaseCore)
      let baseRelIdx := finalDepth - 1 - baseDepth
      let restrictedExpr := ups.foldl (fun acc (lbl, _, _, _) =>
          AnnotatedExpr.recRestrict acc lbl
        ) (.var baseRelIdx)
      let extendedExpr := ups.foldr (fun (lbl, _, bindDepth, _) acc =>
          AnnotatedExpr.recExtend lbl (.var (finalDepth - 1 - bindDepth)) acc
        ) restrictedExpr
      let rUpdated := ups.foldr (fun (lbl, _, _, utCore) acc =>
          Row.extend lbl utCore acc
        ) rStripped
      let innerCoerced ← liftPure (coerceAnn coerceFuel (.record rUpdated) ct extendedExpr)
      let wrappedUps := ups.foldr (fun (_, lue, _, _) acc =>
          AnnotatedExpr.letIn lue acc
        ) innerCoerced
      return .letIn lbase wrappedUps

def primCoreEffect (env : LowerEnv) (op : String) (argDumps : List DumpTy) (retDump : DumpTy) :
    Row CoreTy :=
  match op, argDumps, retDump with
  | "__wasm_struct_new_ref", _, .ref hTy _ =>
      .extend (stRegionLabel env.cfg.keepStRegions hTy) .unit .empty
  | "__wasm_struct_get_ref", [.ref hTy _], _
  | "__wasm_struct_set_ref", [.ref hTy _, _], _ =>
      .extend (stRegionLabel env.cfg.keepStRegions hTy) .unit .empty
  | "__wasm_array_new_default", _, .enumTy "WasmArray" [hTy, _]
  | "__wasm_i8_array_new_default", _, .enumTy "WasmI8Array" [hTy] =>
      .extend (stRegionLabel env.cfg.keepStRegions hTy) .unit .empty
  | "__wasm_array_set", [.enumTy "WasmArray" [hTy, _], _, _], _
  | "__wasm_array_copy", [.enumTy "WasmArray" [hTy, _], _, _, _, _], _
  | "__wasm_i8_array_set", [.enumTy "WasmI8Array" [hTy], _, _], _
  | "__wasm_i8_array_copy", [.enumTy "WasmI8Array" [hTy], _, _, _, _], _ =>
      .extend (stRegionLabel env.cfg.keepStRegions hTy) .unit .empty
  | "__rt_task_spawn", [.enumTy "AsyncScope" [hTy], _], _ =>
      .extend (scopeRegionLabel env.cfg.keepScopeRegions hTy) .unit .empty
  | "__rt_task_await", [.enumTy "Task" [hTy, _]], _
  | "__rt_task_cancel", [.enumTy "Task" [hTy, _]], _
  | "__rt_task_race_index", [.enumTy "Task" [hTy, _], _], _ =>
      .extend (scopeRegionLabel env.cfg.keepScopeRegions hTy) .unit .empty
  | "__rt_run_st", _, _
  | "__rt_run_st_array", _, _ | "__rt_run_st_i8_array", _, _
  | "__rt_async_scope", _, _ =>
      env.activeEff
  | "__rt_fiber_spawn_bg", _, _
  | "__cm_stream_new", _, _ | "__cm_stream_read_bytes", _, _ | "__cm_stream_write_bytes", _, _
  | "__cm_stream_read_one", _, _ | "__cm_stream_write_one", _, _
  | "__cm_stream_drop_readable", _, _ | "__cm_stream_drop_writable", _, _
  | "__cm_future_new", _, _ | "__cm_future_read", _, _ | "__cm_future_write", _, _
  | "__cm_future_drop_readable", _, _ | "__cm_future_drop_writable", _, _ =>
      if checkRowSub (.extend "Async" .unit .empty) env.activeEff then
        .extend "Async" .unit .empty
      else
        env.activeEff
  | _, _, _ => .empty

end Rowa.Check
