import Rowa.Infer
import Rowa.Wasm
import Std.Data.HashMap

namespace Rowa

open Rowa.Wasm

/-! ## Type Closing & Canonical Row Layout -/

mutual
partial def closeTy : Ty → Ty
  | .int        => .int
  | .bool       => .bool
  | .str        => .str
  | .bytes      => .bytes
  | .unit       => .unit
  | .extern tag => .extern tag
  | .array elem => .array (closeTy elem)
  | .refTy inn  => .refTy (closeTy inn)
  | .enumTy n as => .enumTy n (as.map closeTy)
  | .var _      => .unit
  | .arrow ps ret eff => .arrow (ps.map closeTy) (closeTy ret) (closeRow eff)
  | .record r   => .record (closeRow r)
  | .variant r  => .variant (closeRow r)

partial def closeRow : Row → Row
  | .empty         => .empty
  | .var _         => .empty
  | .extend l t tl => .extend l (closeTy t) (closeRow tl)
end

mutual
partial def substAndCloseTExpr (tm : Std.HashMap Nat Ty) (rm : Std.HashMap Nat Row) : TExpr → TExpr
  | .litInt n        => .litInt n
  | .litBool b       => .litBool b
  | .litStr s        => .litStr s
  | .litUnit         => .litUnit
  | .localVar x t    => .localVar x (closeTy (substVarsTy tm rm t))
  | .sccFnRef f t    => .sccFnRef f (closeTy (substVarsTy tm rm t))
  | .topFnRef f ts rs t =>
    .topFnRef f
      (ts.map fun x => closeTy (substVarsTy tm rm x))
      (rs.map fun r => closeRow (substVarsRow tm rm r))
      (closeTy (substVarsTy tm rm t))
  | .builtin b args t =>
    .builtin b (args.map (substAndCloseTExpr tm rm)) (closeTy (substVarsTy tm rm t))
  | .unaryNeg e      => .unaryNeg (substAndCloseTExpr tm rm e)
  | .unaryNot e      => .unaryNot (substAndCloseTExpr tm rm e)
  | .binOp op l r t  =>
    .binOp op (substAndCloseTExpr tm rm l) (substAndCloseTExpr tm rm r) (closeTy (substVarsTy tm rm t))
  | .letIn x v vt b t =>
    .letIn x (substAndCloseTExpr tm rm v) (closeTy (substVarsTy tm rm vt))
      (substAndCloseTExpr tm rm b) (closeTy (substVarsTy tm rm t))
  | .ifThenElse c tb eb t =>
    .ifThenElse (substAndCloseTExpr tm rm c) (substAndCloseTExpr tm rm tb)
      (substAndCloseTExpr tm rm eb) (closeTy (substVarsTy tm rm t))
  | .lam ps b eff t =>
    .lam
      (ps.map fun (p, pt) => (p, closeTy (substVarsTy tm rm pt)))
      (substAndCloseTExpr tm rm b)
      (closeRow (substVarsRow tm rm eff))
      (closeTy (substVarsTy tm rm t))
  | .app f args eff t =>
    .app (substAndCloseTExpr tm rm f) (args.map (substAndCloseTExpr tm rm))
      (closeRow (substVarsRow tm rm eff)) (closeTy (substVarsTy tm rm t))
  | .arrLit es et t =>
    .arrLit (es.map (substAndCloseTExpr tm rm))
      (closeTy (substVarsTy tm rm et))
      (closeTy (substVarsTy tm rm t))
  | .arrIndex tgt idx t =>
    .arrIndex (substAndCloseTExpr tm rm tgt) (substAndCloseTExpr tm rm idx) (closeTy (substVarsTy tm rm t))
  | .recLit fs t =>
    .recLit (fs.map fun (k, e) => (k, substAndCloseTExpr tm rm e)) (closeTy (substVarsTy tm rm t))
  | .recUpdate base fs t =>
    .recUpdate (substAndCloseTExpr tm rm base)
      (fs.map fun (k, e) => (k, substAndCloseTExpr tm rm e))
      (closeTy (substVarsTy tm rm t))
  | .field tgt lbl t =>
    .field (substAndCloseTExpr tm rm tgt) lbl (closeTy (substVarsTy tm rm t))
  | .tag ctor p t =>
    .tag ctor (substAndCloseTExpr tm rm p) (closeTy (substVarsTy tm rm t))
  | .matchExpr scr arms t =>
    let arms' := arms.map fun (pat, body) =>
      let pat' := match pat with
        | .tag c bv pt    => TPattern.tag c bv (closeTy (substVarsTy tm rm pt))
        | .wildcard bv st => TPattern.wildcard bv (closeTy (substVarsTy tm rm st))
      (pat', substAndCloseTExpr tm rm body)
    .matchExpr (substAndCloseTExpr tm rm scr) arms' (closeTy (substVarsTy tm rm t))
  | .enumCtor en ctor args t =>
    .enumCtor en ctor (args.map (substAndCloseTExpr tm rm)) (closeTy (substVarsTy tm rm t))
  | .enumMatch en scr arms t =>
    let arms' := arms.map fun (pat, body) =>
      let pat' := match pat with
        | .ctor c bs      => TEnumPattern.ctor c (bs.map fun (bv, bt) => (bv, closeTy (substVarsTy tm rm bt)))
        | .wildcard bv st => TEnumPattern.wildcard bv (closeTy (substVarsTy tm rm st))
      (pat', substAndCloseTExpr tm rm body)
    .enumMatch en (substAndCloseTExpr tm rm scr) arms' (closeTy (substVarsTy tm rm t))
  | .perform eff op args t =>
    .perform eff op (args.map (substAndCloseTExpr tm rm)) (closeTy (substVarsTy tm rm t))
  | .handleWith effs body cs outEff t =>
    let cs' := cs.map (substAndCloseClause tm rm)
    .handleWith effs (substAndCloseTExpr tm rm body) cs'
      (closeRow (substVarsRow tm rm outEff)) (closeTy (substVarsTy tm rm t))
  | .resume arg t =>
    .resume (substAndCloseTExpr tm rm arg) (closeTy (substVarsTy tm rm t))

partial def substAndCloseClause (tm : Std.HashMap Nat Ty) (rm : Std.HashMap Nat Row)
    : THandlerClause → THandlerClause
  | .mk en on ps ort b =>
    .mk en on
      (ps.map fun (p, pt) => (p, closeTy (substVarsTy tm rm pt)))
      (closeTy (substVarsTy tm rm ort))
      (substAndCloseTExpr tm rm b)
end

partial def canonRowFields (r : Row) : List (String × Ty) := Id.run do
  let (raw, _) := flattenRow r
  let mut dedup : List (String × Ty) := []
  for (lbl, t) in raw do
    if !dedup.any (fun (k, _) => k == lbl) then
      dedup := dedup ++ [(lbl, t)]
  return dedup.mergeSort fun a b => a.1 < b.1

def canonEffNames (r : Row) : List String :=
  (canonRowFields r).map Prod.fst

private def withIdx {α : Type} (xs : List α) : List (Nat × α) :=
  let rec go (i : Nat) : List α → List (Nat × α)
    | []      => []
    | x :: tl => (i, x) :: go (i + 1) tl
  go 0 xs

mutual
partial def tyKey : Ty → String
  | .int         => "i"
  | .bool        => "b"
  | .str         => "s"
  | .bytes       => "bs"
  | .unit        => "u"
  | .extern tag  => s!"ext<{tag}>"
  | .array elem  => s!"arr<{tyKey elem}>"
  | .refTy inn   => s!"ref<{tyKey inn}>"
  | .enumTy n as => s!"enum:{n}<" ++ String.intercalate "," (as.map tyKey) ++ ">"
  | .var id      => s!"?{id}"
  | .arrow ps ret eff =>
    let pStr := String.intercalate "," (ps.map tyKey)
    let eStr := String.intercalate "," (canonEffNames eff)
    s!"fn({pStr})->{tyKey ret}/[{eStr}]"
  | .record r =>
    let fs := (canonRowFields r).map fun (k, t) => s!"{k}:{tyKey t}"
    "rec{" ++ String.intercalate "," fs ++ "}"
  | .variant r =>
    let cs := (canonRowFields r).map fun (k, t) => s!"{k}:{tyKey t}"
    "var[" ++ String.intercalate "|" cs ++ "]"
end

def rowKey (r : Row) : String :=
  let fs := (canonRowFields r).map fun (k, t) => s!"{k}:{tyKey t}"
  "{" ++ String.intercalate "," fs ++ "}"

/-! ## Codegen State & Type Registration

Type index layout in Section 1:
- `typeIdx = 0`: standalone `(array (mut i8))` (`byteArrTypeIdx = 0`, used for both `String` and `Bytes`)
- `typeIdx = 1 .. H`: standalone `func` signatures for host `extern effect` imports
- `typeIdx = H+1 ..`: ONE `TypeGroup.recGroup` holding all structs, variants, recursive enums, typed arrays, closures, and internal/exported `func` signatures!
-/

def byteArrTypeIdx : Nat := 0

structure VariantLayout where
  baseTypeIdx : Nat
  cases       : List (String × Ty × Nat)
  deriving Inhabited

structure EnumLayout where
  baseTypeIdx : Nat
  ctors       : List (String × List Ty × Nat) -- `(ctorName, fieldTys, subStructIdx)`
  deriving Inhabited

structure ClosureLayout where
  closBaseIdx : Nat
  codeSigIdx  : Nat
  deriving Inhabited

structure EvOpLayout where
  opName       : String
  isPolyParams : List Bool
  isPolyRet    : Bool
  closLayout   : ClosureLayout
  deriving Inhabited

structure EvStructLayout where
  structTypeIdx : Nat
  ops           : List EvOpLayout
  deriving Inhabited

structure PendingMonoFn where
  funcIdx   : Nat
  decl      : TFnDecl
  tyArgs    : List Ty
  rowArgs   : List Row
  paramTys  : List Ty
  retTy     : Ty
  effNames  : List String
  deriving Inhabited

structure CGState where
  prog             : TProgram
  preSingleTypes   : List SubTypeDef := [.arrayStorage (.packedI8, true)] -- index 0 = `$ByteArr`
  recDefs          : Array SubTypeDef := #[]
  nextTypeIdx      : Nat := 1
  -- Pure Wasm runtime function indices (set after counting host `extern effect` imports)
  rtBaseFuncIdx    : Nat := 0
  rtConcatIdx      : Nat := 0
  rtEqIdx          : Nat := 1
  rtSliceIdx       : Nat := 2
  rtFromByteIdx    : Nat := 3
  rtIntToStrIdx    : Nat := 4
  nextFuncIdx      : Nat := 9
  -- Passive UTF-8 data segments for string literals
  dataSegments     : List ByteArray := []
  strDataMap       : Std.HashMap String (Nat × Nat) := {} -- `str -> (segIdx, byteLen)`
  tags             : List Nat := []
  exports          : List ExportEntry := []
  declaredFuncs    : List Nat := []
  compiledFuncs    : Std.HashMap Nat FuncBody := {}
  -- Type caches
  hostSigCache     : Std.HashMap String Nat := {}
  funcSigCache     : Std.HashMap String Nat := {}
  arrCache         : Std.HashMap String Nat := {}
  refCache         : Std.HashMap String Nat := {}
  recCache         : Std.HashMap String (Nat × List (String × Ty)) := {}
  varCache         : Std.HashMap String VariantLayout := {}
  enumBaseCache    : Std.HashMap String Nat := {}
  enumFullCache    : Std.HashMap String EnumLayout := {}
  closCache        : Std.HashMap String ClosureLayout := {}
  evCache          : Std.HashMap String EvStructLayout := {}
  -- Monomorphization cache & worklist
  monoCache        : Std.HashMap String Nat := {}
  worklist         : List PendingMonoFn := []

abbrev CGM (α : Type) := StateT CGState (Except String) α

/-- Add a standalone pre-recGroup `func` type (MUST only be called during upfront host import setup!). -/
private def addPreSingleType (stDef : SubTypeDef) : CGM Nat := do
  let s ← get
  if !s.recDefs.isEmpty then
    throw "codegen internal error: addPreSingleType called after recGroup started"
  let idx := s.nextTypeIdx
  modify fun st => { st with
    preSingleTypes := st.preSingleTypes ++ [stDef]
    nextTypeIdx    := idx + 1
  }
  return idx

/-- Add a type definition inside the unified `rec` group (supports forward & mutual recursion!). -/
private def addRecDef (stDef : SubTypeDef) : CGM Nat := do
  let s ← get
  let idx := s.nextTypeIdx
  modify fun st => { st with
    recDefs     := st.recDefs.push stDef
    nextTypeIdx := idx + 1
  }
  return idx

/-- Reserve a slot inside `recDefs` and fill it later (used for mutually recursive `enum`s & closures!). -/
private def reserveRecSlot : CGM (Nat × Nat) := do
  let s ← get
  let typeIdx := s.nextTypeIdx
  let slotPos := s.recDefs.size
  modify fun st => { st with
    recDefs     := st.recDefs.push (.structFinal [])
    nextTypeIdx := typeIdx + 1
  }
  return (typeIdx, slotPos)

private def fillRecSlot (slotPos : Nat) (stDef : SubTypeDef) : CGM Unit := do
  modify fun st => { st with recDefs := st.recDefs.set! slotPos stDef }

private def valTypeKey : ValType → String
  | .i32            => "i32"
  | .externref      => "ext"
  | .anyref         => "any"
  | .i31ref         => "i31"
  | .refNull idx    => s!"rn{idx}"
  | .refNonNull idx => s!"r{idx}"

private def internHostFuncSig (params : List ValType) (results : List ValType) : CGM Nat := do
  let key := "host:(" ++ String.intercalate "," (params.map valTypeKey) ++ ")->(" ++
             String.intercalate "," (results.map valTypeKey) ++ ")"
  let s ← get
  match s.hostSigCache.get? key with
  | some idx => return idx
  | none =>
    let idx ← addPreSingleType (.func params results)
    modify fun st => { st with hostSigCache := st.hostSigCache.insert key idx }
    return idx

private def internFuncSig (params : List ValType) (results : List ValType) : CGM Nat := do
  let key := "(" ++ String.intercalate "," (params.map valTypeKey) ++ ")->(" ++
             String.intercalate "," (results.map valTypeKey) ++ ")"
  let s ← get
  match s.funcSigCache.get? key with
  | some idx => return idx
  | none =>
    let idx ← addRecDef (.func params results)
    modify fun st => { st with funcSigCache := st.funcSigCache.insert key idx }
    return idx

private def internStringData (str : String) : CGM (Option Nat × Nat) := do
  let utf8 := str.toUTF8
  if utf8.size == 0 then
    return (none, 0)
  let s ← get
  match s.strDataMap.get? str with
  | some (segIdx, len) => return (some segIdx, len)
  | none =>
    let segIdx := s.dataSegments.length
    modify fun st => { st with
      dataSegments := st.dataSegments ++ [utf8]
      strDataMap   := st.strDataMap.insert str (segIdx, utf8.size)
    }
    return (some segIdx, utf8.size)

private def declareRefFunc (fIdx : Nat) : CGM Unit := do
  modify fun st =>
    if st.declaredFuncs.contains fIdx then st
    else { st with declaredFuncs := st.declaredFuncs ++ [fIdx] }

private def allocFuncIdx : CGM Nat := do
  let s ← get
  let idx := s.nextFuncIdx
  modify fun st => { st with nextFuncIdx := idx + 1 }
  return idx

private def allocTag (paramVt : ValType) : CGM Nat := do
  let sigIdx ← internFuncSig [paramVt] []
  let s ← get
  let tagIdx := s.tags.length
  modify fun st => { st with tags := st.tags ++ [sigIdx] }
  return tagIdx

mutual
partial def getArrayLayout (elemTy : Ty) : CGM Nat := do
  let closedElem := closeTy elemTy
  let key := tyKey (.array closedElem)
  let s ← get
  match s.arrCache.get? key with
  | some idx => return idx
  | none =>
    -- Reserve slot BEFORE `toValType` so recursive `Array<Expr>` inside `enum Expr` never loops!
    let (arrIdx, slotPos) ← reserveRecSlot
    modify fun st => { st with arrCache := st.arrCache.insert key arrIdx }
    let elemVt ← toValType closedElem
    fillRecSlot slotPos (.arrayStorage (.val elemVt, true))
    return arrIdx

partial def getRefLayout (innerTy : Ty) : CGM Nat := do
  let closedInner := closeTy innerTy
  let key := tyKey (.refTy closedInner)
  let s ← get
  match s.refCache.get? key with
  | some idx => return idx
  | none =>
    let (refIdx, slotPos) ← reserveRecSlot
    modify fun st => { st with refCache := st.refCache.insert key refIdx }
    let innerVt ← toValType closedInner
    fillRecSlot slotPos (.structFinal [(innerVt, true)])
    return refIdx

partial def getRecordLayout (r : Row) : CGM (Nat × List (String × Ty)) := do
  let fields := canonRowFields r
  let key := tyKey (.record r)
  let s ← get
  match s.recCache.get? key with
  | some info => return info
  | none =>
    let (structIdx, slotPos) ← reserveRecSlot
    let info := (structIdx, fields)
    modify fun st => { st with recCache := st.recCache.insert key info }
    let mut wasmFields : List (ValType × Bool) := []
    for (_, ft) in fields do
      wasmFields := wasmFields ++ [(← toValType ft, false)]
    fillRecSlot slotPos (.structFinal wasmFields)
    return info

partial def getVariantLayout (r : Row) : CGM VariantLayout := do
  let cases := canonRowFields r
  let key := tyKey (.variant r)
  let s ← get
  match s.varCache.get? key with
  | some layout => return layout
  | none =>
    let baseIdx ← addRecDef (.structOpen [] [(.i32, false)])
    let mut caseLayouts : List (String × Ty × Nat) := []
    for (ctor, pTy) in cases do
      let pVt ← toValType pTy
      let subIdx ← addRecDef (.structSubFinal [baseIdx] [(.i32, false), (pVt, false)])
      caseLayouts := caseLayouts ++ [(ctor, pTy, subIdx)]
    let layout : VariantLayout := { baseTypeIdx := baseIdx, cases := caseLayouts }
    modify fun st => { st with varCache := st.varCache.insert key layout }
    return layout

partial def getEnumBaseIdx (enumName : String) (tyArgs : List Ty) : CGM Nat := do
  let closedArgs := tyArgs.map closeTy
  let key := tyKey (.enumTy enumName closedArgs)
  let s ← get
  match s.enumBaseCache.get? key with
  | some bIdx => return bIdx
  | none =>
    let lay ← getEnumLayout enumName closedArgs
    return lay.baseTypeIdx

partial def getEnumLayout (enumName : String) (tyArgs : List Ty) : CGM EnumLayout := do
  let closedArgs := tyArgs.map closeTy
  let key := tyKey (.enumTy enumName closedArgs)
  let s ← get
  match s.enumFullCache.get? key with
  | some lay => return lay
  | none =>
    let eInfo ← match s.prog.enums.find? (fun e => e.name == enumName) with
      | some info => pure info
      | none      => throw s!"codegen error: unknown enum '{enumName}'"
    -- 1. Register `baseIdx` in `enumBaseCache` FIRST to break cycles in recursive / mutually recursive enums!
    let baseIdx ← match s.enumBaseCache.get? key with
      | some bIdx => pure bIdx
      | none =>
        let bIdx ← addRecDef (.structOpen [] [(.i32, false)])
        modify fun st => { st with enumBaseCache := st.enumBaseCache.insert key bIdx }
        pure bIdx
    -- 2. Substitute enum type parameters and allocate constructor sub-structs
    let mut tm : Std.HashMap Nat Ty := {}
    for (tv, ta) in eInfo.tyVars.zip closedArgs do
      tm := tm.insert tv ta
    let mut ctorLayouts : List (String × List Ty × Nat) := []
    for (cName, rawFields) in eInfo.ctors do
      let instFields := rawFields.map fun ft => closeTy (substVarsTy tm {} ft)
      let (subIdx, subSlot) ← reserveRecSlot
      ctorLayouts := ctorLayouts ++ [(cName, instFields, subIdx)]
      let mut wasmFields : List (ValType × Bool) := [(.i32, false)]
      for ft in instFields do
        wasmFields := wasmFields ++ [(← toValType ft, false)]
      fillRecSlot subSlot (.structSubFinal [baseIdx] wasmFields)
    let layout : EnumLayout := { baseTypeIdx := baseIdx, ctors := ctorLayouts }
    modify fun st => { st with enumFullCache := st.enumFullCache.insert key layout }
    return layout

partial def getClosureLayout (params : List Ty) (ret : Ty) (eff : Row) : CGM ClosureLayout := do
  let key := tyKey (.arrow params ret eff)
  let s ← get
  match s.closCache.get? key with
  | some layout => return layout
  | none =>
    let (closBaseIdx, closSlot) ← reserveRecSlot
    let (codeSigIdx, codeSlot)  ← reserveRecSlot
    let layout : ClosureLayout := { closBaseIdx, codeSigIdx }
    modify fun st => { st with closCache := st.closCache.insert key layout }
    let effNames := canonEffNames eff
    let mut evVts : List ValType := []
    for en in effNames do
      let evLay ← getEvStructLayout en
      evVts := evVts ++ [.refNull evLay.structTypeIdx]
    let paramVts ← params.mapM toValType
    let retVt ← toValType ret
    fillRecSlot closSlot (.structOpen [] [(.refNonNull codeSigIdx, false)])
    fillRecSlot codeSlot (.func (.refNull closBaseIdx :: (evVts ++ paramVts)) [retVt])
    return layout

partial def getEvStructLayout (effName : String) : CGM EvStructLayout := do
  let s ← get
  match s.evCache.get? effName with
  | some layout => return layout
  | none =>
    let effInfo ← match s.prog.effects.find? (fun e => e.name == effName) with
      | some info => pure info
      | none      => throw s!"codegen error: unknown effect '{effName}'"
    let mut opLayouts : List EvOpLayout := []
    let mut structFields : List (ValType × Bool) := []
    for op in effInfo.ops do
      let normParam (t : Ty) : Ty :=
        match t with
        | .var id => if op.tyVars.contains id then .var id else closeTy t
        | other   => closeTy other
      let normPs := op.paramTys.map normParam
      let normR  := normParam op.retTy
      let isPolyPs := normPs.map fun t => match t with | .var _ => true | _ => false
      let isPolyR  := match normR with | .var _ => true | _ => false
      let closLay ← getClosureLayout normPs normR .empty
      opLayouts := opLayouts ++ [{
        opName       := op.name
        isPolyParams := isPolyPs
        isPolyRet    := isPolyR
        closLayout   := closLay
      }]
      structFields := structFields ++ [(.refNull closLay.closBaseIdx, false)]
    let structIdx ← addRecDef (.structFinal structFields)
    let layout : EvStructLayout := { structTypeIdx := structIdx, ops := opLayouts }
    modify fun st => { st with evCache := st.evCache.insert effName layout }
    return layout

partial def toValType : Ty → CGM ValType
  | .int         => return .i32
  | .bool        => return .i32
  | .unit        => return .i32
  | .str         => return .refNull byteArrTypeIdx
  | .bytes       => return .refNull byteArrTypeIdx
  | .extern _    => return .externref
  | .array elem  => do
    let idx ← getArrayLayout elem
    return .refNull idx
  | .refTy inn   => do
    let idx ← getRefLayout inn
    return .refNull idx
  | .enumTy n as => do
    let bIdx ← getEnumBaseIdx n as
    return .refNull bIdx
  | .var _       => return .anyref
  | .record r    => do
    let (idx, _) ← getRecordLayout r
    return .refNull idx
  | .variant r   => do
    let lay ← getVariantLayout r
    return .refNull lay.baseTypeIdx
  | .arrow ps ret eff => do
    let lay ← getClosureLayout ps ret eff
    return .refNull lay.closBaseIdx
end

/-- Convert an FFI-safe `Ty` to `ValType` without allocating inside `recDefs` (for upfront host import sigs!). -/
private def ffiValType : Ty → Except String ValType
  | .int | .bool | .unit => .ok .i32
  | .str | .bytes        => .ok (.refNull byteArrTypeIdx)
  | .extern _            => .ok .externref
  | other                => .error s!"codegen error: non-FFI type {ppTy other}"

/-! ## Boxing / Unboxing for Polymorphic Effect Operations (`anyref`) -/

private def boxToAnyRef (actualTy : Ty) : CGM ByteArray := do
  match actualTy with
  | .int | .bool | .unit => return Instr.refI31
  | .extern _            => return Instr.anyConvertExtern
  | _                    => return ByteArray.empty -- all WasmGC refs (including `$ByteArr`!) subtype `anyref`!

private def unboxFromAnyRef (targetTy : Ty) : CGM ByteArray := do
  match targetTy with
  | .int | .bool | .unit => return Instr.refCastI31 ++ Instr.i31GetS
  | .extern _            => return Instr.externConvertAny
  | .var _               => return ByteArray.empty
  | _ =>
    let vt ← toValType targetTy
    match vt with
    | .refNull idx    => return Instr.refCastNull idx
    | .refNonNull idx => return Instr.refCastNonNull idx
    | _               => return ByteArray.empty

/-! ## Monomorphization Queue -/

private def ensureMonoFn (fnName : String) (tyArgs : List Ty) (rowArgs : List Row) : CGM (Nat × List String) := do
  let key := fnName ++ "<" ++ String.intercalate "," (tyArgs.map tyKey ++ rowArgs.map rowKey) ++ ">"
  let s ← get
  let decl ← match s.prog.fns.find? (fun f => f.name == fnName) with
    | some d => pure d
    | none   => throw s!"codegen error: unknown function '{fnName}'"
  let mut tm : Std.HashMap Nat Ty := {}
  for (tv, ta) in decl.tyVars.zip tyArgs do
    tm := tm.insert tv (closeTy ta)
  let mut rm : Std.HashMap Nat Row := {}
  for (rv, ra) in decl.rowVars.zip rowArgs do
    rm := rm.insert rv (closeRow ra)
  let paramTys := decl.params.map fun (_, pt) => closeTy (substVarsTy tm rm pt)
  let retTy := closeTy (substVarsTy tm rm decl.retTy)
  let effRow := closeRow (substVarsRow tm rm decl.effRow)
  let effNames := canonEffNames effRow
  match s.monoCache.get? key with
  | some fIdx => return (fIdx, effNames)
  | none =>
    let fIdx ← allocFuncIdx
    let pending : PendingMonoFn := {
      funcIdx  := fIdx
      decl     := decl
      tyArgs   := tyArgs.map closeTy
      rowArgs  := rowArgs.map closeRow
      paramTys := paramTys
      retTy    := retTy
      effNames := effNames
    }
    modify fun st => { st with
      monoCache := st.monoCache.insert key fIdx
      worklist  := st.worklist ++ [pending]
    }
    return (fIdx, effNames)

/-! ## Free Variable Analysis & Abort Analysis -/

mutual
partial def collectFreeLocals (bound : List String) (e : TExpr) (acc : List (String × Ty))
    : List (String × Ty) :=
  let addVar (x : String) (t : Ty) (a : List (String × Ty)) :=
    if bound.contains x || a.any (fun (k, _) => k == x) then a else a ++ [(x, t)]
  match e with
  | .litInt _ | .litBool _ | .litStr _ | .litUnit | .sccFnRef _ _ | .topFnRef _ _ _ _ => acc
  | .localVar x t => addVar x t acc
  | .builtin _ args _ => args.foldl (fun a x => collectFreeLocals bound x a) acc
  | .unaryNeg x | .unaryNot x | .field x _ _ | .tag _ x _ | .resume x _ =>
    collectFreeLocals bound x acc
  | .binOp _ l r _ | .arrIndex l r _ =>
    collectFreeLocals bound r (collectFreeLocals bound l acc)
  | .letIn x v _ b _ =>
    let acc1 := collectFreeLocals bound v acc
    collectFreeLocals (x :: bound) b acc1
  | .ifThenElse c tb eb _ =>
    collectFreeLocals bound eb (collectFreeLocals bound tb (collectFreeLocals bound c acc))
  | .lam ps b _ _ =>
    collectFreeLocals (ps.map Prod.fst ++ bound) b acc
  | .app f args _ _ =>
    args.foldl (fun a x => collectFreeLocals bound x a) (collectFreeLocals bound f acc)
  | .arrLit es _ _ | .enumCtor _ _ es _ | .perform _ _ es _ =>
    es.foldl (fun a x => collectFreeLocals bound x a) acc
  | .recLit fs _ =>
    fs.foldl (fun a (_, x) => collectFreeLocals bound x a) acc
  | .recUpdate base fs _ =>
    fs.foldl (fun a (_, x) => collectFreeLocals bound x a) (collectFreeLocals bound base acc)
  | .matchExpr scr arms _ =>
    let acc1 := collectFreeLocals bound scr acc
    arms.foldl (fun a (pat, body) =>
      let bVars := match pat with
        | .tag _ (some v) _    => v :: bound
        | .wildcard (some v) _ => v :: bound
        | _                    => bound
      collectFreeLocals bVars body a) acc1
  | .enumMatch _ scr arms _ =>
    let acc1 := collectFreeLocals bound scr acc
    arms.foldl (fun a (pat, body) =>
      let bVars := match pat with
        | .ctor _ bs           => bs.filterMap Prod.fst ++ bound
        | .wildcard (some v) _ => v :: bound
        | .wildcard none _     => bound
      collectFreeLocals bVars body a) acc1
  | .handleWith _ body cs _ _ =>
    let acc1 := collectFreeLocals bound body acc
    cs.foldl (fun a (.mk _ _ ps _ b) =>
      collectFreeLocals (ps.map Prod.fst ++ bound) b a) acc1
end

partial def clauseCanAbort : TExpr → Bool
  | .resume _ _           => false
  | .letIn _ _ _ b _      => clauseCanAbort b
  | .ifThenElse _ tb eb _ => clauseCanAbort tb || clauseCanAbort eb
  | .matchExpr _ arms _   => arms.any (fun (_, b) => clauseCanAbort b)
  | .enumMatch _ _ arms _ => arms.any (fun (_, b) => clauseCanAbort b)
  | _                     => true

/-! ## Function Body Compiler -/

structure HandlerTarget where
  isPolyRet   : Bool
  abortTagIdx : Option Nat
  deriving Inhabited

structure FnCG where
  numParams   : Nat
  extraLocals : List ValType := []
  localMap    : Std.HashMap String Nat := {}
  evMap       : Std.HashMap String Nat := {}
  handlerTgt  : Option HandlerTarget := none

abbrev FnCGM (α : Type) := StateT FnCG CGM α

private def allocTempLocal (vt : ValType) : FnCGM Nat := do
  let st ← get
  let idx := st.numParams + st.extraLocals.length
  modify fun s => { s with extraLocals := s.extraLocals ++ [vt] }
  return idx

private def withLocalBindings (bindings : List (String × Nat)) (act : FnCGM α) : FnCGM α := do
  let oldMap := (← get).localMap
  let newMap := bindings.foldl (fun m (k, v) => m.insert k v) oldMap
  modify fun s => { s with localMap := newMap }
  let res ← act
  modify fun s => { s with localMap := oldMap }
  return res

private def withLocalBinding (name : String) (localIdx : Nat) (act : FnCGM α) : FnCGM α :=
  withLocalBindings [(name, localIdx)] act

private def withEvBindings (bindings : List (String × Nat)) (act : FnCGM α) : FnCGM α := do
  let oldEv := (← get).evMap
  let newEv := bindings.foldl (fun m (en, idx) => m.insert en idx) oldEv
  modify fun s => { s with evMap := newEv }
  let res ← act
  modify fun s => { s with evMap := oldEv }
  return res

private def emitPushEvArgs (effNames : List String) : FnCGM ByteArray := do
  let st ← get
  let mut code := ByteArray.empty
  for en in effNames do
    match st.evMap.get? en with
    | some lIdx => code := code ++ Instr.localGet lIdx
    | none      => throw s!"codegen internal error: missing active evidence for effect '{en}'"
  return code

mutual
partial def emitLambdaClosure
    (params : List (String × Ty)) (body : TExpr) (eff : Row) (arrowTy : Ty) : FnCGM ByteArray := do
  let paramTys := params.map Prod.snd
  let retTy := body.ty
  let effNames := canonEffNames eff
  let closLay ← liftM (getClosureLayout paramTys retTy eff)

  let parentSt ← get
  let rawFree := collectFreeLocals (params.map Prod.fst) body []
  let captures := rawFree.filter fun (vName, _) => parentSt.localMap.contains vName

  let mut capFieldTypes : List (ValType × Bool) := [(.refNonNull closLay.codeSigIdx, false)]
  for (_, capTy) in captures do
    capFieldTypes := capFieldTypes ++ [(← liftM (toValType capTy), false)]
  let closSubIdx ← liftM (addRecDef (.structSubFinal [closLay.closBaseIdx] capFieldTypes))

  let lamFuncIdx ← liftM allocFuncIdx
  liftM (declareRefFunc lamFuncIdx)

  let mut initLocals : Std.HashMap String Nat := {}
  let mut initEv : Std.HashMap String Nat := {}
  for (i, en) in withIdx effNames do
    initEv := initEv.insert en (1 + i)
  let paramBase := 1 + effNames.length
  for (j, (pName, _)) in withIdx params do
    initLocals := initLocals.insert pName (paramBase + j)

  let totalParams := 1 + effNames.length + params.length
  let buildLamBody : FnCGM ByteArray := do
    let mut unpackCode := ByteArray.empty
    if !captures.isEmpty then
      let typedEnvLocal ← allocTempLocal (.refNull closSubIdx)
      unpackCode := unpackCode ++ Instr.localGet 0 ++ Instr.refCastNull closSubIdx ++ Instr.localSet typedEnvLocal
      for (ci, (capName, capTy)) in withIdx captures do
        let capVt ← liftM (toValType capTy)
        let capLocal ← allocTempLocal capVt
        unpackCode := unpackCode ++
          Instr.localGet typedEnvLocal ++
          Instr.structGet closSubIdx (ci + 1) ++
          Instr.localSet capLocal
        modify fun s => { s with localMap := s.localMap.insert capName capLocal }
    let bodyCode ← emitExprAt true body
    return unpackCode ++ bodyCode

  let (lamCode, lamFnSt) ← liftM (buildLamBody.run {
    numParams := totalParams
    localMap  := initLocals
    evMap     := initEv
  })
  modifyThe CGState fun st => { st with
    compiledFuncs := st.compiledFuncs.insert lamFuncIdx {
      typeIdx := closLay.codeSigIdx
      locals  := lamFnSt.extraLocals
      code    := lamCode
    }
  }

  let _ := arrowTy
  let mut allocCode := Instr.refFunc lamFuncIdx
  for (capName, _) in captures do
    let lIdx := parentSt.localMap.get? capName |>.get!
    allocCode := allocCode ++ Instr.localGet lIdx
  allocCode := allocCode ++ Instr.structNew closSubIdx
  return allocCode

partial def emitTopFnAsClosure
    (fnName : String) (tyArgs : List Ty) (rowArgs : List Row) (arrowTy : Ty) : FnCGM ByteArray := do
  match arrowTy with
  | .arrow ps ret eff =>
    let paramPairs ← (withIdx ps).mapM fun (i, pt) => pure (s!"_p{i}", pt)
    let argRefs := paramPairs.map fun (pn, pt) => TExpr.localVar pn pt
    let wrapperBody := TExpr.app (.topFnRef fnName tyArgs rowArgs arrowTy) argRefs eff ret
    emitLambdaClosure paramPairs wrapperBody eff arrowTy
  | _ => throw s!"codegen error: expected arrow type for function value '{fnName}'"

partial def emitHandlerClauseBody (e : TExpr) : FnCGM ByteArray := do
  let tgt := (← get).handlerTgt.get!
  match e with
  | .resume arg _ =>
    let argCode ← emitExpr arg
    let boxCode ← if tgt.isPolyRet then liftM (boxToAnyRef arg.ty) else pure ByteArray.empty
    return argCode ++ boxCode
  | .letIn x val valTy body _ =>
    let valVt ← liftM (toValType valTy)
    let xLocal ← allocTempLocal valVt
    let valCode ← emitExpr val
    let bodyCode ← withLocalBinding x xLocal (emitHandlerClauseBody body)
    return valCode ++ Instr.localSet xLocal ++ bodyCode
  | .ifThenElse _ _ _ _ | .matchExpr _ _ _ | .enumMatch _ _ _ _ =>
    emitHandlerClauseReturning e
  | abortExpr =>
    match tgt.abortTagIdx with
    | some tagIdx =>
      let abCode ← emitExpr abortExpr
      return abCode ++ Instr.throwTag tagIdx
    | none =>
      throw "codegen internal error: aborting branch without abort tag"

partial def emitHandlerClauseReturning (e : TExpr) : FnCGM ByteArray := do
  let tgt := (← get).handlerTgt.get!
  match e with
  | .resume arg _ =>
    let argCode ← emitExpr arg
    let boxCode ← if tgt.isPolyRet then liftM (boxToAnyRef arg.ty) else pure ByteArray.empty
    return argCode ++ boxCode ++ Instr.ret
  | .letIn x val valTy body _ =>
    let valVt ← liftM (toValType valTy)
    let xLocal ← allocTempLocal valVt
    let valCode ← emitExpr val
    let bodyCode ← withLocalBinding x xLocal (emitHandlerClauseReturning body)
    return valCode ++ Instr.localSet xLocal ++ bodyCode
  | .ifThenElse cond tb eb _ =>
    let condCode ← emitExpr cond
    let tbCode ← emitHandlerClauseReturning tb
    let ebCode ← emitHandlerClauseReturning eb
    return condCode ++ Instr.ifElse .empty tbCode (some ebCode) ++ Instr.unreachable
  | .matchExpr scr arms _ =>
    emitMatchGen scr arms none emitHandlerClauseReturning
  | .enumMatch en scr arms _ =>
    emitEnumMatchGen en scr arms none emitHandlerClauseReturning
  | abortExpr =>
    match tgt.abortTagIdx with
    | some tagIdx =>
      let abCode ← emitExpr abortExpr
      return abCode ++ Instr.throwTag tagIdx
    | none =>
      throw "codegen internal error: aborting branch without abort tag"

partial def emitMatchGen
    (scr : TExpr) (arms : List (TPattern × TExpr))
    (resVtOpt : Option ValType)
    (compileArm : TExpr → FnCGM ByteArray) : FnCGM ByteArray := do
  let varLay ← match scr.ty with
    | .variant r => liftM (getVariantLayout r)
    | other      => throw s!"codegen error: match scrutinee must be variant, got {ppTy other}"
  let scrLocal ← allocTempLocal (.refNull varLay.baseTypeIdx)
  let tagLocal ← allocTempLocal .i32
  let scrCode ← emitExpr scr
  let setupCode :=
    scrCode ++ Instr.localTee scrLocal ++
    Instr.structGet varLay.baseTypeIdx 0 ++ Instr.localSet tagLocal

  let bt : BlockType := match resVtOpt with
    | some vt => .val vt
    | none    => .empty

  let rec buildArms : List (TPattern × TExpr) → FnCGM ByteArray
    | [] => return Instr.unreachable
    | [(pat, body)] => do
      match pat with
      | .wildcard bindOpt _ =>
        match bindOpt with
        | some v =>
          let vLocal ← allocTempLocal (.refNull varLay.baseTypeIdx)
          let bCode ← withLocalBinding v vLocal (compileArm body)
          return Instr.localGet scrLocal ++ Instr.localSet vLocal ++ bCode
        | none => compileArm body
      | .tag ctor bindOpt pTy =>
        let (_, _, subIdx) ← match varLay.cases.find? (fun (c, _, _) => c == ctor) with
          | some info => pure info
          | none      => throw s!"codegen error: unknown variant tag '{ctor}'"
        match bindOpt with
        | some v =>
          let pVt ← liftM (toValType pTy)
          let vLocal ← allocTempLocal pVt
          let bCode ← withLocalBinding v vLocal (compileArm body)
          return Instr.localGet scrLocal ++ Instr.refCastNonNull subIdx ++
                 Instr.structGet subIdx 1 ++ Instr.localSet vLocal ++ bCode
        | none => compileArm body
    | (pat, body) :: rest => do
      match pat with
      | .wildcard bindOpt _ =>
        match bindOpt with
        | some v =>
          let vLocal ← allocTempLocal (.refNull varLay.baseTypeIdx)
          let bCode ← withLocalBinding v vLocal (compileArm body)
          return Instr.localGet scrLocal ++ Instr.localSet vLocal ++ bCode
        | none => compileArm body
      | .tag ctor bindOpt pTy =>
        let ctorIdx ← match varLay.cases.findIdx? (fun (c, _, _) => c == ctor) with
          | some i => pure i
          | none   => throw s!"codegen error: unknown variant tag '{ctor}'"
        let (_, _, subIdx) := varLay.cases[ctorIdx]!
        let thenCode ← match bindOpt with
          | some v =>
            let pVt ← liftM (toValType pTy)
            let vLocal ← allocTempLocal pVt
            let bCode ← withLocalBinding v vLocal (compileArm body)
            pure (Instr.localGet scrLocal ++ Instr.refCastNonNull subIdx ++
                  Instr.structGet subIdx 1 ++ Instr.localSet vLocal ++ bCode)
          | none => compileArm body
        let elseCode ← buildArms rest
        let cond := Instr.localGet tagLocal ++ Instr.i32Const (Int.ofNat ctorIdx) ++ Instr.i32Eq
        return cond ++ Instr.ifElse bt thenCode (some elseCode)

  let armsCode ← buildArms arms
  let tailUnreach := if resVtOpt.isNone then Instr.unreachable else ByteArray.empty
  return setupCode ++ armsCode ++ tailUnreach

partial def emitEnumMatchGen
    (enumName : String) (scr : TExpr) (arms : List (TEnumPattern × TExpr))
    (resVtOpt : Option ValType)
    (compileArm : TExpr → FnCGM ByteArray) : FnCGM ByteArray := do
  let tyArgs ← match scr.ty with
    | .enumTy _ as => pure as
    | other        => throw s!"codegen error: enum match scrutinee must be enum, got {ppTy other}"
  let enumLay ← liftM (getEnumLayout enumName tyArgs)
  let scrLocal ← allocTempLocal (.refNull enumLay.baseTypeIdx)
  let tagLocal ← allocTempLocal .i32
  let scrCode ← emitExpr scr
  let setupCode :=
    scrCode ++ Instr.localTee scrLocal ++
    Instr.structGet enumLay.baseTypeIdx 0 ++ Instr.localSet tagLocal

  let bt : BlockType := match resVtOpt with
    | some vt => .val vt
    | none    => .empty

  let unpackEnumArm (subIdx : Nat) (binds : List (Option String × Ty)) (body : TExpr) : FnCGM ByteArray := do
    if binds.all (fun (bv, _) => bv.isNone) then
      compileArm body
    else
      let castedLocal ← allocTempLocal (.refNull subIdx)
      let mut unpack := Instr.localGet scrLocal ++ Instr.refCastNull subIdx ++ Instr.localSet castedLocal
      let mut locPairs : List (String × Nat) := []
      for (fi, (bvOpt, fTy)) in withIdx binds do
        if let some vName := bvOpt then
          let fVt ← liftM (toValType fTy)
          let fl ← allocTempLocal fVt
          unpack := unpack ++ Instr.localGet castedLocal ++ Instr.structGet subIdx (1 + fi) ++ Instr.localSet fl
          locPairs := locPairs ++ [(vName, fl)]
      let bCode ← withLocalBindings locPairs (compileArm body)
      return unpack ++ bCode

  let rec buildArms : List (TEnumPattern × TExpr) → FnCGM ByteArray
    | [] => return Instr.unreachable
    | [(pat, body)] => do
      match pat with
      | .wildcard bindOpt _ =>
        match bindOpt with
        | some v =>
          let vLocal ← allocTempLocal (.refNull enumLay.baseTypeIdx)
          let bCode ← withLocalBinding v vLocal (compileArm body)
          return Instr.localGet scrLocal ++ Instr.localSet vLocal ++ bCode
        | none => compileArm body
      | .ctor cName binds =>
        let (_, _, subIdx) ← match enumLay.ctors.find? (fun (c, _, _) => c == cName) with
          | some info => pure info
          | none      => throw s!"codegen error: unknown constructor '{enumName}.{cName}'"
        unpackEnumArm subIdx binds body
    | (pat, body) :: rest => do
      match pat with
      | .wildcard bindOpt _ =>
        match bindOpt with
        | some v =>
          let vLocal ← allocTempLocal (.refNull enumLay.baseTypeIdx)
          let bCode ← withLocalBinding v vLocal (compileArm body)
          return Instr.localGet scrLocal ++ Instr.localSet vLocal ++ bCode
        | none => compileArm body
      | .ctor cName binds =>
        let ctorIdx ← match enumLay.ctors.findIdx? (fun (c, _, _) => c == cName) with
          | some i => pure i
          | none   => throw s!"codegen error: unknown constructor '{enumName}.{cName}'"
        let (_, _, subIdx) := enumLay.ctors[ctorIdx]!
        let thenCode ← unpackEnumArm subIdx binds body
        let elseCode ← buildArms rest
        let cond := Instr.localGet tagLocal ++ Instr.i32Const (Int.ofNat ctorIdx) ++ Instr.i32Eq
        return cond ++ Instr.ifElse bt thenCode (some elseCode)

  let armsCode ← buildArms arms
  let tailUnreach := if resVtOpt.isNone then Instr.unreachable else ByteArray.empty
  return setupCode ++ armsCode ++ tailUnreach

partial def emitExpr (e : TExpr) : FnCGM ByteArray :=
  emitExprAt false e

partial def emitExprAt (inTail : Bool) (e : TExpr) : FnCGM ByteArray := do
  match e with
  | .litInt n  => return Instr.i32Const n
  | .litBool b => return Instr.i32Const (if b then 1 else 0)
  | .litUnit   => return Instr.i32Const 0
  | .litStr s  =>
    let (segOpt, byteLen) ← liftM (internStringData s)
    match segOpt with
    | none        => return Instr.i32Const 0 ++ Instr.arrayNewDefault byteArrTypeIdx
    | some segIdx =>
      return Instr.i32Const 0 ++ Instr.i32Const (Int.ofNat byteLen) ++ Instr.arrayNewData byteArrTypeIdx segIdx

  | .localVar name _ =>
    let st ← get
    match st.localMap.get? name with
    | some idx => return Instr.localGet idx
    | none     => throw s!"codegen error: unbound local '{name}'"

  | .sccFnRef name _ =>
    throw s!"codegen internal error: unfinalized sccFnRef '{name}'"

  | .topFnRef name tyArgs rowArgs arrowTy =>
    emitTopFnAsClosure name tyArgs rowArgs arrowTy

  | .builtin "strLen" [a] _ | .builtin "bytesLen" [a] _ =>
    return (← emitExpr a) ++ Instr.arrayLen

  | .builtin "strEq" [a, b] _ =>
    let eqIdx := (← getThe CGState).rtEqIdx
    return (← emitExpr a) ++ (← emitExpr b) ++ Instr.call eqIdx

  | .builtin "strByteAt" [a, idx] _ | .builtin "bytesGet" [a, idx] _ =>
    return (← emitExpr a) ++ (← emitExpr idx) ++ Instr.arrayGetU byteArrTypeIdx

  | .builtin "strSlice" [a, stIdx, endIdx] _ =>
    let slIdx := (← getThe CGState).rtSliceIdx
    return (← emitExpr a) ++ (← emitExpr stIdx) ++ (← emitExpr endIdx) ++ Instr.call slIdx

  | .builtin "strFromByte" [b] _ =>
    let fbIdx := (← getThe CGState).rtFromByteIdx
    return (← emitExpr b) ++ Instr.call fbIdx

  | .builtin "intToStr" [a] _ =>
    let i2sIdx := (← getThe CGState).rtIntToStrIdx
    return (← emitExpr a) ++ Instr.call i2sIdx

  | .builtin "arrLen" [xs] _ =>
    return (← emitExpr xs) ++ Instr.arrayLen

  | .builtin "arrPush" [xs, x] resTy =>
    let elemTy ← match resTy with
      | .array et => pure et
      | other     => throw s!"codegen error: arrPush expected Array, got {ppTy other}"
    let arrIdx ← liftM (getArrayLayout elemTy)
    let elemVt ← liftM (toValType elemTy)
    let srcLocal ← allocTempLocal (.refNull arrIdx)
    let lenLocal ← allocTempLocal .i32
    let valLocal ← allocTempLocal elemVt
    let dstLocal ← allocTempLocal (.refNull arrIdx)
    let setup :=
      (← emitExpr xs) ++ Instr.localTee srcLocal ++ Instr.arrayLen ++ Instr.localSet lenLocal ++
      (← emitExpr x) ++ Instr.localSet valLocal ++
      Instr.localGet lenLocal ++ Instr.i32Const 1 ++ Instr.i32Add ++
      Instr.arrayNewDefault arrIdx ++ Instr.localSet dstLocal
    let copyBulk :=
      Instr.localGet dstLocal ++ Instr.i32Const 0 ++
      Instr.localGet srcLocal ++ Instr.i32Const 0 ++
      Instr.localGet lenLocal ++ Instr.arrayCopy arrIdx arrIdx
    let setLast :=
      Instr.localGet dstLocal ++ Instr.localGet lenLocal ++ Instr.localGet valLocal ++
      Instr.arraySet arrIdx ++ Instr.localGet dstLocal
    return setup ++ copyBulk ++ setLast

  | .builtin "arrSet" [xs, idx, x] resTy =>
    let elemTy ← match resTy with
      | .array et => pure et
      | other     => throw s!"codegen error: arrSet expected Array, got {ppTy other}"
    let arrIdx ← liftM (getArrayLayout elemTy)
    let elemVt ← liftM (toValType elemTy)
    let srcLocal ← allocTempLocal (.refNull arrIdx)
    let lenLocal ← allocTempLocal .i32
    let idxLocal ← allocTempLocal .i32
    let valLocal ← allocTempLocal elemVt
    let dstLocal ← allocTempLocal (.refNull arrIdx)
    let setup :=
      (← emitExpr xs) ++ Instr.localTee srcLocal ++ Instr.arrayLen ++ Instr.localSet lenLocal ++
      (← emitExpr idx) ++ Instr.localSet idxLocal ++
      (← emitExpr x) ++ Instr.localSet valLocal ++
      Instr.localGet lenLocal ++ Instr.arrayNewDefault arrIdx ++ Instr.localSet dstLocal
    let copyBulk :=
      Instr.localGet dstLocal ++ Instr.i32Const 0 ++
      Instr.localGet srcLocal ++ Instr.i32Const 0 ++
      Instr.localGet lenLocal ++ Instr.arrayCopy arrIdx arrIdx
    let setAt :=
      Instr.localGet dstLocal ++ Instr.localGet idxLocal ++ Instr.localGet valLocal ++
      Instr.arraySet arrIdx ++ Instr.localGet dstLocal
    return setup ++ copyBulk ++ setAt

  | .builtin "bytesFromArray" [xs] _ =>
    let intArrIdx ← liftM (getArrayLayout .int)
    let srcLocal ← allocTempLocal (.refNull intArrIdx)
    let lenLocal ← allocTempLocal .i32
    let dstLocal ← allocTempLocal (.refNull byteArrTypeIdx)
    let iLocal   ← allocTempLocal .i32
    let init :=
      (← emitExpr xs) ++ Instr.localTee srcLocal ++ Instr.arrayLen ++ Instr.localTee lenLocal ++
      Instr.arrayNewDefault byteArrTypeIdx ++ Instr.localSet dstLocal ++
      Instr.i32Const 0 ++ Instr.localSet iLocal
    let loopBody :=
      Instr.localGet iLocal ++ Instr.localGet lenLocal ++ Instr.i32GeS ++ Instr.brIf 1 ++
      Instr.localGet dstLocal ++ Instr.localGet iLocal ++
      Instr.localGet srcLocal ++ Instr.localGet iLocal ++ Instr.arrayGet intArrIdx ++
      Instr.arraySet byteArrTypeIdx ++
      Instr.localGet iLocal ++ Instr.i32Const 1 ++ Instr.i32Add ++ Instr.localSet iLocal ++
      Instr.br 0
    return init ++ Instr.block .empty (Instr.loop .empty loopBody) ++ Instr.localGet dstLocal

  | .builtin "bytesToArray" [bs] _ =>
    let intArrIdx ← liftM (getArrayLayout .int)
    let srcLocal ← allocTempLocal (.refNull byteArrTypeIdx)
    let lenLocal ← allocTempLocal .i32
    let dstLocal ← allocTempLocal (.refNull intArrIdx)
    let iLocal   ← allocTempLocal .i32
    let init :=
      (← emitExpr bs) ++ Instr.localTee srcLocal ++ Instr.arrayLen ++ Instr.localTee lenLocal ++
      Instr.arrayNewDefault intArrIdx ++ Instr.localSet dstLocal ++
      Instr.i32Const 0 ++ Instr.localSet iLocal
    let loopBody :=
      Instr.localGet iLocal ++ Instr.localGet lenLocal ++ Instr.i32GeS ++ Instr.brIf 1 ++
      Instr.localGet dstLocal ++ Instr.localGet iLocal ++
      Instr.localGet srcLocal ++ Instr.localGet iLocal ++ Instr.arrayGetU byteArrTypeIdx ++
      Instr.arraySet intArrIdx ++
      Instr.localGet iLocal ++ Instr.i32Const 1 ++ Instr.i32Add ++ Instr.localSet iLocal ++
      Instr.br 0
    return init ++ Instr.block .empty (Instr.loop .empty loopBody) ++ Instr.localGet dstLocal

  | .builtin "strToBytes" [s] _ =>
    emitExprAt inTail s

  | .builtin "refNew" [v] resTy =>
    let innerTy ← match resTy with
      | .refTy it => pure it
      | other     => throw s!"codegen error: refNew expected Ref, got {ppTy other}"
    let refIdx ← liftM (getRefLayout innerTy)
    return (← emitExpr v) ++ Instr.structNew refIdx

  | .builtin "refGet" [r] resTy =>
    let refIdx ← liftM (getRefLayout resTy)
    return (← emitExpr r) ++ Instr.structGet refIdx 0

  | .builtin "refSet" [r, v] _ =>
    let innerTy ← match r.ty with
      | .refTy it => pure it
      | other     => throw s!"codegen error: refSet expected Ref, got {ppTy other}"
    let refIdx ← liftM (getRefLayout innerTy)
    return (← emitExpr r) ++ (← emitExpr v) ++ Instr.structSet refIdx 0 ++ Instr.i32Const 0

  | .builtin b _ _ =>
    throw s!"codegen error: unsupported builtin '{b}'"

  | .unaryNeg x =>
    return Instr.i32Const 0 ++ (← emitExpr x) ++ Instr.i32Sub

  | .unaryNot x =>
    return (← emitExpr x) ++ Instr.i32Eqz

  | .binOp .and lhs rhs _ =>
    let lCode ← emitExpr lhs
    let rCode ← emitExpr rhs
    return lCode ++ Instr.ifElse (.val .i32) rCode (some (Instr.i32Const 0))

  | .binOp .or lhs rhs _ =>
    let lCode ← emitExpr lhs
    let rCode ← emitExpr rhs
    return lCode ++ Instr.ifElse (.val .i32) (Instr.i32Const 1) (some rCode)

  | .binOp .strConcat lhs rhs _ =>
    let catIdx := (← getThe CGState).rtConcatIdx
    return (← emitExpr lhs) ++ (← emitExpr rhs) ++ Instr.call catIdx

  | .binOp .eq lhs rhs _ =>
    let lCode ← emitExpr lhs
    let rCode ← emitExpr rhs
    match lhs.ty with
    | .str | .bytes =>
      let eqIdx := (← getThe CGState).rtEqIdx
      return lCode ++ rCode ++ Instr.call eqIdx
    | _ =>
      return lCode ++ rCode ++ Instr.i32Eq

  | .binOp .neq lhs rhs _ =>
    let lCode ← emitExpr lhs
    let rCode ← emitExpr rhs
    match lhs.ty with
    | .str | .bytes =>
      let eqIdx := (← getThe CGState).rtEqIdx
      return lCode ++ rCode ++ Instr.call eqIdx ++ Instr.i32Eqz
    | _ =>
      return lCode ++ rCode ++ Instr.i32Ne

  | .binOp op lhs rhs _ =>
    let lCode ← emitExpr lhs
    let rCode ← emitExpr rhs
    let opInstr := match op with
      | .add    => Instr.i32Add
      | .sub    => Instr.i32Sub
      | .mul    => Instr.i32Mul
      | .div    => Instr.i32DivS
      | .mod    => Instr.i32RemS
      | .bitAnd => Instr.i32And
      | .bitOr  => Instr.i32Or
      | .bitXor => Instr.i32Xor
      | .shl    => Instr.i32Shl
      | .shrU   => Instr.i32ShrU
      | .lt     => Instr.i32LtS
      | .le     => Instr.i32LeS
      | .gt     => Instr.i32GtS
      | .ge     => Instr.i32GeS
      | _       => ByteArray.empty
    return lCode ++ rCode ++ opInstr

  | .letIn x val valTy body _ =>
    let valVt ← liftM (toValType valTy)
    let xLocal ← allocTempLocal valVt
    let valCode ← emitExpr val
    let bodyCode ← withLocalBinding x xLocal (emitExprAt inTail body)
    return valCode ++ Instr.localSet xLocal ++ bodyCode

  | .ifThenElse cond tb eb ty =>
    let vt ← liftM (toValType ty)
    let cCode ← emitExpr cond
    let tCode ← emitExprAt inTail tb
    let eCode ← emitExprAt inTail eb
    return cCode ++ Instr.ifElse (.val vt) tCode (some eCode)

  | .lam params body eff arrowTy =>
    emitLambdaClosure params body eff arrowTy

  | .app (.topFnRef fnName tyArgs rowArgs _) args _ _ =>
    let (targetFuncIdx, fnEffNames) ← liftM (ensureMonoFn fnName tyArgs rowArgs)
    let evCode ← emitPushEvArgs fnEffNames
    let mut argsCode := ByteArray.empty
    for a in args do
      argsCode := argsCode ++ (← emitExpr a)
    let callInstr := if inTail then Instr.returnCall targetFuncIdx else Instr.call targetFuncIdx
    return evCode ++ argsCode ++ callInstr

  | .app fnExpr args _ _ =>
    let closLay ← match fnExpr.ty with
      | .arrow ps ret eff => liftM (getClosureLayout ps ret eff)
      | other => throw s!"codegen error: calling non-function type {ppTy other}"
    let effNames := match fnExpr.ty with
      | .arrow _ _ eff => canonEffNames eff
      | _              => []
    let fnLocal ← allocTempLocal (.refNull closLay.closBaseIdx)
    let fnCode ← emitExpr fnExpr
    let evCode ← emitPushEvArgs effNames
    let mut argsCode := ByteArray.empty
    for a in args do
      argsCode := argsCode ++ (← emitExpr a)
    let callRefInstr := if inTail then Instr.returnCallRef closLay.codeSigIdx else Instr.callRef closLay.codeSigIdx
    return fnCode ++ Instr.localTee fnLocal ++
           evCode ++ argsCode ++
           Instr.localGet fnLocal ++ Instr.structGet closLay.closBaseIdx 0 ++
           callRefInstr

  | .arrLit elems elemTy _ =>
    let arrIdx ← liftM (getArrayLayout elemTy)
    let mut code := ByteArray.empty
    for el in elems do
      code := code ++ (← emitExpr el)
    return code ++ Instr.arrayNewFixed arrIdx elems.length

  | .arrIndex target idx _ =>
    let elemTy ← match target.ty with
      | .array et => pure et
      | other     => throw s!"codegen error: indexing non-array type {ppTy other}"
    let arrIdx ← liftM (getArrayLayout elemTy)
    return (← emitExpr target) ++ (← emitExpr idx) ++ Instr.arrayGet arrIdx

  | .recLit fields recTy =>
    let r ← match recTy with
      | .record row => pure row
      | other => throw s!"codegen error: expected record type, got {ppTy other}"
    let (structIdx, sortedFields) ← liftM (getRecordLayout r)
    let mut evalCode := ByteArray.empty
    let mut fieldLocals : Std.HashMap String Nat := {}
    for (lbl, fe) in fields do
      let vt ← liftM (toValType fe.ty)
      let fl ← allocTempLocal vt
      evalCode := evalCode ++ (← emitExpr fe) ++ Instr.localSet fl
      fieldLocals := fieldLocals.insert lbl fl
    let mut pushCode := ByteArray.empty
    for (lbl, _) in sortedFields do
      let fl := fieldLocals.get? lbl |>.get!
      pushCode := pushCode ++ Instr.localGet fl
    return evalCode ++ pushCode ++ Instr.structNew structIdx

  | .recUpdate base updates recTy =>
    let baseRow ← match base.ty with
      | .record r => pure r
      | other     => throw s!"codegen error: record update base must be record, got {ppTy other}"
    let targetRow ← match recTy with
      | .record r => pure r
      | other     => throw s!"codegen error: record update result must be record, got {ppTy other}"
    let (baseStructIdx, baseSorted) ← liftM (getRecordLayout baseRow)
    let (tgtStructIdx, tgtSorted) ← liftM (getRecordLayout targetRow)
    let baseLocal ← allocTempLocal (.refNull baseStructIdx)
    let mut evalCode ← emitExpr base
    evalCode := evalCode ++ Instr.localSet baseLocal
    let mut updLocals : Std.HashMap String Nat := {}
    for (lbl, fe) in updates do
      let vt ← liftM (toValType fe.ty)
      let fl ← allocTempLocal vt
      evalCode := evalCode ++ (← emitExpr fe) ++ Instr.localSet fl
      updLocals := updLocals.insert lbl fl
    let mut pushCode := ByteArray.empty
    for (lbl, _) in tgtSorted do
      match updLocals.get? lbl with
      | some fl => pushCode := pushCode ++ Instr.localGet fl
      | none =>
        let oldIdx := baseSorted.findIdx? (fun (k, _) => k == lbl) |>.get!
        pushCode := pushCode ++ Instr.localGet baseLocal ++ Instr.structGet baseStructIdx oldIdx
    return evalCode ++ pushCode ++ Instr.structNew tgtStructIdx

  | .field target label _ =>
    let r ← match target.ty with
      | .record row => pure row
      | other => throw s!"codegen error: field access on non-record {ppTy other}"
    let (structIdx, sortedFields) ← liftM (getRecordLayout r)
    let fIdx ← match sortedFields.findIdx? (fun (k, _) => k == label) with
      | some i => pure i
      | none   => throw s!"codegen error: missing field '{label}' in {ppTy target.ty}"
    return (← emitExpr target) ++ Instr.structGet structIdx fIdx

  | .tag ctor payload varTy =>
    let r ← match varTy with
      | .variant row => pure row
      | other => throw s!"codegen error: tag expects variant type, got {ppTy other}"
    let varLay ← liftM (getVariantLayout r)
    let ctorIdx ← match varLay.cases.findIdx? (fun (c, _, _) => c == ctor) with
      | some i => pure i
      | none   => throw s!"codegen error: missing variant constructor '{ctor}'"
    let (_, _, subIdx) := varLay.cases[ctorIdx]!
    return Instr.i32Const (Int.ofNat ctorIdx) ++ (← emitExpr payload) ++ Instr.structNew subIdx

  | .matchExpr scr arms resTy =>
    let resVt ← liftM (toValType resTy)
    emitMatchGen scr arms (some resVt) (emitExprAt inTail)

  | .enumCtor enumName ctor args resTy =>
    let tyArgs ← match resTy with
      | .enumTy _ as => pure as
      | other        => throw s!"codegen error: enumCtor expects enum type, got {ppTy other}"
    let enumLay ← liftM (getEnumLayout enumName tyArgs)
    let ctorIdx ← match enumLay.ctors.findIdx? (fun (c, _, _) => c == ctor) with
      | some i => pure i
      | none   => throw s!"codegen error: missing constructor '{enumName}.{ctor}'"
    let (_, _, subIdx) := enumLay.ctors[ctorIdx]!
    let mut code := Instr.i32Const (Int.ofNat ctorIdx)
    for a in args do
      code := code ++ (← emitExpr a)
    return code ++ Instr.structNew subIdx

  | .enumMatch enumName scr arms resTy =>
    let resVt ← liftM (toValType resTy)
    emitEnumMatchGen enumName scr arms (some resVt) (emitExprAt inTail)

  | .perform effName opName args resTy =>
    let evLay ← liftM (getEvStructLayout effName)
    let opIdx ← match evLay.ops.findIdx? (fun o => o.opName == opName) with
      | some i => pure i
      | none   => throw s!"codegen error: missing op '{opName}' in effect '{effName}'"
    let opLay := evLay.ops[opIdx]!
    let evLocal ← match (← get).evMap.get? effName with
      | some l => pure l
      | none   => throw s!"codegen internal error: unhandled effect '{effName}' at perform"
    let closLocal ← allocTempLocal (.refNull opLay.closLayout.closBaseIdx)
    let mut code :=
      Instr.localGet evLocal ++
      Instr.structGet evLay.structTypeIdx opIdx ++
      Instr.localTee closLocal
    for (argExpr, isPolyP) in args.zip opLay.isPolyParams do
      code := code ++ (← emitExpr argExpr)
      if isPolyP then
        code := code ++ (← liftM (boxToAnyRef argExpr.ty))
    code := code ++
      Instr.localGet closLocal ++
      Instr.structGet opLay.closLayout.closBaseIdx 0 ++
      Instr.callRef opLay.closLayout.codeSigIdx
    if opLay.isPolyRet then
      code := code ++ (← liftM (unboxFromAnyRef resTy))
    return code

  | .handleWith handledEffs body clauses outerEff resTy =>
    let resVt ← liftM (toValType resTy)
    let hasAbort := clauses.any fun (.mk _ _ _ _ cb) => clauseCanAbort cb
    let abortTagOpt ← if hasAbort then
      some <$> liftM (allocTag resVt)
    else
      pure none

    let parentSt ← get
    let outerEffNames := canonEffNames outerEff

    let mut setupCode := ByteArray.empty
    let mut newEvBindings : List (String × Nat) := []

    for effName in handledEffs do
      let evLay ← liftM (getEvStructLayout effName)
      let mut pushOpsCode := ByteArray.empty
      for opLay in evLay.ops do
        let (.mk _ _ cParams _ cBody) :=
          clauses.find? (fun (.mk en on _ _ _) => en == effName && on == opLay.opName) |>.get!

        let rawFree := collectFreeLocals (cParams.map Prod.fst) cBody []
        let capLocals := rawFree.filter fun (vName, _) => parentSt.localMap.contains vName

        let mut capEvs : List (String × Nat × ValType) := []
        for oEff in outerEffNames do
          let oEvLay ← liftM (getEvStructLayout oEff)
          let oEvLoc := parentSt.evMap.get? oEff |>.get!
          capEvs := capEvs ++ [(oEff, oEvLoc, .refNull oEvLay.structTypeIdx)]

        let mut closFields : List (ValType × Bool) := [(.refNonNull opLay.closLayout.codeSigIdx, false)]
        for (_, capTy) in capLocals do
          closFields := closFields ++ [(← liftM (toValType capTy), false)]
        for (_, _, evVt) in capEvs do
          closFields := closFields ++ [(evVt, false)]

        let closSubIdx ← liftM (addRecDef (.structSubFinal [opLay.closLayout.closBaseIdx] closFields))
        let hFuncIdx ← liftM allocFuncIdx
        liftM (declareRefFunc hFuncIdx)

        let totalHParams := 1 + cParams.length
        let buildHandlerFn : FnCGM ByteArray := do
          let mut unpack := ByteArray.empty
          if !capLocals.isEmpty || !capEvs.isEmpty then
            let typedEnv ← allocTempLocal (.refNull closSubIdx)
            unpack := unpack ++ Instr.localGet 0 ++ Instr.refCastNull closSubIdx ++ Instr.localSet typedEnv
            for (ci, (capName, capTy)) in withIdx capLocals do
              let cvt ← liftM (toValType capTy)
              let cl ← allocTempLocal cvt
              unpack := unpack ++
                Instr.localGet typedEnv ++
                Instr.structGet closSubIdx (1 + ci) ++
                Instr.localSet cl
              modify fun s => { s with localMap := s.localMap.insert capName cl }
            for (ei, (oEff, _, evVt)) in withIdx capEvs do
              let el ← allocTempLocal evVt
              unpack := unpack ++
                Instr.localGet typedEnv ++
                Instr.structGet closSubIdx (1 + capLocals.length + ei) ++
                Instr.localSet el
              modify fun s => { s with evMap := s.evMap.insert oEff el }

          for (pi, (pName, pTy)) in withIdx cParams do
            let isPolyP := opLay.isPolyParams[pi]?.getD false
            if isPolyP then
              let pVt ← liftM (toValType pTy)
              let pl ← allocTempLocal pVt
              let unbox ← liftM (unboxFromAnyRef pTy)
              unpack := unpack ++ Instr.localGet (1 + pi) ++ unbox ++ Instr.localSet pl
              modify fun s => { s with localMap := s.localMap.insert pName pl }
            else
              modify fun s => { s with localMap := s.localMap.insert pName (1 + pi) }

          let cBodyCode ← emitHandlerClauseBody cBody
          return unpack ++ cBodyCode

        let (hCode, hSt) ← liftM (buildHandlerFn.run {
          numParams  := totalHParams
          handlerTgt := some { isPolyRet := opLay.isPolyRet, abortTagIdx := abortTagOpt }
        })
        modifyThe CGState fun st => { st with
          compiledFuncs := st.compiledFuncs.insert hFuncIdx {
            typeIdx := opLay.closLayout.codeSigIdx
            locals  := hSt.extraLocals
            code    := hCode
          }
        }

        pushOpsCode := pushOpsCode ++ Instr.refFunc hFuncIdx
        for (capName, _) in capLocals do
          let lIdx := parentSt.localMap.get? capName |>.get!
          pushOpsCode := pushOpsCode ++ Instr.localGet lIdx
        for (_, oEvLoc, _) in capEvs do
          pushOpsCode := pushOpsCode ++ Instr.localGet oEvLoc
        pushOpsCode := pushOpsCode ++ Instr.structNew closSubIdx

      let evLocal ← allocTempLocal (.refNull evLay.structTypeIdx)
      setupCode := setupCode ++ pushOpsCode ++ Instr.structNew evLay.structTypeIdx ++ Instr.localSet evLocal
      newEvBindings := newEvBindings ++ [(effName, evLocal)]

    let bodyCode ← withEvBindings newEvBindings (emitExpr body)
    let wrappedBody := match abortTagOpt with
      | some tagIdx => Instr.catchTagBlock resVt tagIdx bodyCode
      | none        => bodyCode
    return setupCode ++ wrappedBody

  | .resume _ _ =>
    throw "codegen error: misplaced resume(...) outside handler clause"
end

/-! ## Pure Core Wasm 3.0 UTF-8 / Byte-Array Runtime Helpers (`0` External Imports!) -/

private def emitRuntimeHelpers : CGM Unit := do
  let st0 ← get
  let byteVt := ValType.refNull byteArrTypeIdx

  -- 1. `$rt_bytes_concat(a: bytes, b: bytes) -> bytes`
  let sigConcat ← internFuncSig [byteVt, byteVt] [byteVt]
  -- locals: 2 = lenA (i32), 3 = lenB (i32), 4 = dst (bytes)
  let codeConcat :=
    Instr.localGet 0 ++ Instr.arrayLen ++ Instr.localTee 2 ++
    Instr.localGet 1 ++ Instr.arrayLen ++ Instr.localTee 3 ++
    Instr.i32Add ++ Instr.arrayNewDefault byteArrTypeIdx ++ Instr.localTee 4 ++
    Instr.i32Const 0 ++ Instr.localGet 0 ++ Instr.i32Const 0 ++ Instr.localGet 2 ++
    Instr.arrayCopy byteArrTypeIdx byteArrTypeIdx ++
    Instr.localGet 4 ++ Instr.localGet 2 ++ Instr.localGet 1 ++ Instr.i32Const 0 ++ Instr.localGet 3 ++
    Instr.arrayCopy byteArrTypeIdx byteArrTypeIdx ++
    Instr.localGet 4

  -- 2. `$rt_bytes_eq(a: bytes, b: bytes) -> i32`
  let sigEq ← internFuncSig [byteVt, byteVt] [.i32]
  -- locals: 2 = len (i32), 3 = i (i32)
  let eqLoop :=
    Instr.localGet 3 ++ Instr.localGet 2 ++ Instr.i32GeS ++ Instr.brIf 1 ++
    Instr.localGet 0 ++ Instr.localGet 3 ++ Instr.arrayGetU byteArrTypeIdx ++
    Instr.localGet 1 ++ Instr.localGet 3 ++ Instr.arrayGetU byteArrTypeIdx ++
    Instr.i32Ne ++
    Instr.ifElse .empty (Instr.i32Const 0 ++ Instr.ret) none ++
    Instr.localGet 3 ++ Instr.i32Const 1 ++ Instr.i32Add ++ Instr.localSet 3 ++
    Instr.br 0
  let codeEq :=
    Instr.localGet 0 ++ Instr.arrayLen ++ Instr.localTee 2 ++
    Instr.localGet 1 ++ Instr.arrayLen ++ Instr.i32Ne ++
    Instr.ifElse .empty (Instr.i32Const 0 ++ Instr.ret) none ++
    Instr.i32Const 0 ++ Instr.localSet 3 ++
    Instr.block .empty (Instr.loop .empty eqLoop) ++
    Instr.i32Const 1

  -- 3. `$rt_bytes_slice(s: bytes, start: i32, endIdx: i32) -> bytes`
  let sigSlice ← internFuncSig [byteVt, .i32, .i32] [byteVt]
  -- locals: 3 = len (i32), 4 = dst (bytes)
  let codeSlice :=
    Instr.localGet 2 ++ Instr.localGet 1 ++ Instr.i32GtS ++
    Instr.ifElse (.val .i32)
      (Instr.localGet 2 ++ Instr.localGet 1 ++ Instr.i32Sub)
      (some (Instr.i32Const 0)) ++
    Instr.localTee 3 ++
    Instr.arrayNewDefault byteArrTypeIdx ++ Instr.localTee 4 ++
    Instr.i32Const 0 ++ Instr.localGet 0 ++ Instr.localGet 1 ++ Instr.localGet 3 ++
    Instr.arrayCopy byteArrTypeIdx byteArrTypeIdx ++
    Instr.localGet 4

  -- 4. `$rt_byte_singleton(b: i32) -> bytes`
  let sigFromByte ← internFuncSig [.i32] [byteVt]
  -- locals: 1 = dst (bytes)
  let codeFromByte :=
    Instr.i32Const 1 ++ Instr.arrayNewDefault byteArrTypeIdx ++ Instr.localTee 1 ++
    Instr.i32Const 0 ++ Instr.localGet 0 ++ Instr.arraySet byteArrTypeIdx ++
    Instr.localGet 1

  -- 5. `$rt_int_to_str(n: i32) -> bytes`
  let sigIntToStr ← internFuncSig [.i32] [byteVt]
  -- locals: 1 = isNeg (i32), 2 = abs (i32), 3 = acc (bytes), 4 = digit (i32)
  let zeroCheck :=
    Instr.localGet 0 ++ Instr.i32Eqz ++
    Instr.ifElse .empty (Instr.i32Const 48 ++ Instr.call st0.rtFromByteIdx ++ Instr.ret) none
  let initVars :=
    Instr.localGet 0 ++ Instr.i32Const 0 ++ Instr.i32LtS ++ Instr.localTee 1 ++
    Instr.ifElse (.val .i32)
      (Instr.i32Const 0 ++ Instr.localGet 0 ++ Instr.i32Sub)
      (some (Instr.localGet 0)) ++
    Instr.localSet 2 ++
    Instr.i32Const 0 ++ Instr.arrayNewDefault byteArrTypeIdx ++ Instr.localSet 3
  let i2sLoop :=
    Instr.localGet 2 ++ Instr.i32Const 10 ++ Instr.i32RemS ++ Instr.localSet 4 ++
    Instr.localGet 2 ++ Instr.i32Const 10 ++ Instr.i32DivS ++ Instr.localSet 2 ++
    Instr.i32Const 48 ++ Instr.localGet 4 ++ Instr.i32Add ++ Instr.call st0.rtFromByteIdx ++
    Instr.localGet 3 ++
    Instr.call st0.rtConcatIdx ++
    Instr.localSet 3 ++
    Instr.localGet 2 ++ Instr.i32Const 0 ++ Instr.i32GtS ++ Instr.brIf 0
  let signFix :=
    Instr.localGet 1 ++
    Instr.ifElse .empty
      (Instr.i32Const 45 ++ Instr.call st0.rtFromByteIdx ++ Instr.localGet 3 ++
       Instr.call st0.rtConcatIdx ++ Instr.localSet 3)
      none
  let codeIntToStr :=
    zeroCheck ++ initVars ++ Instr.loop .empty i2sLoop ++ signFix ++ Instr.localGet 3

  -- 6..9. Standard pure-Wasm ABI exports for UTF-8 `String` / `Bytes` host marshaling
  let abiBase := st0.rtBaseFuncIdx + 5
  let sigAbiLen ← internFuncSig [byteVt] [.i32]
  let sigAbiGet ← internFuncSig [byteVt, .i32] [.i32]
  let sigAbiNew ← internFuncSig [.i32] [byteVt]
  let sigAbiSet ← internFuncSig [byteVt, .i32, .i32] [.i32]

  modify fun st => { st with
    compiledFuncs := st.compiledFuncs
      |>.insert st0.rtConcatIdx   { typeIdx := sigConcat,   locals := [.i32, .i32, byteVt], code := codeConcat }
      |>.insert st0.rtEqIdx       { typeIdx := sigEq,       locals := [.i32, .i32],         code := codeEq }
      |>.insert st0.rtSliceIdx    { typeIdx := sigSlice,    locals := [.i32, byteVt],       code := codeSlice }
      |>.insert st0.rtFromByteIdx { typeIdx := sigFromByte, locals := [byteVt],             code := codeFromByte }
      |>.insert st0.rtIntToStrIdx { typeIdx := sigIntToStr, locals := [.i32, .i32, byteVt, .i32], code := codeIntToStr }
      |>.insert (abiBase + 0)     { typeIdx := sigAbiLen,   locals := [], code := Instr.localGet 0 ++ Instr.arrayLen }
      |>.insert (abiBase + 1)     { typeIdx := sigAbiGet,   locals := [], code := Instr.localGet 0 ++ Instr.localGet 1 ++ Instr.arrayGetU byteArrTypeIdx }
      |>.insert (abiBase + 2)     { typeIdx := sigAbiNew,   locals := [], code := Instr.localGet 0 ++ Instr.arrayNewDefault byteArrTypeIdx }
      |>.insert (abiBase + 3)     { typeIdx := sigAbiSet,   locals := [], code := Instr.localGet 0 ++ Instr.localGet 1 ++ Instr.localGet 2 ++ Instr.arraySet byteArrTypeIdx ++ Instr.i32Const 0 }
    exports := st.exports ++ [
      { name := "__rowa_bytes_len", funcIdx := abiBase + 0 },
      { name := "__rowa_bytes_get", funcIdx := abiBase + 1 },
      { name := "__rowa_bytes_new", funcIdx := abiBase + 2 },
      { name := "__rowa_bytes_set", funcIdx := abiBase + 3 }
    ]
  }

/-! ## Top-Level Compilation Entry Point -/

partial def compileProgramToWasm (tprog : TProgram) : Except String ByteArray := do
  let run : CGM ByteArray := do
    let pubFns := tprog.fns.filter (·.isPub)
    if pubFns.isEmpty then
      throw "no 'pub fn' found to export — mark at least one entry function with 'pub fn'"

    -- 1. Register host `extern effect` imports BEFORE starting `recDefs`!
    let mut neededExternEffs : List String := []
    for pf in pubFns do
      let defaultRowArgs := pf.rowVars.map fun _ => Row.empty
      let mut rm0 : Std.HashMap Nat Row := {}
      for (rv, ra) in pf.rowVars.zip defaultRowArgs do
        rm0 := rm0.insert rv ra
      let effNames := canonEffNames (closeRow (substVarsRow {} rm0 pf.effRow))
      for en in effNames do
        let effInfo ← match tprog.effects.find? (fun e => e.name == en) with
          | some info => pure info
          | none      => throw s!"codegen error: unknown effect '{en}' on 'pub fn {pf.name}'"
        if !effInfo.isExtern then
          throw s!"exported 'pub fn {pf.name}' has unhandled effect(s): {en}"
        if !neededExternEffs.contains en then
          neededExternEffs := neededExternEffs ++ [en]

    let mut hostImports : List ImportEntry := []
    let mut hostOpFuncIdxMap : Std.HashMap String Nat := {}
    let mut curImportFuncIdx : Nat := 0

    for en in neededExternEffs do
      let effInfo := tprog.effects.find? (fun e => e.name == en) |>.get!
      for op in effInfo.ops do
        let pVts ← match op.paramTys.mapM ffiValType with
          | .ok vts  => pure vts
          | .error e => throw e
        let rVt ← match ffiValType op.retTy with
          | .ok vt   => pure vt
          | .error e => throw e
        let hostSigIdx ← internHostFuncSig pVts [rVt]
        hostImports := hostImports ++ [{
          modName  := s!"effect:{en}"
          itemName := op.name
          desc     := .func hostSigIdx
        }]
        hostOpFuncIdxMap := hostOpFuncIdxMap.insert s!"{en}.{op.name}" curImportFuncIdx
        curImportFuncIdx := curImportFuncIdx + 1

    -- 2. Reserve the 9 pure-Wasm runtime + ABI helper functions (`rtBaseFuncIdx .. rtBaseFuncIdx + 8`)
    let rtBase := curImportFuncIdx
    modify fun st => { st with
      rtBaseFuncIdx := rtBase
      rtConcatIdx   := rtBase + 0
      rtEqIdx       := rtBase + 1
      rtSliceIdx    := rtBase + 2
      rtFromByteIdx := rtBase + 3
      rtIntToStrIdx := rtBase + 4
      nextFuncIdx   := rtBase + 9
    }
    emitRuntimeHelpers

    -- 3. Synthesize `$mkHostEv_<Eff>` builders for needed `extern effect`s
    let mut hostEvBuilderMap : Std.HashMap String Nat := {}
    for en in neededExternEffs do
      let effInfo := tprog.effects.find? (fun e => e.name == en) |>.get!
      let evLay ← getEvStructLayout en
      let mut pushClosures := ByteArray.empty

      for (opInfo, opLay) in effInfo.ops.zip evLay.ops do
        let hostIdx := hostOpFuncIdxMap.get? s!"{en}.{opInfo.name}" |>.get!
        let closSubIdx ← addRecDef (.structSubFinal [opLay.closLayout.closBaseIdx] [(.refNonNull opLay.closLayout.codeSigIdx, false)])
        let wrapFuncIdx ← allocFuncIdx
        declareRefFunc wrapFuncIdx
        let mut forwardCode := ByteArray.empty
        for (pi, _) in withIdx opInfo.paramTys do
          forwardCode := forwardCode ++ Instr.localGet (1 + pi)
        forwardCode := forwardCode ++ Instr.call hostIdx
        modify fun st => { st with
          compiledFuncs := st.compiledFuncs.insert wrapFuncIdx {
            typeIdx := opLay.closLayout.codeSigIdx
            locals  := []
            code    := forwardCode
          }
        }
        pushClosures := pushClosures ++ Instr.refFunc wrapFuncIdx ++ Instr.structNew closSubIdx

      let builderFuncIdx ← allocFuncIdx
      let builderSigIdx ← internFuncSig [] [.refNull evLay.structTypeIdx]
      modify fun st => { st with
        compiledFuncs := st.compiledFuncs.insert builderFuncIdx {
          typeIdx := builderSigIdx
          locals  := []
          code    := pushClosures ++ Instr.structNew evLay.structTypeIdx
        }
      }
      hostEvBuilderMap := hostEvBuilderMap.insert en builderFuncIdx

    -- 4. Enqueue `pub fn` exports
    for pf in pubFns do
      let defaultTyArgs := pf.tyVars.map fun _ => Ty.unit
      let defaultRowArgs := pf.rowVars.map fun _ => Row.empty
      let (monoFuncIdx, effNames) ← ensureMonoFn pf.name defaultTyArgs defaultRowArgs
      if effNames.isEmpty then
        modify fun st => { st with exports := st.exports ++ [{ name := pf.name, funcIdx := monoFuncIdx }] }
      else
        let mut tm0 : Std.HashMap Nat Ty := {}
        for (tv, ta) in pf.tyVars.zip defaultTyArgs do
          tm0 := tm0.insert tv ta
        let mut rm0 : Std.HashMap Nat Row := {}
        for (rv, ra) in pf.rowVars.zip defaultRowArgs do
          rm0 := rm0.insert rv ra
        let closedParams := pf.params.map fun (_, pt) => closeTy (substVarsTy tm0 rm0 pt)
        let closedRet := closeTy (substVarsTy tm0 rm0 pf.retTy)
        let pVts ← closedParams.mapM toValType
        let rVt ← toValType closedRet
        let exportSigIdx ← internFuncSig pVts [rVt]
        let exportWrapperIdx ← allocFuncIdx
        let mut wrapCode := ByteArray.empty
        for en in effNames do
          let bIdx := hostEvBuilderMap.get? en |>.get!
          wrapCode := wrapCode ++ Instr.call bIdx
        for (pi, _) in withIdx pVts do
          wrapCode := wrapCode ++ Instr.localGet pi
        wrapCode := wrapCode ++ Instr.call monoFuncIdx
        modify fun st => { st with
          compiledFuncs := st.compiledFuncs.insert exportWrapperIdx {
            typeIdx := exportSigIdx
            locals  := []
            code    := wrapCode
          }
          exports := st.exports ++ [{ name := pf.name, funcIdx := exportWrapperIdx }]
        }

    -- 5. Drain monomorphization worklist
    while !(← get).worklist.isEmpty do
      let st0 ← get
      let item := st0.worklist.head!
      modify fun s => { s with worklist := s.worklist.tail! }

      let mut tm : Std.HashMap Nat Ty := {}
      for (tv, ta) in item.decl.tyVars.zip item.tyArgs do
        tm := tm.insert tv ta
      let mut rm : Std.HashMap Nat Row := {}
      for (rv, ra) in item.decl.rowVars.zip item.rowArgs do
        rm := rm.insert rv ra

      let specBody := substAndCloseTExpr tm rm item.decl.body

      let mut evParamVts : List ValType := []
      let mut initEv : Std.HashMap String Nat := {}
      for (i, en) in withIdx item.effNames do
        let evLay ← getEvStructLayout en
        evParamVts := evParamVts ++ [.refNull evLay.structTypeIdx]
        initEv := initEv.insert en i

      let paramVts ← item.paramTys.mapM toValType
      let retVt ← toValType item.retTy
      let sigIdx ← internFuncSig (evParamVts ++ paramVts) [retVt]

      let mut initLocals : Std.HashMap String Nat := {}
      let pBase := item.effNames.length
      for (j, (pName, _)) in withIdx item.decl.params do
        initLocals := initLocals.insert pName (pBase + j)

      let (bodyCode, fnSt) ← (emitExprAt true specBody).run {
        numParams := item.effNames.length + item.decl.params.length
        localMap  := initLocals
        evMap     := initEv
      }
      modify fun s => { s with
        compiledFuncs := s.compiledFuncs.insert item.funcIdx {
          typeIdx := sigIdx
          locals  := fnSt.extraLocals
          code    := bodyCode
        }
      }

    -- 6. Assemble pure Core Wasm 3.0 `WasmModule`
    let finalSt ← get
    let preGroups := finalSt.preSingleTypes.map TypeGroup.single
    let recGroupList :=
      if finalSt.recDefs.isEmpty then []
      else [TypeGroup.recGroup finalSt.recDefs.toList]

    let mut orderedFuncs : List FuncBody := []
    for fIdx in [finalSt.rtBaseFuncIdx : finalSt.nextFuncIdx] do
      match finalSt.compiledFuncs.get? fIdx with
      | some fb => orderedFuncs := orderedFuncs ++ [fb]
      | none    => throw s!"codegen internal error: missing compiled body for funcIdx {fIdx}"

    let wasmMod : WasmModule := {
      typeGroups    := preGroups ++ recGroupList
      imports       := hostImports
      tags          := finalSt.tags
      exports       := finalSt.exports
      declaredFuncs := finalSt.declaredFuncs
      funcs         := orderedFuncs
      dataSegments  := finalSt.dataSegments
    }
    return encodeModule wasmMod

  let (bytes, _) ← run.run { prog := tprog }
  return bytes

end Rowa
