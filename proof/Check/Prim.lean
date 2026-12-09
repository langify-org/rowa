import Check.Decl

/-!
# Primitive Operation Typing Rules (`Check/Prim.lean`)

`checkDumpPrim` is the closed table of `DumpTy`-level typing rules of every `PrimOp` of
`src/core/ir.rowa`, with no wildcard rule. It is part of the validator: the kernel lowering
never calls it.
-/

namespace Rowa.Check

open Rowa.Bridge

/-- Typing context of the `DumpTy` validator. -/
structure ValidatorCtx where
  fnName      : String
  constraints : List DumpConstraint
  locals      : List (String × DumpTy)
  muts        : List (String × DumpTy)
  activeEff   : DumpRow DumpTy
  /-- Operation result type and handler answer type of the enclosing handler clause. -/
  resumeOpt   : Option (DumpTy × DumpTy)
  /-- Rigid type and row variables bound by the enclosing handler clauses (`Σ`). -/
  rigid       : List Int := []

def isNumericDumpTy : DumpTy → Bool
  | .int | .int64 | .float => true
  | _ => false

def isIntegralDumpTy : DumpTy → Bool
  | .int | .int64 => true
  | _ => false

def isEqPrimDumpTy : DumpTy → Bool
  | .int | .int64 | .float | .bool | .str | .bytes | .unit => true
  | _ => false

def requireAsyncEff (ctx : ValidatorCtx) (op : String) : Except String Unit :=
  if effCoversLabel ctx.activeEff "Async" then .ok ()
  else .error s!"[{ctx.fnName}] channel/async primitive '{op}' requires effect 'Async'"

/-- Exhaustive typed validator for every `PrimOp` in `src/core/ir.rowa` (zero wildcard fallthrough). -/
def checkDumpPrim (ctx : ValidatorCtx) (op : String) (elemTyOpt : Option DumpTy)
    (argTys : List DumpTy) (t : DumpTy) : Except String DumpTy := do
  match op with
  | "runSt" =>
      match argTys with
      | [.arrow [] ret innerEff] =>
          if !dumpTyEq dumpTyFuel ret t then
            .error s!"[{ctx.fnName}] runSt return type mismatch"
          let (innerItems, _) := flattenDumpRow innerEff
          let stRegs := innerItems.filterMap (fun (l, p) =>
              if l == "St" then
                match p with | .region h => some h | _ => none
              else none
            )
          let escaped := stRegs.any (fun h =>
              (!dumpRegionFreeTy dumpTyFuel h ret || !dumpRegionFreeTy dumpTyFuel h t) && !(
                let (outItems, _) := flattenDumpRow ctx.activeEff
                outItems.any (fun (l, p) =>
                    l == "St" && (match p with | .region h' => h' == h | _ => false)
                  )
              )
            )
          if escaped then .error s!"[{ctx.fnName}] runSt Rank-2 region escape detected"
          else .ok ret
      | _ => .error s!"[{ctx.fnName}] runSt expects thunk argument"
  | "refNew" =>
      match argTys, t with
      | [vTy], .ref hTy innerTy =>
          if dumpTyEq dumpTyFuel vTy innerTy then .ok (.ref hTy innerTy)
          else .error s!"[{ctx.fnName}] refNew inner type mismatch"
      | _, _ => .error s!"[{ctx.fnName}] refNew signature mismatch"
  | "refGet" =>
      match argTys with
      | [.ref _ innerTy] =>
          if dumpTyEq dumpTyFuel innerTy t then .ok innerTy
          else .error s!"[{ctx.fnName}] refGet return type mismatch"
      | _ => .error s!"[{ctx.fnName}] refGet expects Ref<h, T>"
  | "refSet" =>
      match argTys with
      | [.ref _ innerTy, vTy] =>
          if dumpTyEq dumpTyFuel innerTy vTy && dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] refSet type mismatch"
      | _ => .error s!"[{ctx.fnName}] refSet expects (Ref<h, T>, T)"
  | "asyncScope" =>
      match argTys with
      | [.arrow [.enumTy "AsyncScope" [hTy]] ret _] =>
          if !dumpTyEq dumpTyFuel ret t then
            .error s!"[{ctx.fnName}] asyncScope return type mismatch"
          match hTy with
          | .region h =>
              if !dumpRegionFreeTy dumpTyFuel h ret || !dumpRegionFreeTy dumpTyFuel h t then
                .error s!"[{ctx.fnName}] asyncScope Rank-2 region escape detected"
              else .ok ret
          | _ => .ok ret
      | _ => .error s!"[{ctx.fnName}] asyncScope expects (AsyncScope<h>) -> T callback"
  | "asyncSpawn" =>
      match argTys, t with
      | [.enumTy "AsyncScope" [h₁], .arrow [] ret _], .enumTy "Task" [h₂, tRet] =>
          if dumpTyEq dumpTyFuel h₁ h₂ && dumpTyEq dumpTyFuel ret tRet then .ok (.enumTy "Task" [h₁, ret])
          else .error s!"[{ctx.fnName}] asyncSpawn Task<h, T> mismatch"
      | _, _ => .error s!"[{ctx.fnName}] asyncSpawn expects (AsyncScope<h>, () -> T)"
  | "asyncAwait" =>
      match argTys with
      | [.enumTy "Task" [_, vTy]] =>
          if dumpTyEq dumpTyFuel vTy t then .ok vTy
          else .error s!"[{ctx.fnName}] asyncAwait return type mismatch"
      | _ => .error s!"[{ctx.fnName}] asyncAwait expects Task<h, T>"
  | "asyncCancel" =>
      match argTys with
      | [.enumTy "Task" [_, _]] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] asyncCancel must return Unit"
      | _ => .error s!"[{ctx.fnName}] asyncCancel expects Task<h, T>"
  | "asyncRaceIndex" =>
      match argTys with
      | [.enumTy "Task" [h₁, _], .enumTy "Task" [h₂, _]] =>
          if dumpTyEq dumpTyFuel h₁ h₂ && dumpTyEq dumpTyFuel t .int then .ok .int
          else .error s!"[{ctx.fnName}] asyncRaceIndex Task region or return mismatch"
      | _ => .error s!"[{ctx.fnName}] asyncRaceIndex expects (Task<h, A>, Task<h, B>)"
  | "asyncSpawnBg" =>
      requireAsyncEff ctx op
      match argTys with
      | [.arrow [] .unit _] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] asyncSpawnBg must return Unit"
      | _ => .error s!"[{ctx.fnName}] asyncSpawnBg expects () -> Unit"
  -- Unified WasmGC Stream<a> & Future<a> channel primitives
  | "streamNew" =>
      requireAsyncEff ctx op
      if !argTys.isEmpty then
        .error s!"[{ctx.fnName}] streamNew takes 0 arguments"
      match t with
      | .record row =>
          match flattenDumpRow row with
          | (_, some _) => .error s!"[{ctx.fnName}] streamNew must return closed pair record"
          | (_, none) =>
              match canonDumpRowFields row with
              | [("_0", .enumTy "Stream" [e₁]), ("_1", .enumTy "StreamWriter" [e₂])] =>
                  if dumpTyEq dumpTyFuel e₁ e₂ then .ok t
                  else .error s!"[{ctx.fnName}] streamNew pair element mismatch"
              | _ => .error s!"[{ctx.fnName}] streamNew must return (Stream<a>, StreamWriter<a>)"
      | _ => .error s!"[{ctx.fnName}] streamNew must return tuple record"
  | "streamReadBytes" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Stream" [el], maxB] =>
          if dumpTyEq dumpTyFuel el .int && dumpTyEq dumpTyFuel maxB .int && dumpTyEq dumpTyFuel t .bytes then .ok .bytes
          else .error s!"[{ctx.fnName}] streamReadBytes signature mismatch"
      | _ => .error s!"[{ctx.fnName}] streamReadBytes expects (Stream<Int>, Int)"
  | "streamWriteBytes" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "StreamWriter" [el], bTy] =>
          if dumpTyEq dumpTyFuel el .int && dumpTyEq dumpTyFuel bTy .bytes && dumpTyEq dumpTyFuel t .int then .ok .int
          else .error s!"[{ctx.fnName}] streamWriteBytes signature mismatch"
      | _ => .error s!"[{ctx.fnName}] streamWriteBytes expects (StreamWriter<Int>, Bytes)"
  | "streamReadOne" =>
      requireAsyncEff ctx op
      match argTys, t with
      | [.enumTy "Stream" [e₁]], .enumTy "Opt" [e₂] =>
          if dumpTyEq dumpTyFuel e₁ e₂ then .ok (.enumTy "Opt" [e₁])
          else .error s!"[{ctx.fnName}] streamReadOne element mismatch"
      | _, _ => .error s!"[{ctx.fnName}] streamReadOne expects Stream<a> -> Opt<a>"
  | "streamWriteOne" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "StreamWriter" [e₁], e₂] =>
          if dumpTyEq dumpTyFuel e₁ e₂ && dumpTyEq dumpTyFuel t .bool then .ok .bool
          else .error s!"[{ctx.fnName}] streamWriteOne signature mismatch"
      | _ => .error s!"[{ctx.fnName}] streamWriteOne expects (StreamWriter<a>, a)"
  | "streamDropReadable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Stream" [_]] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] streamDropReadable must return Unit"
      | _ => .error s!"[{ctx.fnName}] streamDropReadable expects Stream<a>"
  | "streamDropWritable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "StreamWriter" [_]] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] streamDropWritable must return Unit"
      | _ => .error s!"[{ctx.fnName}] streamDropWritable expects StreamWriter<a>"
  | "futureNew" =>
      requireAsyncEff ctx op
      if !argTys.isEmpty then
        .error s!"[{ctx.fnName}] futureNew takes 0 arguments"
      match t with
      | .record row =>
          match flattenDumpRow row with
          | (_, some _) => .error s!"[{ctx.fnName}] futureNew must return closed pair record"
          | (_, none) =>
              match canonDumpRowFields row with
              | [("_0", .enumTy "Future" [e₁]), ("_1", .enumTy "FutureWriter" [e₂])] =>
                  if dumpTyEq dumpTyFuel e₁ e₂ then .ok t
                  else .error s!"[{ctx.fnName}] futureNew pair element mismatch"
              | _ => .error s!"[{ctx.fnName}] futureNew must return (Future<a>, FutureWriter<a>)"
      | _ => .error s!"[{ctx.fnName}] futureNew must return tuple record"
  | "futureAwait" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Future" [e₁]] =>
          if dumpTyEq dumpTyFuel e₁ t then .ok e₁
          else .error s!"[{ctx.fnName}] futureAwait return mismatch"
      | _ => .error s!"[{ctx.fnName}] futureAwait expects Future<a>"
  | "futureWrite" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "FutureWriter" [e₁], e₂] =>
          if dumpTyEq dumpTyFuel e₁ e₂ && dumpTyEq dumpTyFuel t .bool then .ok .bool
          else .error s!"[{ctx.fnName}] futureWrite signature mismatch"
      | _ => .error s!"[{ctx.fnName}] futureWrite expects (FutureWriter<a>, a)"
  | "futureDropReadable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Future" [_]] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] futureDropReadable must return Unit"
      | _ => .error s!"[{ctx.fnName}] futureDropReadable expects Future<a>"
  | "futureDropWritable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "FutureWriter" [_]] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] futureDropWritable must return Unit"
      | _ => .error s!"[{ctx.fnName}] futureDropWritable expects FutureWriter<a>"
  -- Arrays & Bytes & Strings
  | "arrLit" =>
      match t with
      | .array el =>
          let elemOk := match elemTyOpt with
            | some et => dumpTyEq dumpTyFuel et el
            | none => true
          if elemOk && argTys.all (fun aty => dumpTyEq dumpTyFuel aty el) then .ok (.array el)
          else .error s!"[{ctx.fnName}] arrLit element type mismatch"
      | _ => .error s!"[{ctx.fnName}] arrLit must have Array<T> type"
  | "arrGet" =>
      match argTys with
      | [.array el, idxTy] =>
          if dumpTyEq dumpTyFuel idxTy .int && dumpTyEq dumpTyFuel el t then .ok el
          else .error s!"[{ctx.fnName}] arrGet signature mismatch"
      | _ => .error s!"[{ctx.fnName}] arrGet expects (Array<T>, Int)"
  | "arrLen" =>
      match argTys with
      | [.array _] =>
          if dumpTyEq dumpTyFuel t .int then .ok .int
          else .error s!"[{ctx.fnName}] arrLen must return Int"
      | _ => .error s!"[{ctx.fnName}] arrLen expects Array<T>"
  | "arrPush" =>
      match argTys with
      | [.array el, vTy] =>
          if dumpTyEq dumpTyFuel el vTy && dumpTyEq dumpTyFuel (.array el) t then .ok (.array el)
          else .error s!"[{ctx.fnName}] arrPush signature mismatch"
      | _ => .error s!"[{ctx.fnName}] arrPush expects (Array<T>, T)"
  | "arrSet" =>
      match argTys with
      | [.array el, idxTy, vTy] =>
          if dumpTyEq dumpTyFuel idxTy .int && dumpTyEq dumpTyFuel el vTy && dumpTyEq dumpTyFuel (.array el) t then .ok (.array el)
          else .error s!"[{ctx.fnName}] arrSet signature mismatch"
      | _ => .error s!"[{ctx.fnName}] arrSet expects (Array<T>, Int, T)"
  | "bytesFromArray" =>
      if dumpTyListEq dumpTyFuel argTys [.array .int] && dumpTyEq dumpTyFuel t .bytes then .ok .bytes
      else .error s!"[{ctx.fnName}] bytesFromArray signature mismatch"
  | "bytesToArray" =>
      if dumpTyListEq dumpTyFuel argTys [.bytes] && dumpTyEq dumpTyFuel t (.array .int) then .ok (.array .int)
      else .error s!"[{ctx.fnName}] bytesToArray signature mismatch"
  | "bytesLen" =>
      if dumpTyListEq dumpTyFuel argTys [.bytes] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] bytesLen signature mismatch"
  | "bytesGet" =>
      if dumpTyListEq dumpTyFuel argTys [.bytes, .int] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] bytesGet signature mismatch"
  | "strToBytes" =>
      if dumpTyListEq dumpTyFuel argTys [.str] && dumpTyEq dumpTyFuel t .bytes then .ok .bytes
      else .error s!"[{ctx.fnName}] strToBytes signature mismatch"
  | "bytesToStr" =>
      if dumpTyListEq dumpTyFuel argTys [.bytes] && dumpTyEq dumpTyFuel t .str then .ok .str
      else .error s!"[{ctx.fnName}] bytesToStr signature mismatch"
  | "strLen" =>
      if dumpTyListEq dumpTyFuel argTys [.str] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] strLen signature mismatch"
  | "strEq" =>
      if dumpTyListEq dumpTyFuel argTys [.str, .str] && dumpTyEq dumpTyFuel t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] strEq signature mismatch"
  | "strByteAt" =>
      if dumpTyListEq dumpTyFuel argTys [.str, .int] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] strByteAt signature mismatch"
  | "strSlice" =>
      if dumpTyListEq dumpTyFuel argTys [.str, .int, .int] && dumpTyEq dumpTyFuel t .str then .ok .str
      else .error s!"[{ctx.fnName}] strSlice signature mismatch"
  | "strFromByte" =>
      if dumpTyListEq dumpTyFuel argTys [.int] && dumpTyEq dumpTyFuel t .str then .ok .str
      else .error s!"[{ctx.fnName}] strFromByte signature mismatch"
  | "strConcat" =>
      if dumpTyListEq dumpTyFuel argTys [.str, .str] && dumpTyEq dumpTyFuel t .str then .ok .str
      else .error s!"[{ctx.fnName}] strConcat signature mismatch"
  -- Numeric conversions, unary & binary arithmetic/comparison/logical ops
  | "intToStr" =>
      if dumpTyListEq dumpTyFuel argTys [.int] && dumpTyEq dumpTyFuel t .str then .ok .str
      else .error s!"[{ctx.fnName}] intToStr signature mismatch"
  | "int64ToStr" =>
      if dumpTyListEq dumpTyFuel argTys [.int64] && dumpTyEq dumpTyFuel t .str then .ok .str
      else .error s!"[{ctx.fnName}] int64ToStr signature mismatch"
  | "intToInt64" =>
      if dumpTyListEq dumpTyFuel argTys [.int] && dumpTyEq dumpTyFuel t .int64 then .ok .int64
      else .error s!"[{ctx.fnName}] intToInt64 signature mismatch"
  | "int64ToInt" =>
      if dumpTyListEq dumpTyFuel argTys [.int64] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] int64ToInt signature mismatch"
  | "intToFloat" =>
      if dumpTyListEq dumpTyFuel argTys [.int] && dumpTyEq dumpTyFuel t .float then .ok .float
      else .error s!"[{ctx.fnName}] intToFloat signature mismatch"
  | "int64ToFloat" =>
      if dumpTyListEq dumpTyFuel argTys [.int64] && dumpTyEq dumpTyFuel t .float then .ok .float
      else .error s!"[{ctx.fnName}] int64ToFloat signature mismatch"
  | "floatToInt" =>
      if dumpTyListEq dumpTyFuel argTys [.float] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] floatToInt signature mismatch"
  | "floatToInt64" =>
      if dumpTyListEq dumpTyFuel argTys [.float] && dumpTyEq dumpTyFuel t .int64 then .ok .int64
      else .error s!"[{ctx.fnName}] floatToInt64 signature mismatch"
  | "floatToBits" =>
      if dumpTyListEq dumpTyFuel argTys [.float] && dumpTyEq dumpTyFuel t .int64 then .ok .int64
      else .error s!"[{ctx.fnName}] floatToBits signature mismatch"
  | "floatFromBits" =>
      if dumpTyListEq dumpTyFuel argTys [.int64] && dumpTyEq dumpTyFuel t .float then .ok .float
      else .error s!"[{ctx.fnName}] floatFromBits signature mismatch"
  | "floatAbs" | "floatSqrt" | "floatFloor" | "floatCeil" | "floatTrunc" =>
      if dumpTyListEq dumpTyFuel argTys [.float] && dumpTyEq dumpTyFuel t .float then .ok .float
      else .error s!"[{ctx.fnName}] {op} signature mismatch"
  | "neg" =>
      match argTys with
      | [a] =>
          if isNumericDumpTy a && dumpTyEq dumpTyFuel a t then .ok a
          else .error s!"[{ctx.fnName}] neg type mismatch"
      | _ => .error s!"[{ctx.fnName}] neg arity mismatch"
  | "not" =>
      if dumpTyListEq dumpTyFuel argTys [.bool] && dumpTyEq dumpTyFuel t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] not expects Bool"
  | "and" | "or" =>
      if dumpTyListEq dumpTyFuel argTys [.bool, .bool] && dumpTyEq dumpTyFuel t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] {op} expects (Bool, Bool) -> Bool"
  | "add" | "sub" | "mul" | "div" =>
      match argTys with
      | [a, b] =>
          if isNumericDumpTy a && dumpTyEq dumpTyFuel a b && dumpTyEq dumpTyFuel a t then .ok a
          else .error s!"[{ctx.fnName}] {op} numeric operand mismatch"
      | _ => .error s!"[{ctx.fnName}] {op} expects 2 numeric arguments"
  | "mod" | "bitAnd" | "bitOr" | "bitXor" | "shl" | "shrU" =>
      match argTys with
      | [a, b] =>
          if isIntegralDumpTy a && dumpTyEq dumpTyFuel a b && dumpTyEq dumpTyFuel a t then .ok a
          else .error s!"[{ctx.fnName}] {op} integral operand mismatch"
      | _ => .error s!"[{ctx.fnName}] {op} expects 2 integral arguments"
  | "lt" | "le" | "gt" | "ge" =>
      match argTys with
      | [a, b] =>
          if isNumericDumpTy a && dumpTyEq dumpTyFuel a b && dumpTyEq dumpTyFuel t .bool then .ok .bool
          else .error s!"[{ctx.fnName}] {op} numeric comparison operand mismatch"
      | _ => .error s!"[{ctx.fnName}] {op} expects 2 numeric arguments"
  | "eq" | "neq" =>
      match argTys with
      | [a, b] =>
          if isEqPrimDumpTy a && dumpTyEq dumpTyFuel a b && dumpTyEq dumpTyFuel t .bool then .ok .bool
          else .error s!"[{ctx.fnName}] {op} scalar equality operand mismatch"
      | _ => .error s!"[{ctx.fnName}] {op} expects 2 scalar arguments"
  | other =>
      .error s!"[{ctx.fnName}] unknown PrimOp '{other}'"

end Rowa.Check
