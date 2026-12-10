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

def requireAsyncEff (ctx : ValidatorCtx) (op : String) : Except String Unit :=
  if effCoversLabel ctx.activeEff "Async" then .ok ()
  else .error s!"[{ctx.fnName}] channel/async primitive '{op}' requires effect 'Async'"

/-- Exhaustive typed validator for every `PrimOp` in `src/core/ir.rowa` (zero wildcard fallthrough). -/
def checkDumpPrim (ctx : ValidatorCtx) (op : String) (elemTyOpt : Option DumpTy)
    (argTys : List DumpTy) (t : DumpTy) : Except String DumpTy := do
  match op with
  | "__rt_run_st" =>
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
  | "__rt_run_st_array" =>
      match argTys, t with
      | [.arrow [] (.enumTy "WasmArray" [hTy, el₁]) innerEff], .array el₂ =>
          if !dumpTyEq dumpTyFuel el₁ el₂ then
            .error s!"[{ctx.fnName}] __rt_run_st_array element type mismatch"
          let escaped := match hTy with
            | .region h => !dumpRegionFreeTy dumpTyFuel h el₂ || !dumpRegionFreeTy dumpTyFuel h t
            | _ => false
          let (innerItems, tailOpt) := flattenDumpRow innerEff
          let onlySt := tailOpt.isNone && innerItems.all (fun (l, p) => l == "St" && dumpTyEq dumpTyFuel p hTy)
          if escaped then .error s!"[{ctx.fnName}] __rt_run_st_array Rank-2 region escape detected"
          else if !onlySt then .error s!"[{ctx.fnName}] __rt_run_st_array thunk must have closed St<h> effect row"
          else .ok (.array el₁)
      | _, _ => .error s!"[{ctx.fnName}] __rt_run_st_array expects () -> WasmArray<h, T> / \{St<h>}"
  | "__rt_run_st_i8_array" =>
      match argTys with
      | [.arrow [] (.enumTy "WasmI8Array" [hTy]) innerEff] =>
          if !dumpTyEq dumpTyFuel t .bytes then
            .error s!"[{ctx.fnName}] __rt_run_st_i8_array must return Bytes"
          let (innerItems, tailOpt) := flattenDumpRow innerEff
          let onlySt := tailOpt.isNone && innerItems.all (fun (l, p) => l == "St" && dumpTyEq dumpTyFuel p hTy)
          if !onlySt then .error s!"[{ctx.fnName}] __rt_run_st_i8_array thunk must have closed St<h> effect row"
          else .ok .bytes
      | _ => .error s!"[{ctx.fnName}] __rt_run_st_i8_array expects () -> WasmI8Array<h> / \{St<h>}"
  | "__wasm_struct_new_ref" =>
      match argTys, t with
      | [vTy], .ref hTy innerTy =>
          if dumpTyEq dumpTyFuel vTy innerTy then .ok (.ref hTy innerTy)
          else .error s!"[{ctx.fnName}] __wasm_struct_new_ref inner type mismatch"
      | _, _ => .error s!"[{ctx.fnName}] __wasm_struct_new_ref signature mismatch"
  | "__wasm_struct_get_ref" =>
      match argTys with
      | [.ref _ innerTy] =>
          if dumpTyEq dumpTyFuel innerTy t then .ok innerTy
          else .error s!"[{ctx.fnName}] __wasm_struct_get_ref return type mismatch"
      | _ => .error s!"[{ctx.fnName}] __wasm_struct_get_ref expects Ref<h, T>"
  | "__wasm_struct_set_ref" =>
      match argTys with
      | [.ref _ innerTy, vTy] =>
          if dumpTyEq dumpTyFuel innerTy vTy && dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] __wasm_struct_set_ref type mismatch"
      | _ => .error s!"[{ctx.fnName}] __wasm_struct_set_ref expects (Ref<h, T>, T)"
  | "__rt_async_scope" =>
      match argTys with
      | [.arrow [.enumTy "AsyncScope" [hTy]] ret _] =>
          if !dumpTyEq dumpTyFuel ret t then
            .error s!"[{ctx.fnName}] __rt_async_scope return type mismatch"
          match hTy with
          | .region h =>
              if !dumpRegionFreeTy dumpTyFuel h ret || !dumpRegionFreeTy dumpTyFuel h t then
                .error s!"[{ctx.fnName}] __rt_async_scope Rank-2 region escape detected"
              else .ok ret
          | _ => .ok ret
      | _ => .error s!"[{ctx.fnName}] __rt_async_scope expects (AsyncScope<h>) -> T callback"
  | "__rt_task_spawn" =>
      match argTys, t with
      | [.enumTy "AsyncScope" [h₁], .arrow [] ret _], .enumTy "Task" [h₂, tRet] =>
          if dumpTyEq dumpTyFuel h₁ h₂ && dumpTyEq dumpTyFuel ret tRet then .ok (.enumTy "Task" [h₁, ret])
          else .error s!"[{ctx.fnName}] __rt_task_spawn Task<h, T> mismatch"
      | _, _ => .error s!"[{ctx.fnName}] __rt_task_spawn expects (AsyncScope<h>, () -> T)"
  | "__rt_task_await" =>
      match argTys with
      | [.enumTy "Task" [_, vTy]] =>
          if dumpTyEq dumpTyFuel vTy t then .ok vTy
          else .error s!"[{ctx.fnName}] __rt_task_await return type mismatch"
      | _ => .error s!"[{ctx.fnName}] __rt_task_await expects Task<h, T>"
  | "__rt_task_cancel" =>
      match argTys with
      | [.enumTy "Task" [_, _]] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] __rt_task_cancel must return Unit"
      | _ => .error s!"[{ctx.fnName}] __rt_task_cancel expects Task<h, T>"
  | "__rt_task_race_index" =>
      match argTys with
      | [.enumTy "Task" [h₁, _], .enumTy "Task" [h₂, _]] =>
          if dumpTyEq dumpTyFuel h₁ h₂ && dumpTyEq dumpTyFuel t .int then .ok .int
          else .error s!"[{ctx.fnName}] __rt_task_race_index Task region or return mismatch"
      | _ => .error s!"[{ctx.fnName}] __rt_task_race_index expects (Task<h, A>, Task<h, B>)"
  | "__rt_fiber_spawn_bg" =>
      requireAsyncEff ctx op
      match argTys with
      | [.arrow [] .unit _] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] __rt_fiber_spawn_bg must return Unit"
      | _ => .error s!"[{ctx.fnName}] __rt_fiber_spawn_bg expects () -> Unit"
  -- Unified WasmGC Stream<a> & Future<a> channel primitives
  | "__cm_stream_new" =>
      requireAsyncEff ctx op
      if !argTys.isEmpty then
        .error s!"[{ctx.fnName}] __cm_stream_new takes 0 arguments"
      match t with
      | .record row =>
          match flattenDumpRow row with
          | (_, some _) => .error s!"[{ctx.fnName}] __cm_stream_new must return closed pair record"
          | (_, none) =>
              match canonDumpRowFields row with
              | [("_0", .enumTy "Stream" [e₁]), ("_1", .enumTy "StreamWriter" [e₂])] =>
                  if dumpTyEq dumpTyFuel e₁ e₂ then .ok t
                  else .error s!"[{ctx.fnName}] __cm_stream_new pair element mismatch"
              | _ => .error s!"[{ctx.fnName}] __cm_stream_new must return (Stream<a>, StreamWriter<a>)"
      | _ => .error s!"[{ctx.fnName}] __cm_stream_new must return tuple record"
  | "__cm_stream_read_bytes" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Stream" [el], maxB] =>
          if dumpTyEq dumpTyFuel el .int && dumpTyEq dumpTyFuel maxB .int && dumpTyEq dumpTyFuel t .bytes then .ok .bytes
          else .error s!"[{ctx.fnName}] __cm_stream_read_bytes signature mismatch"
      | _ => .error s!"[{ctx.fnName}] __cm_stream_read_bytes expects (Stream<Int>, Int)"
  | "__cm_stream_write_bytes" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "StreamWriter" [el], bTy] =>
          if dumpTyEq dumpTyFuel el .int && dumpTyEq dumpTyFuel bTy .bytes && dumpTyEq dumpTyFuel t .int then .ok .int
          else .error s!"[{ctx.fnName}] __cm_stream_write_bytes signature mismatch"
      | _ => .error s!"[{ctx.fnName}] __cm_stream_write_bytes expects (StreamWriter<Int>, Bytes)"
  | "__cm_stream_read_one" =>
      requireAsyncEff ctx op
      match argTys, t with
      | [.enumTy "Stream" [e₁]], .enumTy "Opt" [e₂] =>
          if dumpTyEq dumpTyFuel e₁ e₂ then .ok (.enumTy "Opt" [e₁])
          else .error s!"[{ctx.fnName}] __cm_stream_read_one element mismatch"
      | _, _ => .error s!"[{ctx.fnName}] __cm_stream_read_one expects Stream<a> -> Opt<a>"
  | "__cm_stream_write_one" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "StreamWriter" [e₁], e₂] =>
          if dumpTyEq dumpTyFuel e₁ e₂ && dumpTyEq dumpTyFuel t .bool then .ok .bool
          else .error s!"[{ctx.fnName}] __cm_stream_write_one signature mismatch"
      | _ => .error s!"[{ctx.fnName}] __cm_stream_write_one expects (StreamWriter<a>, a)"
  | "__cm_stream_drop_readable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Stream" [_]] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] __cm_stream_drop_readable must return Unit"
      | _ => .error s!"[{ctx.fnName}] __cm_stream_drop_readable expects Stream<a>"
  | "__cm_stream_drop_writable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "StreamWriter" [_]] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] __cm_stream_drop_writable must return Unit"
      | _ => .error s!"[{ctx.fnName}] __cm_stream_drop_writable expects StreamWriter<a>"
  | "__cm_future_new" =>
      requireAsyncEff ctx op
      if !argTys.isEmpty then
        .error s!"[{ctx.fnName}] __cm_future_new takes 0 arguments"
      match t with
      | .record row =>
          match flattenDumpRow row with
          | (_, some _) => .error s!"[{ctx.fnName}] __cm_future_new must return closed pair record"
          | (_, none) =>
              match canonDumpRowFields row with
              | [("_0", .enumTy "Future" [e₁]), ("_1", .enumTy "FutureWriter" [e₂])] =>
                  if dumpTyEq dumpTyFuel e₁ e₂ then .ok t
                  else .error s!"[{ctx.fnName}] __cm_future_new pair element mismatch"
              | _ => .error s!"[{ctx.fnName}] __cm_future_new must return (Future<a>, FutureWriter<a>)"
      | _ => .error s!"[{ctx.fnName}] __cm_future_new must return tuple record"
  | "__cm_future_read" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Future" [e₁]] =>
          if dumpTyEq dumpTyFuel e₁ t then .ok e₁
          else .error s!"[{ctx.fnName}] __cm_future_read return mismatch"
      | _ => .error s!"[{ctx.fnName}] __cm_future_read expects Future<a>"
  | "__cm_future_write" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "FutureWriter" [e₁], e₂] =>
          if dumpTyEq dumpTyFuel e₁ e₂ && dumpTyEq dumpTyFuel t .bool then .ok .bool
          else .error s!"[{ctx.fnName}] __cm_future_write signature mismatch"
      | _ => .error s!"[{ctx.fnName}] __cm_future_write expects (FutureWriter<a>, a)"
  | "__cm_future_drop_readable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "Future" [_]] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] __cm_future_drop_readable must return Unit"
      | _ => .error s!"[{ctx.fnName}] __cm_future_drop_readable expects Future<a>"
  | "__cm_future_drop_writable" =>
      requireAsyncEff ctx op
      match argTys with
      | [.enumTy "FutureWriter" [_]] =>
          if dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] __cm_future_drop_writable must return Unit"
      | _ => .error s!"[{ctx.fnName}] __cm_future_drop_writable expects FutureWriter<a>"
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
  | "__wasm_array_get" =>
      match argTys with
      | [.array el, idxTy] =>
          if dumpTyEq dumpTyFuel idxTy .int && dumpTyEq dumpTyFuel el t then .ok el
          else .error s!"[{ctx.fnName}] __wasm_array_get signature mismatch"
      | _ => .error s!"[{ctx.fnName}] __wasm_array_get expects (Array<T>, Int)"
  | "__wasm_array_len" =>
      match argTys with
      | [.array _] =>
          if dumpTyEq dumpTyFuel t .int then .ok .int
          else .error s!"[{ctx.fnName}] __wasm_array_len must return Int"
      | _ => .error s!"[{ctx.fnName}] __wasm_array_len expects Array<T>"
  | "__wasm_array_new_default" =>
      match argTys, t with
      | [lenTy], .enumTy "WasmArray" [_, _] =>
          if dumpTyEq dumpTyFuel lenTy .int then .ok t
          else .error s!"[{ctx.fnName}] __wasm_array_new_default length must be Int"
      | _, _ => .error s!"[{ctx.fnName}] __wasm_array_new_default signature mismatch"
  | "__wasm_array_set" =>
      match argTys with
      | [.enumTy "WasmArray" [_, el], idxTy, vTy] =>
          if dumpTyEq dumpTyFuel idxTy .int && dumpTyEq dumpTyFuel el vTy && dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] __wasm_array_set signature mismatch"
      | _ => .error s!"[{ctx.fnName}] __wasm_array_set expects (WasmArray<h, T>, Int, T)"
  | "__wasm_array_copy" =>
      match argTys with
      | [.enumTy "WasmArray" [_, el₁], dstOff, .array el₂, srcOff, cnt] =>
          if dumpTyEq dumpTyFuel el₁ el₂ &&
             dumpTyEq dumpTyFuel dstOff .int &&
             dumpTyEq dumpTyFuel srcOff .int &&
             dumpTyEq dumpTyFuel cnt .int &&
             dumpTyEq dumpTyFuel t .unit then .ok .unit
          else .error s!"[{ctx.fnName}] __wasm_array_copy signature mismatch"
      | _ => .error s!"[{ctx.fnName}] __wasm_array_copy expects (WasmArray<h, T>, Int, Array<T>, Int, Int)"
  | "__wasm_i8_array_new_default" =>
      match argTys, t with
      | [lenTy], .enumTy "WasmI8Array" [_] =>
          if dumpTyEq dumpTyFuel lenTy .int then .ok t
          else .error s!"[{ctx.fnName}] __wasm_i8_array_new_default length must be Int"
      | _, _ => .error s!"[{ctx.fnName}] __wasm_i8_array_new_default signature mismatch"
  | "__wasm_i8_array_set" =>
      if (match argTys with
          | [.enumTy "WasmI8Array" [_], idxTy, bTy] =>
              dumpTyEq dumpTyFuel idxTy .int && dumpTyEq dumpTyFuel bTy .int && dumpTyEq dumpTyFuel t .unit
          | _ => false) then .ok .unit
      else .error s!"[{ctx.fnName}] __wasm_i8_array_set expects (WasmI8Array<h>, Int, Int)"
  | "__wasm_i8_array_copy" =>
      if (match argTys with
          | [.enumTy "WasmI8Array" [_], dstOff, srcTy, srcOff, cnt] =>
              dumpTyEq dumpTyFuel dstOff .int &&
              dumpTyEq dumpTyFuel srcTy .bytes &&
              dumpTyEq dumpTyFuel srcOff .int &&
              dumpTyEq dumpTyFuel cnt .int &&
              dumpTyEq dumpTyFuel t .unit
          | _ => false) then .ok .unit
      else .error s!"[{ctx.fnName}] __wasm_i8_array_copy expects (WasmI8Array<h>, Int, Bytes, Int, Int)"
  | "__wasm_i8_array_len" =>
      if dumpTyListEq dumpTyFuel argTys [.bytes] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] __wasm_i8_array_len signature mismatch"
  | "__wasm_i8_array_get_u" =>
      if dumpTyListEq dumpTyFuel argTys [.bytes, .int] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] __wasm_i8_array_get_u signature mismatch"
  | "__rt_str_to_bytes" =>
      if dumpTyListEq dumpTyFuel argTys [.str] && dumpTyEq dumpTyFuel t .bytes then .ok .bytes
      else .error s!"[{ctx.fnName}] __rt_str_to_bytes signature mismatch"
  | "__rt_bytes_to_str" =>
      if dumpTyListEq dumpTyFuel argTys [.bytes] && dumpTyEq dumpTyFuel t .str then .ok .str
      else .error s!"[{ctx.fnName}] __rt_bytes_to_str signature mismatch"
  | "__rt_str_concat" =>
      if dumpTyListEq dumpTyFuel argTys [.str, .str] && dumpTyEq dumpTyFuel t .str then .ok .str
      else .error s!"[{ctx.fnName}] __rt_str_concat signature mismatch"
  | "__rt_str_eq" =>
      if dumpTyListEq dumpTyFuel argTys [.str, .str] && dumpTyEq dumpTyFuel t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] __rt_str_eq signature mismatch"
  | "__rt_bytes_eq" =>
      if dumpTyListEq dumpTyFuel argTys [.bytes, .bytes] && dumpTyEq dumpTyFuel t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] __rt_bytes_eq signature mismatch"
  | "__wasm_i32_add" | "__wasm_i32_sub" | "__wasm_i32_mul" | "__wasm_i32_div_s" | "__wasm_i32_rem_s"
  | "__wasm_i32_and" | "__wasm_i32_or" | "__wasm_i32_xor"
  | "__wasm_i32_shl" | "__wasm_i32_shr_s" | "__wasm_i32_shr_u" =>
      if dumpTyListEq dumpTyFuel argTys [.int, .int] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] {op} signature mismatch"
  | "__wasm_i32_eq" | "__wasm_i32_lt_s" | "__wasm_i32_le_s" | "__wasm_i32_gt_s" | "__wasm_i32_ge_s" =>
      if dumpTyListEq dumpTyFuel argTys [.int, .int] && dumpTyEq dumpTyFuel t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] {op} signature mismatch"
  | "__wasm_i32_eqz" =>
      if dumpTyListEq dumpTyFuel argTys [.bool] && dumpTyEq dumpTyFuel t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] __wasm_i32_eqz signature mismatch"
  | "__wasm_i64_add" | "__wasm_i64_sub" | "__wasm_i64_mul" | "__wasm_i64_div_s" | "__wasm_i64_rem_s"
  | "__wasm_i64_and" | "__wasm_i64_or" | "__wasm_i64_xor"
  | "__wasm_i64_shl" | "__wasm_i64_shr_s" | "__wasm_i64_shr_u" =>
      if dumpTyListEq dumpTyFuel argTys [.int64, .int64] && dumpTyEq dumpTyFuel t .int64 then .ok .int64
      else .error s!"[{ctx.fnName}] {op} signature mismatch"
  | "__wasm_i64_eq" | "__wasm_i64_lt_s" | "__wasm_i64_le_s" | "__wasm_i64_gt_s" | "__wasm_i64_ge_s" =>
      if dumpTyListEq dumpTyFuel argTys [.int64, .int64] && dumpTyEq dumpTyFuel t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] {op} signature mismatch"
  | "__wasm_f64_add" | "__wasm_f64_sub" | "__wasm_f64_mul" | "__wasm_f64_div" =>
      if dumpTyListEq dumpTyFuel argTys [.float, .float] && dumpTyEq dumpTyFuel t .float then .ok .float
      else .error s!"[{ctx.fnName}] {op} signature mismatch"
  | "__wasm_f64_eq" | "__wasm_f64_lt" | "__wasm_f64_le" | "__wasm_f64_gt" | "__wasm_f64_ge" =>
      if dumpTyListEq dumpTyFuel argTys [.float, .float] && dumpTyEq dumpTyFuel t .bool then .ok .bool
      else .error s!"[{ctx.fnName}] {op} signature mismatch"
  -- Numeric conversions, unary & binary arithmetic/comparison/logical ops
  | "__wasm_i64_extend_i32_s" =>
      if dumpTyListEq dumpTyFuel argTys [.int] && dumpTyEq dumpTyFuel t .int64 then .ok .int64
      else .error s!"[{ctx.fnName}] __wasm_i64_extend_i32_s signature mismatch"
  | "__wasm_i32_wrap_i64" =>
      if dumpTyListEq dumpTyFuel argTys [.int64] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] __wasm_i32_wrap_i64 signature mismatch"
  | "__wasm_f64_convert_i32_s" =>
      if dumpTyListEq dumpTyFuel argTys [.int] && dumpTyEq dumpTyFuel t .float then .ok .float
      else .error s!"[{ctx.fnName}] __wasm_f64_convert_i32_s signature mismatch"
  | "__wasm_f64_convert_i64_s" =>
      if dumpTyListEq dumpTyFuel argTys [.int64] && dumpTyEq dumpTyFuel t .float then .ok .float
      else .error s!"[{ctx.fnName}] __wasm_f64_convert_i64_s signature mismatch"
  | "__wasm_i32_trunc_sat_f64_s" =>
      if dumpTyListEq dumpTyFuel argTys [.float] && dumpTyEq dumpTyFuel t .int then .ok .int
      else .error s!"[{ctx.fnName}] __wasm_i32_trunc_sat_f64_s signature mismatch"
  | "__wasm_i64_trunc_sat_f64_s" =>
      if dumpTyListEq dumpTyFuel argTys [.float] && dumpTyEq dumpTyFuel t .int64 then .ok .int64
      else .error s!"[{ctx.fnName}] __wasm_i64_trunc_sat_f64_s signature mismatch"
  | "__wasm_i64_reinterpret_f64" =>
      if dumpTyListEq dumpTyFuel argTys [.float] && dumpTyEq dumpTyFuel t .int64 then .ok .int64
      else .error s!"[{ctx.fnName}] __wasm_i64_reinterpret_f64 signature mismatch"
  | "__wasm_f64_reinterpret_i64" =>
      if dumpTyListEq dumpTyFuel argTys [.int64] && dumpTyEq dumpTyFuel t .float then .ok .float
      else .error s!"[{ctx.fnName}] __wasm_f64_reinterpret_i64 signature mismatch"
  | "__wasm_f64_neg" | "__wasm_f64_abs" | "__wasm_f64_sqrt" | "__wasm_f64_floor" | "__wasm_f64_ceil" | "__wasm_f64_trunc" =>
      if dumpTyListEq dumpTyFuel argTys [.float] && dumpTyEq dumpTyFuel t .float then .ok .float
      else .error s!"[{ctx.fnName}] {op} signature mismatch"
  | other =>
      .error s!"[{ctx.fnName}] unknown PrimOp '{other}'"

end Rowa.Check
