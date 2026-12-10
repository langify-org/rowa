import Bridge

/-!
# Reference Core IR Freer-Monad Delimited-Continuation Evaluator (`Eval.lean`)

Executes `rowac dump-core` programs directly in Lean 4 as an independent semantic oracle for
differential conformance testing (`checks.conformance`) against `rowac` + Wasmtime:
- 32-bit `Int32` / 64-bit `Int64` / IEEE `Float` / `Bool` / UTF-8 `String` / `Bytes` / `Array`
- Scoped structural records, open variants, nominal algebraic data types, and rich pattern matching
- Strictly-positive Freer-Monad interaction tree (`Outcome`) supporting lexically-scoped deep
  delimited algebraic effect handlers (0-shot abort, 1-shot, multi-shot, nested forwarding, and
  first-class reified continuations captured in closures such as cooperative coroutines)
- Prompt-depth-aware lexical `let mut` (branch-isolated inside multi-shot `handle`, persistent outside)
  alongside persistent `runSt` / `Ref` heap cells.
-/

namespace Rowa.Eval

open Rowa.Bridge

inductive Val where
  | int     (v : Int32)
  | int64   (v : Int64)
  | float   (v : Float)
  | bool    (v : Bool)
  | str     (v : ByteArray)
  | bytes   (v : ByteArray)
  | unit
  | arr     (elems : Array Val)
  | recVal  (fields : List (String × Val))
  | varVal  (ctor : String) (payload : Val)
  | enumVal (enumName ctor : String) (args : List Val)
  | refVal  (addr : Nat)
  | rawArr  (addr : Nat)
  | rawBytes (addr : Nat)
  | fnRef   (name : String)
  | clos    (params : List String) (body : DumpExpr)
            (locals : List (String × Val)) (muts : List (String × Nat))
            (resumeId : Option Nat)
  deriving Inhabited

structure EvalStore where
  heap       : Array Val
  mutCells   : Array (Nat × Val)
  nextPrompt : Nat
  deriving Inhabited

structure EvalEnv where
  locals    : List (String × Val)
  muts      : List (String × Nat)
  curPrompt : Nat
  resumeId  : Option Nat

structure HandlerData where
  outerEnv : EvalEnv
  pid      : Nat
  handled  : List String
  clauses  : List DumpClause

/-- Strictly-positive Freer-Monad interaction tree for deep algebraic effects & reified continuations. -/
inductive Outcome where
  | done         (v : Val) (st : EvalStore)
  | eff          (ef op : String) (depth : Nat) (args : List Val) (st : EvalStore)
                 (k : Val → EvalStore → Except String Outcome)
  | invokeCont   (rid : Nat) (arg : Val) (st : EvalStore)
                 (k : Val → EvalStore → Except String Outcome)
  | underHandler (h : HandlerData) (inner : Outcome)
                 (k : Val → EvalStore → Except String Outcome)
  | underMask    (maskedEff : String) (inner : Outcome)
                 (k : Val → EvalStore → Except String Outcome)
  | restoreMuts  (pid : Nat) (saved : List (Nat × Nat × Val)) (inner : Outcome)
                 (k : Val → EvalStore → Except String Outcome)

abbrev EvalM := Except String Outcome

def bindOutcome (fuel : Nat) (m : EvalM) (f : Val → EvalStore → EvalM) : EvalM :=
  match fuel with
  | 0 => .error "bindOutcome: fuel exhausted"
  | fuel' + 1 => do
      match ← m with
      | .done v st => f v st
      | .eff ef op depth args st k =>
          .ok (.eff ef op depth args st (fun rVal st' => bindOutcome fuel' (k rVal st') f))
      | .invokeCont rid arg st k =>
          .ok (.invokeCont rid arg st (fun rVal st' => bindOutcome fuel' (k rVal st') f))
      | .underHandler h inner k =>
          .ok (.underHandler h inner (fun rVal st' => bindOutcome fuel' (k rVal st') f))
      | .underMask maskedEff inner k =>
          .ok (.underMask maskedEff inner (fun rVal st' => bindOutcome fuel' (k rVal st') f))
      | .restoreMuts pid saved inner k =>
          .ok (.restoreMuts pid saved inner (fun rVal st' => bindOutcome fuel' (k rVal st') f))

private def parseFloatStr (s : String) : Float :=
  let parts := s.splitOn "e"
  let (mantStr, exp10) : String × Int :=
    match parts with
    | [m, e] => (m, e.toInt?.getD 0)
    | _ =>
        match s.splitOn "E" with
        | [m, e] => (m, e.toInt?.getD 0)
        | _ => (s, 0)
  let neg := mantStr.startsWith "-"
  let unsigned : String := if neg then (mantStr.drop 1).toString else mantStr
  let (intPart, fracPart) :=
    match unsigned.splitOn "." with
    | [i, f] => (i, f)
    | [i] => (i, "")
    | _ => ("0", "")
  let digits := intPart ++ fracPart
  let rawNat := digits.toNat?.getD 0
  let netExp : Int := exp10 - (Int.ofNat fracPart.length)
  let base := Float.ofNat rawNat
  let scaled :=
    if netExp >= 0 then
      base * (Float.pow 10.0 (Float.ofNat netExp.toNat))
    else
      base / (Float.pow 10.0 (Float.ofNat (-netExp).toNat))
  if neg then -scaled else scaled

private def trimRightZerosStr (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile (· == '0')).reverse)

private def formatFloatRowa (x : Float) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then (if x < 0.0 then "-Infinity" else "Infinity")
  else
    let s := x.toString
    match s.splitOn "." with
    | [ip, fp] =>
        let trimmed := trimRightZerosStr fp
        let fp' := if trimmed.isEmpty then "0" else trimmed
        s!"{ip}.{fp'}"
    | _ => s

def valHeadKey : Val → Option String
  | .int _ => some "Int"
  | .int64 _ => some "Int64"
  | .float _ => some "Float"
  | .bool _ => some "Bool"
  | .str _ => some "String"
  | .bytes _ => some "Bytes"
  | .unit => some "Unit"
  | .arr _ => some "Array"
  | .enumVal en _ _ => some en
  | _ => none

def valEqPure (fuel : Nat) (v₁ v₂ : Val) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
      match v₁, v₂ with
      | .int a, .int b => a == b
      | .int64 a, .int64 b => a == b
      | .float a, .float b => a == b
      | .bool a, .bool b => a == b
      | .str a, .str b => a == b
      | .bytes a, .bytes b => a == b
      | .unit, .unit => true
      | .arr xs, .arr ys =>
          xs.size == ys.size &&
            (xs.toList.zip ys.toList).all (fun (x, y) => valEqPure fuel' x y)
      | .recVal fs₁, .recVal fs₂ =>
          let s₁ := fs₁.mergeSort (fun a b => a.1 < b.1)
          let s₂ := fs₂.mergeSort (fun a b => a.1 < b.1)
          s₁.length == s₂.length &&
            (s₁.zip s₂).all (fun ((l₁, x), (l₂, y)) => l₁ == l₂ && valEqPure fuel' x y)
      | .varVal c₁ p₁, .varVal c₂ p₂ => c₁ == c₂ && valEqPure fuel' p₁ p₂
      | .enumVal e₁ c₁ as₁, .enumVal e₂ c₂ as₂ =>
          e₁ == e₂ && c₁ == c₂ && as₁.length == as₂.length &&
            (as₁.zip as₂).all (fun (x, y) => valEqPure fuel' x y)
      | _, _ => false

private def cmpByteLists : List UInt8 → List UInt8 → Int32
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: at_, b :: bt =>
      if a < b then -1 else if a > b then 1 else cmpByteLists at_ bt

mutual
  def valCmpArr (fuel : Nat) : List Val → List Val → Int32
    | [], [] => 0
    | [], _ :: _ => -1
    | _ :: _, [] => 1
    | x :: xt, y :: yt =>
        match fuel with
        | 0 => 0
        | fuel' + 1 =>
            let c := valCmpPure fuel' x y
            if c != 0 then c else valCmpArr fuel' xt yt

  def valCmpRec (fuel : Nat) : List (String × Val) → List (String × Val) → Int32
    | (_, x) :: xt, (_, y) :: yt =>
        match fuel with
        | 0 => 0
        | fuel' + 1 =>
            let c := valCmpPure fuel' x y
            if c != 0 then c else valCmpRec fuel' xt yt
    | _, _ => 0

  def valCmpPure (fuel : Nat) (v₁ v₂ : Val) : Int32 :=
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
        match v₁, v₂ with
        | .int a, .int b => if a < b then -1 else if a > b then 1 else 0
        | .int64 a, .int64 b => if a < b then -1 else if a > b then 1 else 0
        | .float a, .float b => if a < b then -1 else if a > b then 1 else 0
        | .bool a, .bool b =>
            match a, b with
            | false, true => -1
            | true, false => 1
            | _, _ => 0
        | .str a, .str b => cmpByteLists a.data.toList b.data.toList
        | .unit, .unit => 0
        | .arr xs, .arr ys => valCmpArr fuel' xs.toList ys.toList
        | .recVal fs₁, .recVal fs₂ =>
            let s₁ := fs₁.mergeSort (fun a b => a.1 < b.1)
            let s₂ := fs₂.mergeSort (fun a b => a.1 < b.1)
            valCmpRec fuel' s₁ s₂
        | .varVal c₁ p₁, .varVal c₂ p₂ =>
            if c₁ < c₂ then -1 else if c₁ > c₂ then 1 else valCmpPure fuel' p₁ p₂
        | _, _ => 0
end

def formatResultVal : Val → String
  | .int n => toString n.toInt
  | .int64 n => s!"{n.toInt}"
  | .float x => formatFloatRowa x
  | .bool b => if b then "true" else "false"
  | .str bs => (String.fromUTF8? bs).getD s!"<String {bs.size}B>"
  | .bytes bs => s!"<Bytes {bs.size}B>"
  | .unit => "()"
  | _ => "<wasm-gc-value>"

def matchPatVal (fuel : Nat) (pat : DumpPat) (v : Val) : Option (List (String × Val)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match pat with
      | .wild _ => some []
      | .var x _ => some [(x, v)]
      | .lit (.int n) =>
          match v with
          | .int m => if m == Int32.ofInt n then some [] else none
          | _ => none
      | .lit (.bool b) =>
          match v with
          | .bool b' => if b == b' then some [] else none
          | _ => none
      | .lit (.str s) =>
          match v with
          | .str bs => if bs == s.toUTF8 then some [] else none
          | _ => none
      | .lit .unit =>
          match v with
          | .unit => some []
          | _ => none
      | .lit _ => none
      | .record _ fs =>
          match v with
          | .recVal rfs =>
              fs.foldlM (fun acc (lbl, subP, _) => do
                  let (_, fv) ← rfs.find? (fun (l, _) => l == lbl)
                  let b ← matchPatVal fuel' subP fv
                  return acc ++ b
                ) []
          | _ => none
      | .variant _ ctor subP _ =>
          match v with
          | .varVal vc vp =>
              if vc == ctor then matchPatVal fuel' subP vp else none
          | _ => none
      | .enumPat _ en cn subs =>
          match v with
          | .enumVal ven vcn vargs =>
              if ven == en && vcn == cn && subs.length == vargs.length then
                (subs.zip vargs).foldlM (fun acc ((subP, _), av) => do
                    let b ← matchPatVal fuel' subP av
                    return acc ++ b
                  ) []
              else none
          | _ => none
      | .orPat p₁ p₂ _ =>
          match matchPatVal fuel' p₁ v with
          | some b => some b
          | none => matchPatVal fuel' p₂ v

private def snapshotMutsFrom (promptId : Nat) (cells : Array (Nat × Val)) : List (Nat × Nat × Val) :=
  let rec go (i : Nat) (acc : List (Nat × Nat × Val)) : List (Nat × Nat × Val) :=
    if h : i < cells.size then
      let (declP, v) := cells[i]
      let acc' := if declP >= promptId then (i, declP, v) :: acc else acc
      go (i + 1) acc'
    else
      acc
  go 0 []

private def restoreMutSnapshots (snaps : List (Nat × Nat × Val)) (cells : Array (Nat × Val)) : Array (Nat × Val) :=
  snaps.foldl (fun arr (idx, declP, v) =>
      if idx < arr.size then arr.set! idx (declP, v) else arr
    ) cells

private def evalBinOpPrim (op : String) (v₁ v₂ : Val) : Except String Val :=
  match op with
  | "add" =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (a + b))
      | .int64 a, .int64 b => .ok (.int64 (a + b))
      | .float a, .float b => .ok (.float (a + b))
      | _, _ => .error "add: unsupported operands"
  | "sub" =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (a - b))
      | .int64 a, .int64 b => .ok (.int64 (a - b))
      | .float a, .float b => .ok (.float (a - b))
      | _, _ => .error "sub: unsupported operands"
  | "mul" =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (a * b))
      | .int64 a, .int64 b => .ok (.int64 (a * b))
      | .float a, .float b => .ok (.float (a * b))
      | _, _ => .error "mul: unsupported operands"
  | "div" =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (a / b))
      | .int64 a, .int64 b => .ok (.int64 (a / b))
      | .float a, .float b => .ok (.float (a / b))
      | _, _ => .error "div: unsupported operands"
  | "mod" =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (a % b))
      | .int64 a, .int64 b => .ok (.int64 (a % b))
      | _, _ => .error "mod: unsupported operands"
  | "bitAnd" =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (Int32.ofBitVec (a.toBitVec &&& b.toBitVec)))
      | .int64 a, .int64 b => .ok (.int64 (Int64.ofBitVec (a.toBitVec &&& b.toBitVec)))
      | _, _ => .error "bitAnd: unsupported operands"
  | "bitOr" =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (Int32.ofBitVec (a.toBitVec ||| b.toBitVec)))
      | .int64 a, .int64 b => .ok (.int64 (Int64.ofBitVec (a.toBitVec ||| b.toBitVec)))
      | _, _ => .error "bitOr: unsupported operands"
  | "bitXor" =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (Int32.ofBitVec (a.toBitVec ^^^ b.toBitVec)))
      | .int64 a, .int64 b => .ok (.int64 (Int64.ofBitVec (a.toBitVec ^^^ b.toBitVec)))
      | _, _ => .error "bitXor: unsupported operands"
  | "shl" =>
      match v₁, v₂ with
      | .int a, .int b =>
          let sh := b.toBitVec.toNat % 32
          .ok (.int (Int32.ofBitVec (a.toBitVec <<< sh)))
      | .int64 a, .int64 b =>
          let sh := b.toBitVec.toNat % 64
          .ok (.int64 (Int64.ofBitVec (a.toBitVec <<< sh)))
      | _, _ => .error "shl: unsupported operands"
  | "shrS" =>
      match v₁, v₂ with
      | .int a, .int b =>
          let sh := b.toBitVec.toNat % 32
          .ok (.int (Int32.ofBitVec (BitVec.sshiftRight a.toBitVec sh)))
      | .int64 a, .int64 b =>
          let sh := b.toBitVec.toNat % 64
          .ok (.int64 (Int64.ofBitVec (BitVec.sshiftRight a.toBitVec sh)))
      | _, _ => .error "shrS: unsupported operands"
  | "shrU" =>
      match v₁, v₂ with
      | .int a, .int b =>
          let sh := b.toBitVec.toNat % 32
          .ok (.int (Int32.ofBitVec (a.toBitVec >>> sh)))
      | .int64 a, .int64 b =>
          let sh := b.toBitVec.toNat % 64
          .ok (.int64 (Int64.ofBitVec (a.toBitVec >>> sh)))
      | _, _ => .error "shrU: unsupported operands"
  | "eq" => .ok (.bool (valEqPure 128 v₁ v₂))
  | "neq" => .ok (.bool (!valEqPure 128 v₁ v₂))
  | "lt" => .ok (.bool (valCmpPure 128 v₁ v₂ < 0))
  | "le" => .ok (.bool (valCmpPure 128 v₁ v₂ <= 0))
  | "gt" => .ok (.bool (valCmpPure 128 v₁ v₂ > 0))
  | "ge" => .ok (.bool (valCmpPure 128 v₁ v₂ >= 0))
  | "strConcat" =>
      match v₁, v₂ with
      | .str a, .str b => .ok (.str (a ++ b))
      | _, _ => .error "strConcat expects strings"
  | other => .error s!"unknown binary primitive '{other}'"

private def evalPrimValues (op : String) (vargs : List Val) (st : EvalStore) : EvalM :=
  match op, vargs with
  | "neg", [.int x] => .ok (.done (.int (-x)) st)
  | "neg", [.int64 x] => .ok (.done (.int64 (-x)) st)
  | "neg", [.float x] => .ok (.done (.float (-x)) st)
  | "not", [.bool b] => .ok (.done (.bool (!b)) st)
  | "arrLit", elems => .ok (.done (.arr elems.toArray) st)
  | "arrGet", [.arr xs, .int idx] =>
      let i := idx.toInt
      if i >= 0 && i.toNat < xs.size then .ok (.done xs[i.toNat]! st)
      else .error s!"arrGet index out of bounds: {i}"
  | "__wasm_array_len", [.arr xs] =>
      .ok (.done (.int (Int32.ofInt (Int.ofNat xs.size))) st)
  | "__wasm_array_new_default", [.int len] =>
      let n := len.toInt
      if n < 0 then .error s!"__wasm_array_new_default negative length: {n}"
      else
        let addr := st.heap.size
        let initArr := Array.replicate n.toNat Val.unit
        .ok (.done (.rawArr addr) { st with heap := st.heap.push (.arr initArr) })
  | "__wasm_array_set", [.rawArr addr, .int idx, v] =>
      if h : addr < st.heap.size then
        match st.heap[addr] with
        | .arr xs =>
            let i := idx.toInt
            if i >= 0 && i.toNat < xs.size then
              .ok (.done .unit { st with heap := st.heap.set! addr (.arr (xs.set! i.toNat v)) })
            else .error s!"__wasm_array_set index out of bounds: {i}"
        | _ => .error "__wasm_array_set: invalid raw array handle"
      else .error "__wasm_array_set: invalid address"
  | "__wasm_array_copy", [.rawArr addr, .int dstOff, .arr src, .int srcOff, .int cnt] =>
      if h : addr < st.heap.size then
        match st.heap[addr] with
        | .arr dst =>
            let d0 := dstOff.toInt
            let s0 := srcOff.toInt
            let c := cnt.toInt
            if d0 >= 0 && s0 >= 0 && c >= 0 &&
               d0.toNat + c.toNat <= dst.size && s0.toNat + c.toNat <= src.size then
              let dst' := (List.range c.toNat).foldl (fun acc k =>
                  acc.set! (d0.toNat + k) src[s0.toNat + k]!
                ) dst
              .ok (.done .unit { st with heap := st.heap.set! addr (.arr dst') })
            else .error "__wasm_array_copy: slice out of bounds"
        | _ => .error "__wasm_array_copy: invalid raw array handle"
      else .error "__wasm_array_copy: invalid address"
  | "__wasm_i8_array_new_default", [.int len] =>
      let n := len.toInt
      if n < 0 then .error s!"__wasm_i8_array_new_default negative length: {n}"
      else
        let addr := st.heap.size
        let initBs := ByteArray.mk (Array.replicate n.toNat 0)
        .ok (.done (.rawBytes addr) { st with heap := st.heap.push (.bytes initBs) })
  | "__wasm_i8_array_set", [.rawBytes addr, .int idx, .int b] =>
      if h : addr < st.heap.size then
        match st.heap[addr] with
        | .bytes bs =>
            let i := idx.toInt
            if i >= 0 && i.toNat < bs.size then
              let byte : UInt8 := UInt8.ofNat (b.toInt.toNat % 256)
              let bs' := ByteArray.mk (bs.data.set! i.toNat byte)
              .ok (.done .unit { st with heap := st.heap.set! addr (.bytes bs') })
            else .error s!"__wasm_i8_array_set index out of bounds: {i}"
        | _ => .error "__wasm_i8_array_set: invalid raw byte array handle"
      else .error "__wasm_i8_array_set: invalid address"
  | "__wasm_i8_array_copy", [.rawBytes addr, .int dstOff, .bytes src, .int srcOff, .int cnt] =>
      if h : addr < st.heap.size then
        match st.heap[addr] with
        | .bytes dst =>
            let d0 := dstOff.toInt
            let s0 := srcOff.toInt
            let c := cnt.toInt
            if d0 >= 0 && s0 >= 0 && c >= 0 &&
               d0.toNat + c.toNat <= dst.size && s0.toNat + c.toNat <= src.size then
              let data' := (List.range c.toNat).foldl (fun acc k =>
                  acc.set! (d0.toNat + k) src.data[s0.toNat + k]!
                ) dst.data
              .ok (.done .unit { st with heap := st.heap.set! addr (.bytes (ByteArray.mk data')) })
            else .error "__wasm_i8_array_copy: slice out of bounds"
        | _ => .error "__wasm_i8_array_copy: invalid raw byte array handle"
      else .error "__wasm_i8_array_copy: invalid address"
  | "__wasm_i64_extend_i32_s", [.int n] =>
      .ok (.done (.int64 (Int64.ofInt n.toInt)) st)
  | "__wasm_i32_wrap_i64", [.int64 n] =>
      .ok (.done (.int (Int32.ofInt n.toInt)) st)
  | "__wasm_f64_convert_i32_s", [.int n] =>
      .ok (.done (.float (Float.ofInt n.toInt)) st)
  | "__wasm_f64_convert_i64_s", [.int64 n] =>
      .ok (.done (.float (Float.ofInt n.toInt)) st)
  | "__wasm_i32_trunc_sat_f64_s", [.float x] =>
      let i : Int := if x < 0.0 then -((-x).toUInt64.toNat) else x.toUInt64.toNat
      .ok (.done (.int (Int32.ofInt i)) st)
  | "__wasm_i64_trunc_sat_f64_s", [.float x] =>
      let i : Int := if x < 0.0 then -((-x).toUInt64.toNat) else x.toUInt64.toNat
      .ok (.done (.int64 (Int64.ofInt i)) st)
  | "__wasm_i64_reinterpret_f64", [.float x] =>
      .ok (.done (.int64 (Int64.ofBitVec x.toBits.toBitVec)) st)
  | "__wasm_f64_reinterpret_i64", [.int64 n] =>
      .ok (.done (.float (Float.ofBits (UInt64.ofBitVec n.toBitVec))) st)
  | "__wasm_f64_abs", [.float x] => .ok (.done (.float x.abs) st)
  | "__wasm_f64_sqrt", [.float x] => .ok (.done (.float x.sqrt) st)
  | "__wasm_f64_floor", [.float x] => .ok (.done (.float x.floor) st)
  | "__wasm_f64_ceil", [.float x] => .ok (.done (.float x.ceil) st)
  | "__wasm_f64_trunc", [.float x] =>
      .ok (.done (.float (if x < 0.0 then -((-x).floor) else x.floor)) st)
  | "__wasm_i8_array_len", [.bytes bs] =>
      .ok (.done (.int (Int32.ofInt (Int.ofNat bs.size))) st)
  | "__wasm_i8_array_get_u", [.bytes bs, .int idx] =>
      let i := idx.toInt
      if i >= 0 && i.toNat < bs.size then .ok (.done (.int (Int32.ofInt (Int.ofNat bs[i.toNat]!.toNat))) st)
      else .error s!"__wasm_i8_array_get_u out of bounds: {i}"
  | "__rt_str_to_bytes", [.str bs] => .ok (.done (.bytes bs) st)
  | "__rt_bytes_to_str", [.bytes bs] => .ok (.done (.str bs) st)
  | "__wasm_struct_new_ref", [v] =>
      let addr := st.heap.size
      .ok (.done (.refVal addr) { st with heap := st.heap.push v })
  | "__wasm_struct_get_ref", [.refVal addr] =>
      if h : addr < st.heap.size then .ok (.done st.heap[addr] st)
      else .error s!"__wasm_struct_get_ref invalid address {addr}"
  | "__wasm_struct_set_ref", [.refVal addr, v] =>
      if h : addr < st.heap.size then .ok (.done .unit { st with heap := st.heap.set! addr v })
      else .error s!"__wasm_struct_set_ref invalid address {addr}"
  | _, [v₁, v₂] => do
      let r ← evalBinOpPrim op v₁ v₂
      .ok (.done r st)
  | _, _ => .error s!"unsupported primitive '{op}' with {vargs.length} arg(s)"

mutual
  def evalExpr (fuel : Nat) (prog : DumpProgram) (env : EvalEnv) (e : DumpExpr) (st : EvalStore) : EvalM :=
    match fuel with
    | 0 => .error "evalExpr: step fuel exhausted"
    | fuel' + 1 =>
        match e with
        | .lit (.int n) => .ok (.done (.int (Int32.ofInt n)) st)
        | .lit (.int64 s) =>
            match s.toInt? with
            | some n => .ok (.done (.int64 (Int64.ofInt n)) st)
            | none => .error s!"invalid int64 literal '{s}'"
        | .lit (.float s) => .ok (.done (.float (parseFloatStr s)) st)
        | .lit (.bool b) => .ok (.done (.bool b) st)
        | .lit (.str s) => .ok (.done (.str s.toUTF8) st)
        | .lit .unit => .ok (.done .unit st)
        | .var x _ =>
            match env.locals.find? (fun (l, _) => l == x) with
            | some (_, v) => .ok (.done v st)
            | none => .error s!"unbound local '{x}'"
        | .mutGet x _ =>
            match env.muts.find? (fun (l, _) => l == x) with
            | some (_, idx) =>
                if h : idx < st.mutCells.size then
                  .ok (.done st.mutCells[idx].2 st)
                else .error s!"mutGet invalid slot {idx}"
            | none => .error s!"unbound mut '{x}'"
        | .mutSet x rhs _ =>
            bindOutcome fuel' (evalExpr fuel' prog env rhs st) fun v st₁ =>
              match env.muts.find? (fun (l, _) => l == x) with
              | some (_, idx) =>
                  if h : idx < st₁.mutCells.size then
                    let declP := st₁.mutCells[idx].1
                    .ok (.done .unit { st₁ with mutCells := st₁.mutCells.set! idx (declP, v) })
                  else .error s!"mutSet invalid slot {idx}"
              | none => .error s!"unbound mut '{x}'"
        | .topFn nm _ _ _ => .ok (.done (.fnRef nm) st)
        | .letIn x val _ body _ =>
            bindOutcome fuel' (evalExpr fuel' prog env val st) fun v st₁ =>
              evalExpr fuel' prog { env with locals := (x, v) :: env.locals } body st₁
        | .letMut x val _ body _ =>
            bindOutcome fuel' (evalExpr fuel' prog env val st) fun v st₁ =>
              let idx := st₁.mutCells.size
              let st₂ := { st₁ with mutCells := st₁.mutCells.push (env.curPrompt, v) }
              evalExpr fuel' prog { env with muts := (x, idx) :: env.muts } body st₂
        | .ifElse c tb eb _ =>
            bindOutcome fuel' (evalExpr fuel' prog env c st) fun vc st₁ =>
              match vc with
              | .bool true => evalExpr fuel' prog env tb st₁
              | .bool false => evalExpr fuel' prog env eb st₁
              | _ => .error "if condition did not evaluate to Bool"
        | .lam ps body _ _ =>
            .ok (.done (.clos (ps.map Prod.fst) body env.locals env.muts env.resumeId) st)
        | .app fnE argEs _ _ =>
            bindOutcome fuel' (evalExpr fuel' prog env fnE st) fun vf st₁ =>
              evalList fuel' prog env argEs st₁ fun vargs st₂ =>
                applyCallee fuel' prog env.curPrompt vf vargs st₂
        | .prim "and" _ [l, r] _ =>
            bindOutcome fuel' (evalExpr fuel' prog env l st) fun vl st₁ =>
              match vl with
              | .bool false => .ok (.done (.bool false) st₁)
              | .bool true => evalExpr fuel' prog env r st₁
              | _ => .error "and expects Bool"
        | .prim "or" _ [l, r] _ =>
            bindOutcome fuel' (evalExpr fuel' prog env l st) fun vl st₁ =>
              match vl with
              | .bool true => .ok (.done (.bool true) st₁)
              | .bool false => evalExpr fuel' prog env r st₁
              | _ => .error "or expects Bool"
        | .prim "__rt_run_st" _ [thunkE] _ =>
            bindOutcome fuel' (evalExpr fuel' prog env thunkE st) fun vt st₁ =>
              applyCallee fuel' prog env.curPrompt vt [] st₁
        | .prim "__rt_run_st_array" _ [thunkE] _ =>
            bindOutcome fuel' (evalExpr fuel' prog env thunkE st) fun vt st₁ =>
              bindOutcome fuel' (applyCallee fuel' prog env.curPrompt vt [] st₁) fun vRes st₂ =>
                match vRes with
                | .rawArr addr =>
                    if h : addr < st₂.heap.size then
                      match st₂.heap[addr] with
                      | .arr xs => .ok (.done (.arr xs) st₂)
                      | _ => .error "__rt_run_st_array: corrupt raw array slot"
                    else .error "__rt_run_st_array: invalid address"
                | _ => .error "__rt_run_st_array: thunk did not return WasmArray"
        | .prim "__rt_run_st_i8_array" _ [thunkE] _ =>
            bindOutcome fuel' (evalExpr fuel' prog env thunkE st) fun vt st₁ =>
              bindOutcome fuel' (applyCallee fuel' prog env.curPrompt vt [] st₁) fun vRes st₂ =>
                match vRes with
                | .rawBytes addr =>
                    if h : addr < st₂.heap.size then
                      match st₂.heap[addr] with
                      | .bytes bs => .ok (.done (.bytes bs) st₂)
                      | _ => .error "__rt_run_st_i8_array: corrupt raw byte array slot"
                    else .error "__rt_run_st_i8_array: invalid address"
                | _ => .error "__rt_run_st_i8_array: thunk did not return WasmI8Array"
        | .prim op _ argEs _ =>
            evalList fuel' prog env argEs st fun vargs st₁ =>
              evalPrimValues op vargs st₁
        | .recLit fs _ =>
            evalNamedFields fuel' prog env fs st fun vfs st₁ =>
              .ok (.done (.recVal vfs) st₁)
        | .recUpdate base ups _ =>
            bindOutcome fuel' (evalExpr fuel' prog env base st) fun vb st₁ =>
              match vb with
              | .recVal baseFs =>
                  evalNamedFields fuel' prog env ups st₁ fun upFs st₂ =>
                    let merged := baseFs.map (fun (l, oldV) =>
                        match upFs.find? (fun (ul, _) => ul == l) with
                        | some (_, nv) => (l, nv)
                        | none => (l, oldV)
                      )
                    let extras := upFs.filter (fun (ul, _) => !baseFs.any (fun (bl, _) => bl == ul))
                    .ok (.done (.recVal (merged ++ extras)) st₂)
              | _ => .error "recUpdate on non-record"
        | .field tg lbl _ =>
            bindOutcome fuel' (evalExpr fuel' prog env tg st) fun vt st₁ =>
              match vt with
              | .recVal fs =>
                  match fs.find? (fun (l, _) => l == lbl) with
                  | some (_, fv) => .ok (.done fv st₁)
                  | none => .error s!"missing record field '{lbl}'"
              | _ => .error "field access on non-record"
        | .variant ctor p _ =>
            bindOutcome fuel' (evalExpr fuel' prog env p st) fun vp st₁ =>
              .ok (.done (.varVal ctor vp) st₁)
        | .enumCtor en cn argEs _ =>
            evalList fuel' prog env argEs st fun vargs st₁ =>
              .ok (.done (.enumVal en cn vargs) st₁)
        | .matchExpr scr arms _ =>
            bindOutcome fuel' (evalExpr fuel' prog env scr st) fun vs st₁ =>
              evalMatchArms fuel' prog env vs arms st₁
        | .traitCall tr mn _ _ _ argEs _ _ =>
            evalList fuel' prog env argEs st fun vargs st₁ =>
              evalDynamicTraitCall fuel' prog env.curPrompt tr mn vargs st₁
        | .perform ef op argEs _ =>
            evalList fuel' prog env argEs st fun vargs st₁ =>
              .ok (.eff ef op 0 vargs st₁ (fun rVal st' => .ok (.done rVal st')))
        | .handle handled body clauses _ _ =>
            let pid := st.nextPrompt
            let st₀ := { st with nextPrompt := pid + 1 }
            do
              let bodyOut ← evalExpr fuel' prog { env with curPrompt := pid } body st₀
              let hData : HandlerData := {
                outerEnv := env
                pid := pid
                handled := handled
                clauses := clauses
              }
              .ok (.underHandler hData bodyOut (fun v st' => .ok (.done v st')))
        | .resume argE _ =>
            match env.resumeId with
            | none => .error "resume outside handler clause"
            | some rid =>
                bindOutcome fuel' (evalExpr fuel' prog env argE st) fun varg st₁ =>
                  .ok (.invokeCont rid varg st₁ (fun rVal st' => .ok (.done rVal st')))
        | .mask ef body _ => do
            let bodyOut ← evalExpr fuel' prog env body st
            .ok (.underMask ef bodyOut (fun v st' => .ok (.done v st')))
        | .tyLam _ body _ =>
            evalExpr fuel' prog env body st
        | .tyApp poly _ _ =>
            evalExpr fuel' prog env poly st

  def evalList (fuel : Nat) (prog : DumpProgram) (env : EvalEnv) (es : List DumpExpr)
      (st : EvalStore) (k : List Val → EvalStore → EvalM) : EvalM :=
    match fuel with
    | 0 => .error "evalList: fuel exhausted"
    | fuel' + 1 =>
        match es with
        | [] => k [] st
        | x :: xs =>
            bindOutcome fuel' (evalExpr fuel' prog env x st) fun vx st₁ =>
              evalList fuel' prog env xs st₁ fun vxs st₂ =>
                k (vx :: vxs) st₂

  def evalNamedFields (fuel : Nat) (prog : DumpProgram) (env : EvalEnv)
      (fs : List (String × DumpExpr)) (st : EvalStore)
      (k : List (String × Val) → EvalStore → EvalM) : EvalM :=
    match fuel with
    | 0 => .error "evalNamedFields: fuel exhausted"
    | fuel' + 1 =>
        match fs with
        | [] => k [] st
        | (l, e) :: rest =>
            bindOutcome fuel' (evalExpr fuel' prog env e st) fun ve st₁ =>
              evalNamedFields fuel' prog env rest st₁ fun vrest st₂ =>
                k ((l, ve) :: vrest) st₂

  def evalMatchArms (fuel : Nat) (prog : DumpProgram) (env : EvalEnv) (scrVal : Val)
      (arms : List (DumpPat × Option DumpExpr × DumpExpr)) (st : EvalStore) : EvalM :=
    match fuel with
    | 0 => .error "evalMatchArms: fuel exhausted"
    | fuel' + 1 =>
        match arms with
        | [] => .error "non-exhaustive match at runtime"
        | (pat, gOpt, body) :: rest =>
            match matchPatVal 128 pat scrVal with
            | none => evalMatchArms fuel' prog env scrVal rest st
            | some binds =>
                let armEnv := { env with locals := binds.reverse ++ env.locals }
                match gOpt with
                | none => evalExpr fuel' prog armEnv body st
                | some ge =>
                    bindOutcome fuel' (evalExpr fuel' prog armEnv ge st) fun vg st₁ =>
                      match vg with
                      | .bool true => evalExpr fuel' prog armEnv body st₁
                      | .bool false => evalMatchArms fuel' prog env scrVal rest st₁
                      | _ => .error "match guard did not evaluate to Bool"

  def applyCallee (fuel : Nat) (prog : DumpProgram) (curPrompt : Nat)
      (vf : Val) (vargs : List Val) (st : EvalStore) : EvalM :=
    match fuel with
    | 0 => .error "applyCallee: fuel exhausted"
    | fuel' + 1 =>
        match vf with
        | .clos ps body cLocs cMuts cRid =>
            if ps.length != vargs.length then
              .error s!"closure arity mismatch: expected {ps.length}, got {vargs.length}"
            else
              let callEnv : EvalEnv := {
                locals := (ps.zip vargs).reverse ++ cLocs
                muts := cMuts
                curPrompt := curPrompt
                resumeId := cRid
              }
              evalExpr fuel' prog callEnv body st
        | .fnRef nm =>
            match prog.fns.find? (fun f => f.name == nm) with
            | none => .error s!"unknown function '{nm}'"
            | some decl =>
                if decl.params.length != vargs.length then
                  .error s!"function '{nm}' arity mismatch"
                else
                  let callEnv : EvalEnv := {
                    locals := ((decl.params.map Prod.fst).zip vargs).reverse
                    muts := []
                    curPrompt := curPrompt
                    resumeId := none
                  }
                  evalExpr fuel' prog callEnv decl.body st
        | _ => .error "callee is not callable"

  def evalDynamicTraitCall (fuel : Nat) (prog : DumpProgram) (curPrompt : Nat)
      (tr mn : String) (vargs : List Val) (st : EvalStore) : EvalM :=
    match fuel with
    | 0 => .error "evalDynamicTraitCall: fuel exhausted"
    | fuel' + 1 =>
        match vargs with
        | selfVal :: _ =>
            match valHeadKey selfVal with
            | some hk =>
                let suffix := s!"__impl${tr}${hk}${mn}"
                match prog.fns.find? (fun f => f.name == suffix || f.name.endsWith suffix) with
                | some decl => applyCallee fuel' prog curPrompt (.fnRef decl.name) vargs st
                | none =>
                    if tr == "Eq" && mn == "eq" && vargs.length == 2 then
                      .ok (.done (.bool (valEqPure 128 vargs[0]! vargs[1]!)) st)
                    else if tr == "Ord" && mn == "cmp" && vargs.length == 2 then
                      .ok (.done (.int (valCmpPure 128 vargs[0]! vargs[1]!)) st)
                    else
                      .error s!"missing trait impl '{suffix}'"
            | none =>
                if tr == "Eq" && mn == "eq" && vargs.length == 2 then
                  .ok (.done (.bool (valEqPure 128 vargs[0]! vargs[1]!)) st)
                else if tr == "Ord" && mn == "cmp" && vargs.length == 2 then
                  .ok (.done (.int (valCmpPure 128 vargs[0]! vargs[1]!)) st)
                else
                  .error s!"unsupported structural dynamic trait '{tr}.{mn}'"
        | [] => .error s!"traitCall '{tr}.{mn}' with empty args"
end

private def stepOutcome (fuel : Nat) (prog : DumpProgram)
    (conts : Array (Val → EvalStore → EvalM)) (out : Outcome) :
    Except String (Outcome × Array (Val → EvalStore → EvalM)) :=
  match fuel with
  | 0 => .error "stepOutcome: step fuel exhausted"
  | fuel' + 1 =>
      match out with
      | .done v st => .ok (.done v st, conts)
      | .eff ef op depth args st k => .ok (.eff ef op depth args st k, conts)
      | .invokeCont rid arg st k =>
          if h : rid < conts.size then
            let cont := conts[rid]
            do
              let nextOut ← bindOutcome fuel' (cont arg st) k
              .ok (nextOut, conts)
          else
            .error s!"invalid continuation id {rid}"
      | .restoreMuts pid saved inner k =>
          match inner with
          | .done v st =>
              let stRestored := { st with mutCells := restoreMutSnapshots saved st.mutCells }
              do
                let nextOut ← k v stRestored
                .ok (nextOut, conts)
          | .eff ef op depth args st kPerf =>
              let innerSnap := snapshotMutsFrom pid st.mutCells
              let stForOuter := { st with mutCells := restoreMutSnapshots saved st.mutCells }
              let wrapped : Outcome := .eff ef op depth args stForOuter (fun rVal stAtOuterRes => do
                  let nextCaller := snapshotMutsFrom pid stAtOuterRes.mutCells
                  let stForInner := { stAtOuterRes with mutCells := restoreMutSnapshots innerSnap stAtOuterRes.mutCells }
                  let subOut ← kPerf rVal stForInner
                  .ok (.restoreMuts pid nextCaller subOut k)
                )
              .ok (wrapped, conts)
          | _ => do
              let (inner', conts') ← stepOutcome fuel' prog conts inner
              .ok (.restoreMuts pid saved inner' k, conts')
      | .underMask maskedEff inner k =>
          match inner with
          | .done v st => do
              let nextOut ← k v st
              .ok (nextOut, conts)
          | .eff ef op depth vargs stAtPerf kPerf =>
              let depth' := if ef == maskedEff then depth + 1 else depth
              let bubbled : Outcome := .eff ef op depth' vargs stAtPerf (fun rVal st' => do
                  let subOut ← kPerf rVal st'
                  .ok (.underMask maskedEff subOut k)
                )
              .ok (bubbled, conts)
          | _ => do
              let (inner', conts') ← stepOutcome fuel' prog conts inner
              .ok (.underMask maskedEff inner' k, conts')
      | .underHandler hData inner k =>
          match inner with
          | .done v st => do
              let nextOut ← k v st
              .ok (nextOut, conts)
          | .eff ef op depth vargs stAtPerf kPerf =>
              if !hData.handled.contains ef then
                let bubbled : Outcome := .eff ef op depth vargs stAtPerf (fun rVal st' => do
                    let subOut ← kPerf rVal st'
                    .ok (.underHandler hData subOut k)
                  )
                .ok (bubbled, conts)
              else if depth > 0 then
                let bubbled : Outcome := .eff ef op (depth - 1) vargs stAtPerf (fun rVal st' => do
                    let subOut ← kPerf rVal st'
                    .ok (.underHandler hData subOut k)
                  )
                .ok (bubbled, conts)
              else
                match hData.clauses.find? (fun cl => cl.eff == ef && cl.op == op) with
                | none => .error s!"missing clause '{ef}.{op}'"
                | some cl =>
                    let pBinds := (cl.params.map Prod.fst).zip vargs
                    let snaps := snapshotMutsFrom hData.pid stAtPerf.mutCells
                    let idDone : Val → EvalStore → EvalM := fun v s => .ok (.done v s)
                    let resumeFn : Val → EvalStore → EvalM :=
                      fun rVal stAtRes => do
                        let savedCaller := snapshotMutsFrom hData.pid stAtRes.mutCells
                        let stRestored := { stAtRes with mutCells := restoreMutSnapshots snaps stAtRes.mutCells }
                        let subOut ← kPerf rVal stRestored
                        .ok (.restoreMuts hData.pid savedCaller (.underHandler hData subOut idDone) idDone)
                    let rid := conts.size
                    let conts' := conts.push resumeFn
                    let clEnv : EvalEnv := {
                      locals := pBinds.reverse ++ hData.outerEnv.locals
                      muts := hData.outerEnv.muts
                      curPrompt := hData.outerEnv.curPrompt
                      resumeId := some rid
                    }
                    do
                      let nextOut ← bindOutcome fuel' (evalExpr fuel' prog clEnv cl.body stAtPerf) k
                      .ok (nextOut, conts')
          | _ => do
              let (inner', conts') ← stepOutcome fuel' prog conts inner
              .ok (.underHandler hData inner' k, conts')

private def driveConts (fuel : Nat) (prog : DumpProgram)
    (conts : Array (Val → EvalStore → EvalM)) (out : Outcome) :
    Except String (Val × EvalStore) :=
  match fuel with
  | 0 => .error "driveConts: continuation step fuel exhausted"
  | fuel' + 1 =>
      match out with
      | .done v st => .ok (v, st)
      | .eff ef op _ _ _ _ => .error s!"unhandled algebraic effect '{ef}.{op}' at top level"
      | _ => do
          let (out', conts') ← stepOutcome fuel' prog conts out
          driveConts fuel' prog conts' out'

def evalDumpProgram (prog : DumpProgram) (fnName : String) (fuel : Nat := 100000) : Except String String := do
  let decl ← match prog.fns.find? (fun f => f.name == fnName) with
    | some d => .ok d
    | none => .error s!"function '{fnName}' not found in CoreProgram"
  if !decl.params.isEmpty then
    .error s!"function '{fnName}' expects {decl.params.length} argument(s), expected 0"
  let initEnv : EvalEnv := { locals := [], muts := [], curPrompt := 0, resumeId := none }
  let initStore : EvalStore := { heap := #[], mutCells := #[], nextPrompt := 1 }
  let initOut ← evalExpr fuel prog initEnv decl.body initStore
  let (finalVal, _) ← driveConts fuel prog #[] initOut
  return formatResultVal finalVal

end Rowa.Eval
