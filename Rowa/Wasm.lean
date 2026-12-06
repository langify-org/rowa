namespace Rowa.Wasm

/-! ## Pure Core WebAssembly 3.0 (WasmGC + Exception Handling) Binary Encoder

Zero JS-specific builtin imports (`wasm:js-string` free).
-/

partial def uleb128 (n : Nat) : ByteArray :=
  let rec loop (cur : Nat) (acc : ByteArray) : ByteArray :=
    let b := UInt8.ofNat (cur % 128)
    let q := cur / 128
    if q == 0 then
      acc.push b
    else
      loop q (acc.push (b ||| 0x80))
  loop n ByteArray.empty

partial def sleb128 (v : Int) : ByteArray :=
  let rec loop (cur : Int) (acc : ByteArray) : ByteArray :=
    let r := (cur % 128).toNat
    let q := cur / 128
    let signBit := r >= 64
    let b := UInt8.ofNat r
    if (q == 0 && !signBit) || (q == -1 && signBit) then
      acc.push b
    else
      loop q (acc.push (b ||| 0x80))
  loop v ByteArray.empty

def encodeBytes (bs : List UInt8) : ByteArray :=
  bs.foldl (fun acc b => acc.push b) ByteArray.empty

def encodeName (s : String) : ByteArray :=
  let utf8 := s.toUTF8
  uleb128 utf8.size ++ utf8

def encodeVec {α : Type} (enc : α → ByteArray) (xs : List α) : ByteArray :=
  xs.foldl (fun acc x => acc ++ enc x) (uleb128 xs.length)

def encodeSection (secId : UInt8) (payload : ByteArray) : ByteArray :=
  ByteArray.empty.push secId ++ uleb128 payload.size ++ payload

/-! ## WasmGC Value, Storage & Composite Types -/

inductive ValType where
  | i32
  | externref   -- nullable `(ref null extern)` (0x6f) for `Extern<Tag>`
  | anyref      -- nullable `(ref null any)` (0x6e)
  | i31ref      -- nullable `(ref null i31)` (0x6c)
  | refNull     (typeIdx : Nat) -- `(ref null $idx)` (0x63 s33)
  | refNonNull  (typeIdx : Nat) -- `(ref $idx)` (0x64 s33)
  deriving Repr, BEq, DecidableEq, Inhabited

def encodeValType : ValType → ByteArray
  | .i32            => encodeBytes [0x7F]
  | .externref      => encodeBytes [0x6F]
  | .anyref         => encodeBytes [0x6E]
  | .i31ref         => encodeBytes [0x6C]
  | .refNull idx    => encodeBytes [0x63] ++ sleb128 (Int.ofNat idx)
  | .refNonNull idx => encodeBytes [0x64] ++ sleb128 (Int.ofNat idx)

inductive StorageType where
  | val    (vt : ValType)
  | packedI8 -- 0x78 packed byte storage in WasmGC arrays/structs
  deriving Repr, BEq, DecidableEq, Inhabited

def encodeStorageType : StorageType → ByteArray
  | .val vt   => encodeValType vt
  | .packedI8 => encodeBytes [0x78]

inductive BlockType where
  | empty
  | val (vt : ValType)
  deriving Repr, BEq, Inhabited

def encodeBlockType : BlockType → ByteArray
  | .empty  => encodeBytes [0x40]
  | .val vt => encodeValType vt

def encodeStorageField (f : StorageType × Bool) : ByteArray :=
  encodeStorageType f.1 ++ encodeBytes [if f.2 then 0x01 else 0x00]

def encodeFieldType (f : ValType × Bool) : ByteArray :=
  encodeValType f.1 ++ encodeBytes [if f.2 then 0x01 else 0x00]

inductive SubTypeDef where
  | func           (params : List ValType) (results : List ValType)
  | arrayStorage   (elem : StorageType × Bool)
  | structFinal    (fields : List (ValType × Bool))
  | structOpen     (supers : List Nat) (fields : List (ValType × Bool))
  | structSubFinal (supers : List Nat) (fields : List (ValType × Bool))
  deriving Repr, BEq, Inhabited

def encodeSubTypeDef : SubTypeDef → ByteArray
  | .func params results =>
    encodeBytes [0x60] ++ encodeVec encodeValType params ++ encodeVec encodeValType results
  | .arrayStorage elem =>
    encodeBytes [0x5E] ++ encodeStorageField elem
  | .structFinal fields =>
    encodeBytes [0x5F] ++ encodeVec encodeFieldType fields
  | .structOpen supers fields =>
    encodeBytes [0x50] ++ encodeVec uleb128 supers ++ encodeBytes [0x5F] ++ encodeVec encodeFieldType fields
  | .structSubFinal supers fields =>
    encodeBytes [0x4F] ++ encodeVec uleb128 supers ++ encodeBytes [0x5F] ++ encodeVec encodeFieldType fields

inductive TypeGroup where
  | single   (st : SubTypeDef)
  | recGroup (sts : List SubTypeDef)
  deriving Repr, BEq, Inhabited

def encodeTypeGroup : TypeGroup → ByteArray
  | .single st    => encodeSubTypeDef st
  | .recGroup sts => encodeBytes [0x4E] ++ encodeVec encodeSubTypeDef sts

/-! ## Module Entries -/

inductive ImportDesc where
  | func (typeIdx : Nat)
  deriving Repr, Inhabited

structure ImportEntry where
  modName  : String
  itemName : String
  desc     : ImportDesc
  deriving Repr, Inhabited

def encodeImport (imp : ImportEntry) : ByteArray :=
  let d := match imp.desc with
    | .func tid => encodeBytes [0x00] ++ uleb128 tid
  encodeName imp.modName ++ encodeName imp.itemName ++ d

structure ExportEntry where
  name    : String
  funcIdx : Nat
  deriving Repr, Inhabited

def encodeExport (ex : ExportEntry) : ByteArray :=
  encodeName ex.name ++ encodeBytes [0x00] ++ uleb128 ex.funcIdx

structure FuncBody where
  typeIdx : Nat
  locals  : List ValType
  code    : ByteArray
  deriving Inhabited

def encodeFuncBody (fb : FuncBody) : ByteArray :=
  let localDecls := encodeVec (fun vt => uleb128 1 ++ encodeValType vt) fb.locals
  let raw := localDecls ++ fb.code ++ encodeBytes [0x0B]
  uleb128 raw.size ++ raw

def encodePassiveData (seg : ByteArray) : ByteArray :=
  encodeBytes [0x01] ++ uleb128 seg.size ++ seg

structure WasmModule where
  typeGroups    : List TypeGroup := []
  imports       : List ImportEntry := []
  tags          : List Nat := []
  exports       : List ExportEntry := []
  declaredFuncs : List Nat := []
  funcs         : List FuncBody := []
  dataSegments  : List ByteArray := []
  deriving Inhabited

def encodeModule (m : WasmModule) : ByteArray := Id.run do
  let mut out := encodeBytes [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  -- Section 1: Type
  if !m.typeGroups.isEmpty then
    out := out ++ encodeSection 0x01 (encodeVec encodeTypeGroup m.typeGroups)
  -- Section 2: Import
  if !m.imports.isEmpty then
    out := out ++ encodeSection 0x02 (encodeVec encodeImport m.imports)
  -- Section 3: Function
  if !m.funcs.isEmpty then
    out := out ++ encodeSection 0x03 (encodeVec (fun f => uleb128 f.typeIdx) m.funcs)
  -- Section 13 (0x0D): Tag
  if !m.tags.isEmpty then
    let tagPayload := encodeVec (fun tid => encodeBytes [0x00] ++ uleb128 tid) m.tags
    out := out ++ encodeSection 0x0D tagPayload
  -- Section 7: Export
  if !m.exports.isEmpty then
    out := out ++ encodeSection 0x07 (encodeVec encodeExport m.exports)
  -- Section 9: Element (declarative segment for `ref.func`)
  if !m.declaredFuncs.isEmpty then
    let seg := encodeBytes [0x03, 0x00] ++ encodeVec uleb128 m.declaredFuncs
    out := out ++ encodeSection 0x09 (uleb128 1 ++ seg)
  -- Section 12 (0x0C): DataCount (required by Wasm validation before `array.new_data` in Code!)
  if !m.dataSegments.isEmpty then
    out := out ++ encodeSection 0x0C (uleb128 m.dataSegments.length)
  -- Section 10 (0x0A): Code
  if !m.funcs.isEmpty then
    out := out ++ encodeSection 0x0A (encodeVec encodeFuncBody m.funcs)
  -- Section 11 (0x0B): Data (passive byte segments)
  if !m.dataSegments.isEmpty then
    out := out ++ encodeSection 0x0B (encodeVec encodePassiveData m.dataSegments)
  return out

/-! ## Instruction Helpers -/

namespace Instr

def unreachable : ByteArray := encodeBytes [0x00]
def drop : ByteArray := encodeBytes [0x1A]
def ret : ByteArray := encodeBytes [0x0F]

def i32Const (n : Int) : ByteArray := encodeBytes [0x41] ++ sleb128 n
def i32Eqz  : ByteArray := encodeBytes [0x45]
def i32Eq   : ByteArray := encodeBytes [0x46]
def i32Ne   : ByteArray := encodeBytes [0x47]
def i32LtS  : ByteArray := encodeBytes [0x48]
def i32GtS  : ByteArray := encodeBytes [0x4A]
def i32LeS  : ByteArray := encodeBytes [0x4C]
def i32GeS  : ByteArray := encodeBytes [0x4E]
def i32Add  : ByteArray := encodeBytes [0x6A]
def i32Sub  : ByteArray := encodeBytes [0x6B]
def i32Mul  : ByteArray := encodeBytes [0x6C]
def i32DivS : ByteArray := encodeBytes [0x6D]
def i32RemS : ByteArray := encodeBytes [0x6F]
def i32And  : ByteArray := encodeBytes [0x71]
def i32Or   : ByteArray := encodeBytes [0x72]
def i32Xor  : ByteArray := encodeBytes [0x73]
def i32Shl  : ByteArray := encodeBytes [0x74]
def i32ShrU : ByteArray := encodeBytes [0x76]

def localGet (idx : Nat) : ByteArray := encodeBytes [0x20] ++ uleb128 idx
def localSet (idx : Nat) : ByteArray := encodeBytes [0x21] ++ uleb128 idx
def localTee (idx : Nat) : ByteArray := encodeBytes [0x22] ++ uleb128 idx

def call (funcIdx : Nat) : ByteArray := encodeBytes [0x10] ++ uleb128 funcIdx
def returnCall (funcIdx : Nat) : ByteArray := encodeBytes [0x12] ++ uleb128 funcIdx
def callRef (typeIdx : Nat) : ByteArray := encodeBytes [0x14] ++ uleb128 typeIdx
def returnCallRef (typeIdx : Nat) : ByteArray := encodeBytes [0x15] ++ uleb128 typeIdx
def refFunc (funcIdx : Nat) : ByteArray := encodeBytes [0xD2] ++ uleb128 funcIdx

def structNew (typeIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x00] ++ uleb128 typeIdx

def structGet (typeIdx fieldIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x02] ++ uleb128 typeIdx ++ uleb128 fieldIdx

def structSet (typeIdx fieldIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x05] ++ uleb128 typeIdx ++ uleb128 fieldIdx

def arrayNewDefault (typeIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x07] ++ uleb128 typeIdx

def arrayNewFixed (typeIdx count : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x08] ++ uleb128 typeIdx ++ uleb128 count

def arrayNewData (typeIdx dataIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x09] ++ uleb128 typeIdx ++ uleb128 dataIdx

def arrayGet (typeIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x0B] ++ uleb128 typeIdx

def arrayGetU (typeIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x0D] ++ uleb128 typeIdx

def arraySet (typeIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x0E] ++ uleb128 typeIdx

def arrayLen : ByteArray :=
  encodeBytes [0xFB, 0x0F]

def arrayCopy (dstTypeIdx srcTypeIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x11] ++ uleb128 dstTypeIdx ++ uleb128 srcTypeIdx

def refCastNonNull (typeIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x16] ++ sleb128 (Int.ofNat typeIdx)

def refCastNull (typeIdx : Nat) : ByteArray :=
  encodeBytes [0xFB, 0x17] ++ sleb128 (Int.ofNat typeIdx)

def anyConvertExtern : ByteArray := encodeBytes [0xFB, 0x1A]
def externConvertAny : ByteArray := encodeBytes [0xFB, 0x1B]
def refI31 : ByteArray := encodeBytes [0xFB, 0x1C]
def refCastI31 : ByteArray := encodeBytes [0xFB, 0x16, 0x6C]
def i31GetS : ByteArray := encodeBytes [0xFB, 0x1D]

def ifElse (bt : BlockType) (thenCode : ByteArray) (elseCode? : Option ByteArray) : ByteArray :=
  let head := encodeBytes [0x04] ++ encodeBlockType bt ++ thenCode
  match elseCode? with
  | some ec => head ++ encodeBytes [0x05] ++ ec ++ encodeBytes [0x0B]
  | none    => head ++ encodeBytes [0x0B]

def block (bt : BlockType) (body : ByteArray) : ByteArray :=
  encodeBytes [0x02] ++ encodeBlockType bt ++ body ++ encodeBytes [0x0B]

def loop (bt : BlockType) (body : ByteArray) : ByteArray :=
  encodeBytes [0x03] ++ encodeBlockType bt ++ body ++ encodeBytes [0x0B]

def br (depth : Nat) : ByteArray := encodeBytes [0x0C] ++ uleb128 depth
def brIf (depth : Nat) : ByteArray := encodeBytes [0x0D] ++ uleb128 depth

def throwTag (tagIdx : Nat) : ByteArray := encodeBytes [0x08] ++ uleb128 tagIdx

def catchTagBlock (vt : ValType) (tagIdx : Nat) (body : ByteArray) : ByteArray :=
  let tryTbl :=
    encodeBytes [0x1F] ++ encodeBlockType (.val vt) ++
    uleb128 1 ++ encodeBytes [0x00] ++ uleb128 tagIdx ++ uleb128 0 ++
    body ++ encodeBytes [0x0B]
  block (.val vt) tryTbl

end Instr
end Rowa.Wasm
