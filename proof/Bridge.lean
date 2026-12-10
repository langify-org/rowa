import Lean.Data.Json

/-!
# `rowac dump-core` JSON Deserializer (`Bridge.lean`)

1:1 Lean 4 mirror of `src/core/ir.rowa` and `src/core/lower.rowa:coreProgramToJson`.
All parsers are total, fuel-bounded functions with zero `partial` or unproven assumptions.
-/

namespace Rowa.Bridge

open Lean

inductive DumpRow (α : Type) where
  | empty
  | var    (id : Int)
  | extend (label : String) (ty : α) (tail : DumpRow α)
  deriving Repr, Inhabited

inductive DumpTy where
  | int
  | int64
  | float
  | bool
  | str
  | bytes
  | unit
  | region  (id : Int)
  | var     (id : Int)
  | array   (elem : DumpTy)
  | ref     (region inner : DumpTy)
  | enumTy  (name : String) (args : List DumpTy)
  | arrow   (params : List DumpTy) (ret : DumpTy) (eff : DumpRow DumpTy)
  | forallTy (tyVars : List Int) (params : List DumpTy) (ret : DumpTy) (eff : DumpRow DumpTy)
  | record  (row : DumpRow DumpTy)
  | variant (row : DumpRow DumpTy)
  deriving Repr, Inhabited

inductive DumpLit where
  | int   (val : Int)
  | int64 (val : String)
  | float (val : String)
  | bool  (val : Bool)
  | str   (val : String)
  | unit
  deriving Repr, Inhabited

inductive DumpPat where
  | wild    (ty : DumpTy)
  | var     (name : String) (ty : DumpTy)
  | lit     (lit : DumpLit)
  | record  (ty : DumpTy) (fields : List (String × DumpPat × DumpTy))
  | variant (ty : DumpTy) (ctor : String) (sub : DumpPat) (payloadTy : DumpTy)
  | enumPat (ty : DumpTy) (enumName ctor : String) (args : List (DumpPat × DumpTy))
  | orPat   (left right : DumpPat) (ty : DumpTy)
  deriving Repr, Inhabited

structure DumpClauseOf (ε : Type) where
  eff     : String
  op      : String
  tyVars  : List Int
  rowVars : List Int
  params  : List (String × DumpTy)
  ret     : DumpTy
  body    : ε
  deriving Repr, Inhabited

inductive DumpExpr where
  | lit       (lit : DumpLit)
  | var       (name : String) (ty : DumpTy)
  | topFn     (name : String) (tyArgs : List DumpTy) (rowArgs : List (DumpRow DumpTy)) (ty : DumpTy)
  | prim      (op : String) (elemTyOpt : Option DumpTy) (args : List DumpExpr) (ty : DumpTy)
  | letIn     (name : String) (val : DumpExpr) (valTy : DumpTy) (body : DumpExpr) (ty : DumpTy)
  | letMut    (name : String) (val : DumpExpr) (valTy : DumpTy) (body : DumpExpr) (ty : DumpTy)
  | mutGet    (name : String) (ty : DumpTy)
  | mutSet    (name : String) (val : DumpExpr) (valTy : DumpTy)
  | ifElse    (cond tb eb : DumpExpr) (ty : DumpTy)
  | lam       (params : List (String × DumpTy)) (body : DumpExpr) (eff : DumpRow DumpTy) (ty : DumpTy)
  | app       (fnExpr : DumpExpr) (args : List DumpExpr) (eff : DumpRow DumpTy) (ty : DumpTy)
  | recLit    (fields : List (String × DumpExpr)) (ty : DumpTy)
  | recUpdate (base : DumpExpr) (updates : List (String × DumpExpr)) (ty : DumpTy)
  | field     (target : DumpExpr) (label : String) (ty : DumpTy)
  | variant   (ctor : String) (payload : DumpExpr) (ty : DumpTy)
  | enumCtor  (enumName ctor : String) (args : List DumpExpr) (ty : DumpTy)
  | matchExpr (scr : DumpExpr) (arms : List (DumpPat × Option DumpExpr × DumpExpr)) (ty : DumpTy)
  | traitCall (traitName methodName : String) (selfTy : DumpTy) (extraTys : List DumpTy)
              (rowArgs : List (DumpRow DumpTy)) (args : List DumpExpr) (eff : DumpRow DumpTy) (ty : DumpTy)
  | perform   (eff op : String) (args : List DumpExpr) (ty : DumpTy)
  | handle    (handled : List String) (body : DumpExpr)
              (clauses : List (DumpClauseOf DumpExpr))
              (outerEff : DumpRow DumpTy) (ty : DumpTy)
  | resume    (arg : DumpExpr) (ty : DumpTy)
  | mask      (eff : String) (body : DumpExpr) (ty : DumpTy)
  | tyLam     (tyVars : List Int) (body : DumpExpr) (ty : DumpTy)
  | tyApp     (expr : DumpExpr) (tyArgs : List DumpTy) (ty : DumpTy)
  deriving Repr, Inhabited

abbrev DumpClause := DumpClauseOf DumpExpr

structure DumpEnumCtor where
  name   : String
  fields : List DumpTy
  deriving Repr, Inhabited

structure DumpEnumInfo where
  name   : String
  tyVars : List Int
  ctors  : List DumpEnumCtor
  deriving Repr, Inhabited

structure DumpEffectOp where
  name    : String
  tyVars  : List Int
  rowVars : List Int
  params  : List DumpTy
  ret     : DumpTy
  deriving Repr, Inhabited

structure DumpEffectInfo where
  name     : String
  tyParams : List Int
  ops      : List DumpEffectOp
  deriving Repr, Inhabited

structure DumpConstraint where
  traitName : String
  tyVar     : Int
  deriving Repr, Inhabited

structure DumpTraitMethod where
  name        : String
  selfTyVar   : Int
  extraTyVars : List Int
  extraBounds : List DumpConstraint
  rowVars     : List Int
  params      : List DumpTy
  ret         : DumpTy
  eff         : DumpRow DumpTy
  deriving Repr, Inhabited

structure DumpTraitInfo where
  name     : String
  paramVar : Int
  methods  : List DumpTraitMethod
  deriving Repr, Inhabited

structure DumpImplMethodMap where
  methodName : String
  implFnName : String
  deriving Repr, Inhabited

structure DumpImplInfo where
  traitName   : String
  headKey     : String
  tyVars      : List Int
  constraints : List DumpConstraint
  targetTy    : DumpTy
  methods     : List DumpImplMethodMap
  deriving Repr, Inhabited

structure DumpFnDecl where
  isPub       : Bool
  name        : String
  tyVars      : List Int
  rowVars     : List Int
  constraints : List DumpConstraint
  params      : List (String × DumpTy)
  ret         : DumpTy
  eff         : DumpRow DumpTy
  body        : DumpExpr
  deriving Repr, Inhabited

structure DumpProgram where
  enums   : List DumpEnumInfo
  effects : List DumpEffectInfo
  traits  : List DumpTraitInfo := []
  impls   : List DumpImplInfo := []
  fns     : List DumpFnDecl
  deriving Repr, Inhabited

private def jField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k

private def jStr (j : Json) (k : String) : Except String String := do
  (← jField j k).getStr?

private def jInt (j : Json) (k : String) : Except String Int := do
  (← jField j k).getInt?

private def jBool (j : Json) (k : String) : Except String Bool := do
  (← jField j k).getBool?

private def jArr (j : Json) (k : String) : Except String (List Json) := do
  return (← (← jField j k).getArr?).toList

private def mapMList {α β : Type} (f : α → Except String β) : List α → Except String (List β)
  | [] => .ok []
  | x :: xs => do
      let y ← f x
      let ys ← mapMList f xs
      return y :: ys

mutual
  def parseRow (fuel : Nat) (j : Json) : Except String (DumpRow DumpTy) :=
    match fuel with
    | 0 => .error "parseRow: fuel exhausted"
    | fuel' + 1 => do
        let tag ← jStr j "tag"
        match tag with
        | "empty" => .ok .empty
        | "var" => return .var (← jInt j "id")
        | "extend" =>
            let lbl ← jStr j "label"
            let ty ← parseTy fuel' (← jField j "ty")
            let tl ← parseRow fuel' (← jField j "tail")
            return .extend lbl ty tl
        | other => .error s!"unknown row tag '{other}'"

  def parseTy (fuel : Nat) (j : Json) : Except String DumpTy :=
    match fuel with
    | 0 => .error "parseTy: fuel exhausted"
    | fuel' + 1 => do
        let tag ← jStr j "tag"
        match tag with
        | "int" => .ok .int
        | "int64" => .ok .int64
        | "float" => .ok .float
        | "bool" => .ok .bool
        | "str" => .ok .str
        | "bytes" => .ok .bytes
        | "unit" => .ok .unit
        | "region" => return .region (← jInt j "id")
        | "var" => return .var (← jInt j "id")
        | "array" => return .array (← parseTy fuel' (← jField j "elem"))
        | "ref" =>
            let h ← parseTy fuel' (← jField j "region")
            let inn ← parseTy fuel' (← jField j "inner")
            return .ref h inn
        | "enum" =>
            let nm ← jStr j "name"
            let args ← mapMList (parseTy fuel') (← jArr j "args")
            return .enumTy nm args
        | "arrow" =>
            let ps ← mapMList (parseTy fuel') (← jArr j "params")
            let ret ← parseTy fuel' (← jField j "ret")
            let eff ← parseRow fuel' (← jField j "eff")
            return .arrow ps ret eff
        | "forall" =>
            let qs ← mapMList Json.getInt? (← jArr j "tyVars")
            let ps ← mapMList (parseTy fuel') (← jArr j "params")
            let ret ← parseTy fuel' (← jField j "ret")
            let eff ← parseRow fuel' (← jField j "eff")
            return .forallTy qs ps ret eff
        | "record" => return .record (← parseRow fuel' (← jField j "row"))
        | "variant" => return .variant (← parseRow fuel' (← jField j "row"))
        | other => .error s!"unknown type tag '{other}'"
end

def parseLit (j : Json) : Except String DumpLit := do
  let tag ← jStr j "tag"
  match tag with
  | "int" => return .int (← jInt j "val")
  | "int64" => return .int64 (← jStr j "val")
  | "float" => return .float (← jStr j "val")
  | "bool" => return .bool (← jBool j "val")
  | "str" => return .str (← jStr j "val")
  | "unit" => return .unit
  | other => .error s!"unknown lit tag '{other}'"

def parsePat (fuel : Nat) (j : Json) : Except String DumpPat :=
  match fuel with
  | 0 => .error "parsePat: fuel exhausted"
  | fuel' + 1 => do
      let tag ← jStr j "tag"
      match tag with
      | "wild" => return .wild (← parseTy fuel' (← jField j "ty"))
      | "var" =>
          return .var (← jStr j "name") (← parseTy fuel' (← jField j "ty"))
      | "lit" => return .lit (← parseLit (← jField j "lit"))
      | "record" =>
          let rt ← parseTy fuel' (← jField j "ty")
          let fs ← mapMList (fun fj => do
              let l ← jStr fj "label"
              let p ← parsePat fuel' (← jField fj "pat")
              let ft ← parseTy fuel' (← jField fj "fieldTy")
              return (l, p, ft)
            ) (← jArr j "fields")
          return .record rt fs
      | "variant" =>
          let vt ← parseTy fuel' (← jField j "ty")
          let ctor ← jStr j "ctor"
          let sub ← parsePat fuel' (← jField j "pat")
          let pt ← parseTy fuel' (← jField j "payloadTy")
          return .variant vt ctor sub pt
      | "enum" =>
          let et ← parseTy fuel' (← jField j "ty")
          let en ← jStr j "enum"
          let cn ← jStr j "ctor"
          let subs ← mapMList (fun sj => do
              let p ← parsePat fuel' (← jField sj "pat")
              let ft ← parseTy fuel' (← jField sj "fieldTy")
              return (p, ft)
            ) (← jArr j "args")
          return .enumPat et en cn subs
      | "or" =>
          let p1 ← parsePat fuel' (← jField j "left")
          let p2 ← parsePat fuel' (← jField j "right")
          let t ← parseTy fuel' (← jField j "ty")
          return .orPat p1 p2 t
      | other => .error s!"unknown pattern tag '{other}'"

def parseParamPair (fuel : Nat) (j : Json) : Except String (String × DumpTy) := do
  return (← jStr j "name", ← parseTy fuel (← jField j "ty"))

def parseExpr (fuel : Nat) (j : Json) : Except String DumpExpr :=
  match fuel with
  | 0 => .error "parseExpr: fuel exhausted"
  | fuel' + 1 => do
      let tag ← jStr j "tag"
      match tag with
      | "lit" => return .lit (← parseLit (← jField j "lit"))
      | "var" => return .var (← jStr j "name") (← parseTy fuel' (← jField j "ty"))
      | "topFn" =>
          let nm ← jStr j "name"
          let ts ← mapMList (parseTy fuel') (← jArr j "tyArgs")
          let rs ← mapMList (parseRow fuel') (← jArr j "rowArgs")
          let t ← parseTy fuel' (← jField j "ty")
          return .topFn nm ts rs t
      | "prim" =>
          let op ← jStr j "op"
          let elemOpt ← match j.getObjVal? "elemTy" with
            | .ok ej =>
                match ej with
                | .null => pure none
                | _ => do let et ← parseTy fuel' ej; pure (some et)
            | .error _ => pure none
          let args ← mapMList (parseExpr fuel') (← jArr j "args")
          let t ← parseTy fuel' (← jField j "ty")
          return .prim op elemOpt args t
      | "let" =>
          let x ← jStr j "name"
          let v ← parseExpr fuel' (← jField j "val")
          let vt ← parseTy fuel' (← jField j "valTy")
          let b ← parseExpr fuel' (← jField j "body")
          let t ← parseTy fuel' (← jField j "ty")
          return .letIn x v vt b t
      | "letMut" =>
          let x ← jStr j "name"
          let v ← parseExpr fuel' (← jField j "val")
          let vt ← parseTy fuel' (← jField j "valTy")
          let b ← parseExpr fuel' (← jField j "body")
          let t ← parseTy fuel' (← jField j "ty")
          return .letMut x v vt b t
      | "mutGet" => return .mutGet (← jStr j "name") (← parseTy fuel' (← jField j "ty"))
      | "mutSet" =>
          let x ← jStr j "name"
          let v ← parseExpr fuel' (← jField j "val")
          let vt ← parseTy fuel' (← jField j "valTy")
          return .mutSet x v vt
      | "if" =>
          let c ← parseExpr fuel' (← jField j "cond")
          let tb ← parseExpr fuel' (← jField j "then")
          let eb ← parseExpr fuel' (← jField j "else")
          let t ← parseTy fuel' (← jField j "ty")
          return .ifElse c tb eb t
      | "lam" =>
          let ps ← mapMList (parseParamPair fuel') (← jArr j "params")
          let b ← parseExpr fuel' (← jField j "body")
          let eff ← parseRow fuel' (← jField j "eff")
          let t ← parseTy fuel' (← jField j "ty")
          return .lam ps b eff t
      | "app" =>
          let f ← parseExpr fuel' (← jField j "fn")
          let args ← mapMList (parseExpr fuel') (← jArr j "args")
          let eff ← parseRow fuel' (← jField j "eff")
          let t ← parseTy fuel' (← jField j "ty")
          return .app f args eff t
      | "recLit" =>
          let fs ← mapMList (fun fj => do
              return (← jStr fj "label", ← parseExpr fuel' (← jField fj "expr"))
            ) (← jArr j "fields")
          let t ← parseTy fuel' (← jField j "ty")
          return .recLit fs t
      | "recUpdate" =>
          let base ← parseExpr fuel' (← jField j "base")
          let ups ← mapMList (fun fj => do
              return (← jStr fj "label", ← parseExpr fuel' (← jField fj "expr"))
            ) (← jArr j "updates")
          let t ← parseTy fuel' (← jField j "ty")
          return .recUpdate base ups t
      | "field" =>
          let tg ← parseExpr fuel' (← jField j "target")
          let lbl ← jStr j "label"
          let t ← parseTy fuel' (← jField j "ty")
          return .field tg lbl t
      | "variant" =>
          let c ← jStr j "ctor"
          let p ← parseExpr fuel' (← jField j "payload")
          let t ← parseTy fuel' (← jField j "ty")
          return .variant c p t
      | "enum" =>
          let en ← jStr j "enum"
          let c ← jStr j "ctor"
          let args ← mapMList (parseExpr fuel') (← jArr j "args")
          let t ← parseTy fuel' (← jField j "ty")
          return .enumCtor en c args t
      | "match" =>
          let scr ← parseExpr fuel' (← jField j "scrutinee")
          let arms ← mapMList (fun aj => do
              let p ← parsePat fuel' (← jField aj "pat")
              let gj ← jField aj "guard"
              let gOpt ← match gj with
                | .null => pure none
                | _ => do let ge ← parseExpr fuel' gj; pure (some ge)
              let b ← parseExpr fuel' (← jField aj "body")
              return (p, gOpt, b)
            ) (← jArr j "arms")
          let t ← parseTy fuel' (← jField j "ty")
          return .matchExpr scr arms t
      | "traitCall" =>
          let tr ← jStr j "trait"
          let mn ← jStr j "method"
          let stTy ← parseTy fuel' (← jField j "selfTy")
          let exTys ← mapMList (parseTy fuel') (← jArr j "extraTys")
          let rArgs ← mapMList (parseRow fuel') (← jArr j "rowArgs")
          let args ← mapMList (parseExpr fuel') (← jArr j "args")
          let ef ← parseRow fuel' (← jField j "eff")
          let t ← parseTy fuel' (← jField j "ty")
          return .traitCall tr mn stTy exTys rArgs args ef t
      | "perform" =>
          let ef ← jStr j "eff"
          let op ← jStr j "op"
          let args ← mapMList (parseExpr fuel') (← jArr j "args")
          let t ← parseTy fuel' (← jField j "ty")
          return .perform ef op args t
      | "handle" =>
          let handled ← mapMList Json.getStr? (← jArr j "handled")
          let body ← parseExpr fuel' (← jField j "body")
          let clauses ← mapMList (fun cj => do
              let en ← jStr cj "eff"
              let on ← jStr cj "op"
              let tvs ← mapMList Json.getInt? (← jArr cj "tyVars")
              let rvs ← mapMList Json.getInt? (← jArr cj "rowVars")
              let ps ← mapMList (parseParamPair fuel') (← jArr cj "params")
              let ort ← parseTy fuel' (← jField cj "opRet")
              let cb ← parseExpr fuel' (← jField cj "body")
              return ({ eff := en, op := on, tyVars := tvs, rowVars := rvs, params := ps, ret := ort, body := cb } : DumpClause)
            ) (← jArr j "clauses")
          let outEff ← parseRow fuel' (← jField j "outerEff")
          let t ← parseTy fuel' (← jField j "ty")
          return .handle handled body clauses outEff t
      | "resume" =>
          let arg ← parseExpr fuel' (← jField j "arg")
          let t ← parseTy fuel' (← jField j "ty")
          return .resume arg t
      | "mask" =>
          let ef ← jStr j "eff"
          let body ← parseExpr fuel' (← jField j "body")
          let t ← parseTy fuel' (← jField j "ty")
          return .mask ef body t
      | "ty_lam" =>
          let qs ← mapMList Json.getInt? (← jArr j "tyVars")
          let body ← parseExpr fuel' (← jField j "body")
          let t ← parseTy fuel' (← jField j "ty")
          return .tyLam qs body t
      | "ty_app" =>
          let poly ← parseExpr fuel' (← jField j "expr")
          let ts ← mapMList (parseTy fuel') (← jArr j "tyArgs")
          let t ← parseTy fuel' (← jField j "ty")
          return .tyApp poly ts t
      | other => .error s!"unknown expr tag '{other}'"

def parseDumpProgram (rawJson : String) : Except String DumpProgram := do
  let j ← Json.parse rawJson
  let fuel := 4096
  let enums ← mapMList (fun ej => do
      let nm ← jStr ej "name"
      let tvs ← mapMList Json.getInt? (← jArr ej "tyVars")
      let ctors ← mapMList (fun cj => do
          let cnm ← jStr cj "name"
          let fs ← mapMList (parseTy fuel) (← jArr cj "fields")
          return { name := cnm, fields := fs : DumpEnumCtor }
        ) (← jArr ej "ctors")
      return { name := nm, tyVars := tvs, ctors := ctors : DumpEnumInfo }
    ) (← jArr j "enums")
  let effects ← mapMList (fun efj => do
      let nm ← jStr efj "name"
      let tps ← mapMList Json.getInt? (← jArr efj "tyParams")
      let ops ← mapMList (fun oj => do
          let onm ← jStr oj "name"
          let tvs ← mapMList Json.getInt? (← jArr oj "tyVars")
          let rvs ← mapMList Json.getInt? (← jArr oj "rowVars")
          let ps ← mapMList (parseTy fuel) (← jArr oj "params")
          let ret ← parseTy fuel (← jField oj "ret")
          return { name := onm, tyVars := tvs, rowVars := rvs, params := ps, ret := ret : DumpEffectOp }
        ) (← jArr efj "ops")
      return { name := nm, tyParams := tps, ops := ops : DumpEffectInfo }
    ) (← jArr j "effects")
  let traits ← match j.getObjVal? "traits" with
    | .error _ => pure []
    | .ok trArrJ =>
        mapMList (fun tj => do
            let nm ← jStr tj "name"
            let pv ← jInt tj "paramVar"
            let ms ← mapMList (fun mj => do
                let mnm ← jStr mj "name"
                let stv ← jInt mj "selfTyVar"
                let etvs ← mapMList Json.getInt? (← jArr mj "extraTyVars")
                let ebs ← mapMList (fun cj => do
                    return { traitName := ← jStr cj "trait", tyVar := ← jInt cj "tyVar" : DumpConstraint }
                  ) (← jArr mj "extraBounds")
                let rvs ← mapMList Json.getInt? (← jArr mj "rowVars")
                let ps ← mapMList (parseTy fuel) (← jArr mj "params")
                let ret ← parseTy fuel (← jField mj "ret")
                let eff ← parseRow fuel (← jField mj "eff")
                return {
                  name := mnm, selfTyVar := stv, extraTyVars := etvs, extraBounds := ebs,
                  rowVars := rvs, params := ps, ret := ret, eff := eff : DumpTraitMethod
                }
              ) (← jArr tj "methods")
            return { name := nm, paramVar := pv, methods := ms : DumpTraitInfo }
          ) (← trArrJ.getArr?).toList
  let impls ← match j.getObjVal? "impls" with
    | .error _ => pure []
    | .ok imArrJ =>
        mapMList (fun ij => do
            let tr ← jStr ij "trait"
            let hk ← jStr ij "headKey"
            let tvs ← mapMList Json.getInt? (← jArr ij "tyVars")
            let cs ← mapMList (fun cj => do
                return { traitName := ← jStr cj "trait", tyVar := ← jInt cj "tyVar" : DumpConstraint }
              ) (← jArr ij "constraints")
            let tgt ← parseTy fuel (← jField ij "targetTy")
            let ms ← mapMList (fun mmj => do
                return { methodName := ← jStr mmj "method", implFnName := ← jStr mmj "implFn" : DumpImplMethodMap }
              ) (← jArr ij "methods")
            return {
              traitName := tr, headKey := hk, tyVars := tvs, constraints := cs,
              targetTy := tgt, methods := ms : DumpImplInfo
            }
          ) (← imArrJ.getArr?).toList
  let fns ← mapMList (fun fj => do
      let isPub ← jBool fj "isPub"
      let nm ← jStr fj "name"
      let tvs ← mapMList Json.getInt? (← jArr fj "tyVars")
      let rvs ← mapMList Json.getInt? (← jArr fj "rowVars")
      let cs ← mapMList (fun cj => do
          return { traitName := ← jStr cj "trait", tyVar := ← jInt cj "tyVar" : DumpConstraint }
        ) (← jArr fj "constraints")
      let ps ← mapMList (parseParamPair fuel) (← jArr fj "params")
      let ret ← parseTy fuel (← jField fj "ret")
      let eff ← parseRow fuel (← jField fj "eff")
      let body ← parseExpr fuel (← jField fj "body")
      return {
        isPub := isPub, name := nm, tyVars := tvs, rowVars := rvs,
        constraints := cs, params := ps, ret := ret, eff := eff, body := body : DumpFnDecl
      }
    ) (← jArr j "fns")
  return { enums := enums, effects := effects, traits := traits, impls := impls, fns := fns }

end Rowa.Bridge
