import Check.Kernel
import Check.DumpTy

/-!
# Lowering of Types and Effect Rows (`Check/Lower/Ty.lean`)

`DumpTy` to `CoreTy`: De Bruijn indices for the type and row variables in scope
(`LowerConfig`), tuples for parameter lists, opaque nominal types for enum instances, and one
kernel effect label per operation of an effect instance (`effOpLabel`).
-/

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

inductive TyBinder where
  | tyVar  (id : Int)
  | region (id : Int)
  deriving DecidableEq, Repr

def findBinderIdx : List TyBinder → TyBinder → Option Nat
  | [], _ => none
  | x :: xs, target => if x == target then some 0 else (findBinderIdx xs target).map (· + 1)

def findIntIdx : List Int → Int → Option Nat
  | [], _ => none
  | x :: xs, target => if x == target then some 0 else (findIntIdx xs target).map (· + 1)

def regionPaySuffix (keepRegs : List Int) : DumpTy → String
  | .region h => if keepRegs.contains h then s!"r{h}" else s!"escaped_r{h}"
  | .var tv   => s!"tv{tv}"
  | _         => "other"

def stRegionLabel (keepRegs : List Int) (hTy : DumpTy) : String :=
  s!"Region(St)${regionPaySuffix keepRegs hTy}"

def scopeRegionLabel (keepRegs : List Int) (hTy : DumpTy) : String :=
  s!"Region(AsyncScope)${regionPaySuffix keepRegs hTy}"

def tupleCoreTy : List CoreTy → CoreTy
  | [] => .unit
  | [t] => t
  | t :: ts => .pair t (tupleCoreTy ts)

def tupleAnnExpr : List AnnotatedExpr → AnnotatedExpr
  | [] => .unit
  | [e] => e
  | e :: es => .pair e (tupleAnnExpr es)

mutual
  def encodeCoreTyKey (fuel : Nat) (t : CoreTy) : String :=
    match fuel with
    | 0 => "_"
    | fuel' + 1 =>
        match t with
        | .unit => "U"
        | .int => "I"
        | .int64 => "L"
        | .float => "F"
        | .bool => "B"
        | .str => "S"
        | .bytes => "Y"
        | .tvar i => s!"v{i}"
        | .region h => s!"r{h}"
        | .nominal nm => s!"N({nm})"
        | .pair a b => s!"P({encodeCoreTyKey fuel' a},{encodeCoreTyKey fuel' b})"
        | .arrow d c e => s!"A({encodeCoreTyKey fuel' d},{encodeCoreTyKey fuel' c},{encodeRowKey fuel' e})"
        | .record r => s!"R({encodeRowKey fuel' r})"
        | .variant r => s!"V({encodeRowKey fuel' r})"
        | .array el => s!"Arr({encodeCoreTyKey fuel' el})"
        | .chanR el => s!"CR({encodeCoreTyKey fuel' el})"
        | .chanW el => s!"CW({encodeCoreTyKey fuel' el})"
        | .stCap h => s!"St({h})"
        | .ref h el => s!"Ref({h},{encodeCoreTyKey fuel' el})"
        | .scope h => s!"Sc({h})"
        | .task h el => s!"Tk({h},{encodeCoreTyKey fuel' el})"
        | .forallTy b => s!"FT({encodeCoreTyKey fuel' b})"
        | .forallRow b => s!"FR({encodeCoreTyKey fuel' b})"

  def encodeRowKey (fuel : Nat) (r : Row CoreTy) : String :=
    match fuel with
    | 0 => "_"
    | fuel' + 1 =>
        match r with
        | .empty => "0"
        | .var v => s!"rv{v}"
        | .extend l p tl => s!"{l}:{encodeCoreTyKey fuel' p}|{encodeRowKey fuel' tl}"
end

structure LowerConfig where
  tyBinders        : List TyBinder
  /-- Root function-level type binders, kept fixed across inner `tyLam` scopes so effect
      operation label keys (`effOpLabel`) remain invariant under inner binders. -/
  keyTyBinders     : List TyBinder
  rowVars          : List Int
  /-- Operation names of every declared effect, in declaration order. -/
  effOps           : List (String × List String) := []
  /-- Lexical `let mut` capture labels (`Local(x)$id`) discharged by an enclosing kernel `handle`.
      Only these are kept in lowered effect rows; every other local phantom label is erased. -/
  keepLocals       : List String := []
  /-- Enclosing `runSt` region ids whose capability labels `Region(St)$r<h>` are in scope. -/
  keepStRegions    : List Int := []
  /-- Enclosing `asyncScope` region ids whose capability labels `Region(AsyncScope)$r<h>` are in scope. -/
  keepScopeRegions : List Int := []
  /-- Rank-2 phantom/region binders introduced by `<h>(...) -> ...` arrow types. -/
  rank2Vars        : List Int := []
  /-- Innermost-first stack of enclosing `tyLam` scopes (`true` for a `runSt` / `asyncScope`
      region quantifier, `false` for an operation-polymorphic handler clause quantifier). -/
  regQuantStack    : List Bool := []

def LowerConfig.forKey (cfg : LowerConfig) : LowerConfig :=
  { cfg with tyBinders := cfg.keyTyBinders }

/-- Kernel effect label of one effect instance `E<args>` that declares no operation. -/
def effInstLabel (eff : String) (argKeys : List String) : String :=
  if argKeys.isEmpty then eff else eff ++ "<" ++ String.intercalate "," argKeys ++ ">"

/-- Kernel effect label of operation `op` of the effect instance `E<args>`. The kernel calculus
    gives each effect label exactly one `(paramTy, retTy)` signature, so every operation of every
    effect instance is its own label, and the effect's type arguments are part of the label. -/
def effOpLabel (eff : String) (argKeys : List String) (op : String) : String :=
  effInstLabel eff argKeys ++ "::" ++ op

mutual
  def lowerDumpTyFull (fuel : Nat) (cfg : LowerConfig) (t : DumpTy) : CoreTy :=
    match fuel with
    | 0 => .unit
    | fuel' + 1 =>
        match t with
        | .unit => .unit
        | .int => .int
        | .int64 => .int64
        | .float => .float
        | .bool => .bool
        | .str => .str
        | .bytes => .bytes
        | .var id =>
            match findBinderIdx cfg.tyBinders (.tyVar id) with
            | some idx => .tvar idx
            | none =>
                if cfg.rank2Vars.contains id then .unit
                else if id < 0 then .nominal s!"?w{id}" else .nominal s!"?u{id}"
        | .region h =>
            match findBinderIdx cfg.tyBinders (.region h) with
            | some idx => .tvar idx
            | none => .region h.toNat
        | .array el => .array (lowerDumpTyFull fuel' cfg el)
        | .ref hTy el =>
            .variant (.extend "$Ref"
              (.pair (lowerDumpTyFull fuel' cfg hTy) (lowerDumpTyFull fuel' cfg el)) .empty)
        | .enumTy "Stream" [el] => .chanR (lowerDumpTyFull fuel' cfg el)
        | .enumTy "StreamWriter" [el] => .chanW (lowerDumpTyFull fuel' cfg el)
        | .enumTy "Future" [el] => .chanR (lowerDumpTyFull fuel' cfg el)
        | .enumTy "FutureWriter" [el] => .chanW (lowerDumpTyFull fuel' cfg el)
        | .enumTy nm [] => .nominal nm
        | .enumTy nm args =>
            .variant (.extend s!"$Enum:{nm}"
              (tupleCoreTy (args.map (lowerDumpTyFull fuel' cfg))) .empty)
        | .arrow ps ret eff =>
            .arrow
              (tupleCoreTy (ps.map (lowerDumpTyFull fuel' cfg)))
              (lowerDumpTyFull fuel' cfg ret)
              (lowerEffRowFull fuel' cfg eff)
        | .forallTy qVars ps ret eff =>
            let cfgInner : LowerConfig := {
              cfg with
              tyBinders := qVars.reverse.map TyBinder.tyVar ++ cfg.tyBinders
              rank2Vars := qVars ++ cfg.rank2Vars
            }
            let arrowCore := CoreTy.arrow
              (tupleCoreTy (ps.map (lowerDumpTyFull fuel' cfgInner)))
              (lowerDumpTyFull fuel' cfgInner ret)
              (lowerEffRowFull fuel' cfgInner eff)
            qVars.foldr (fun _ acc => .forallTy acc) arrowCore
        | .record row => .record (lowerDataRowFull fuel' cfg row)
        | .variant row => .variant (lowerDataRowFull fuel' cfg row)

  def lowerDataRowFull (fuel : Nat) (cfg : LowerConfig) (r : DumpRow DumpTy) : Row CoreTy :=
    match fuel with
    | 0 => .empty
    | fuel' + 1 =>
        let (_, tlOpt) := flattenDumpRow r
        let base : Row CoreTy :=
          match tlOpt with
          | none => .empty
          | some rv =>
              match findIntIdx cfg.rowVars rv with
              | some idx => .var idx
              | none => .empty
        let fields := canonDumpRowFields r
        fields.foldr (fun (l, ft) acc => .extend l (lowerDumpTyFull fuel' cfg ft) acc) base

  def lowerEffRowFull (fuel : Nat) (cfg : LowerConfig) (r : DumpRow DumpTy) : Row CoreTy :=
    match fuel with
    | 0 => .empty
    | fuel' + 1 =>
        let (items, tlOpt) := flattenDumpRow r
        let base : Row CoreTy :=
          match tlOpt with
          | none => .empty
          | some rv =>
              match findIntIdx cfg.rowVars rv with
              | some idx => .var idx
              | none => .empty
        let labels := items.flatMap (fun (n, pay) =>
          if hasLocalPrefix n then
            if cfg.keepLocals.contains n then [n] else []
          else if n == "St" then
            match pay with
            | .var qv => if cfg.rank2Vars.contains qv then [] else [stRegionLabel cfg.keepStRegions pay]
            | _ => [stRegionLabel cfg.keepStRegions pay]
          else if n == "AsyncScope" then
            match pay with
            | .var qv => if cfg.rank2Vars.contains qv then [] else [scopeRegionLabel cfg.keepScopeRegions pay]
            | _ => [scopeRegionLabel cfg.keepScopeRegions pay]
          else if isPhantomEffName n || !IsUserEff n then []
          else
            let argKeys := match pay with
              | .enumTy "$args" as => as.map (fun a => encodeCoreTyKey tyKeyFuel (lowerDumpTyFull fuel' cfg.forKey a))
              | _ => []
            match cfg.effOps.find? (fun (en, _) => en == n) with
            | some (_, ops) =>
                if ops.isEmpty then [effInstLabel n argKeys] else ops.map (effOpLabel n argKeys)
            | none => [effInstLabel n argKeys])
        let multiset := labels.foldl (fun acc n =>
          if (hasLocalPrefix n || hasRegionPrefix n) && acc.contains n then acc else acc ++ [n]) []
        let sorted := sortStrings multiset
        sorted.foldr (fun l acc => .extend l .unit acc) base
end

def encodeDumpTyKey (cfg : LowerConfig) (t : DumpTy) : String :=
  encodeCoreTyKey tyKeyFuel (lowerDumpTyFull tyWalkFuel cfg.forKey t)

def collectPatVars (fuel : Nat) (p : DumpPat) (tvs rvs : List Int) : List Int × List Int :=
  match fuel with
  | 0 => (tvs, rvs)
  | fuel' + 1 =>
      match p with
      | .wild t | .var _ t => (collectTyVarsInTy tyWalkFuel t tvs, collectRowVarsInTy tyWalkFuel t rvs)
      | .lit _ => (tvs, rvs)
      | .record rt fs =>
          let t1 := collectTyVarsInTy tyWalkFuel rt tvs
          let r1 := collectRowVarsInTy tyWalkFuel rt rvs
          fs.foldl (fun (ta, ra) (_, sp, ft) =>
              let (tb, rb) := collectPatVars fuel' sp ta ra
              (collectTyVarsInTy tyWalkFuel ft tb, collectRowVarsInTy tyWalkFuel ft rb)
            ) (t1, r1)
      | .variant vt _ sp pt =>
          let (t1, r1) := collectPatVars fuel' sp (collectTyVarsInTy tyWalkFuel vt tvs) (collectRowVarsInTy tyWalkFuel vt rvs)
          (collectTyVarsInTy tyWalkFuel pt t1, collectRowVarsInTy tyWalkFuel pt r1)
      | .enumPat et _ _ subs =>
          subs.foldl (fun (ta, ra) (sp, ft) =>
              let (tb, rb) := collectPatVars fuel' sp ta ra
              (collectTyVarsInTy tyWalkFuel ft tb, collectRowVarsInTy tyWalkFuel ft rb)
            ) (collectTyVarsInTy tyWalkFuel et tvs, collectRowVarsInTy tyWalkFuel et rvs)
      | .orPat p₁ p₂ t =>
          let (t1, r1) := collectPatVars fuel' p₁ tvs rvs
          let (t2, r2) := collectPatVars fuel' p₂ t1 r1
          (collectTyVarsInTy tyWalkFuel t t2, collectRowVarsInTy tyWalkFuel t r2)

def collectExprVars (fuel : Nat) (e : DumpExpr) (tvs rvs : List Int) : List Int × List Int :=
  match fuel with
  | 0 => (tvs, rvs)
  | fuel' + 1 =>
      let addTy (t : DumpTy) (p : List Int × List Int) :=
        (collectTyVarsInTy tyWalkFuel t p.1, collectRowVarsInTy tyWalkFuel t p.2)
      let addRow (r : DumpRow DumpTy) (p : List Int × List Int) :=
        (collectTyVarsInRow tyWalkFuel r p.1, collectRowVarsInRow tyWalkFuel r p.2)
      match e with
      | .lit _ => (tvs, rvs)
      | .var _ t | .mutGet _ t => addTy t (tvs, rvs)
      | .mutSet _ v vt => addTy vt (collectExprVars fuel' v tvs rvs)
      | .topFn _ ts rs t =>
          let p1 := ts.foldl (fun p x => addTy x p) (tvs, rvs)
          let p2 := rs.foldl (fun p x => addRow x p) p1
          addTy t p2
      | .prim _ elOpt args t =>
          let p0 := match elOpt with | some et => addTy et (tvs, rvs) | none => (tvs, rvs)
          let p1 := args.foldl (fun p x => collectExprVars fuel' x p.1 p.2) p0
          addTy t p1
      | .letIn _ v vt b t | .letMut _ v vt b t =>
          let p1 := collectExprVars fuel' v tvs rvs
          let p2 := addTy vt p1
          addTy t (collectExprVars fuel' b p2.1 p2.2)
      | .ifElse c tb eb t =>
          let p1 := collectExprVars fuel' c tvs rvs
          let p2 := collectExprVars fuel' tb p1.1 p1.2
          addTy t (collectExprVars fuel' eb p2.1 p2.2)
      | .lam ps b eff t =>
          let p1 := ps.foldl (fun p (_, pt) => addTy pt p) (tvs, rvs)
          let p2 := addRow eff p1
          addTy t (collectExprVars fuel' b p2.1 p2.2)
      | .tyLam qs b t =>
          let sub := addTy t (collectExprVars fuel' b [] [])
          let tvs' := sub.1.foldl (fun a v => if qs.contains v || a.contains v then a else a ++ [v]) tvs
          let rvs' := sub.2.foldl (fun a rv => if a.contains rv then a else a ++ [rv]) rvs
          (tvs', rvs')
      | .tyApp x ts t =>
          let p1 := collectExprVars fuel' x tvs rvs
          let p2 := ts.foldl (fun p ty => addTy ty p) p1
          addTy t p2
      | .app f args eff t =>
          let p1 := collectExprVars fuel' f tvs rvs
          let p2 := args.foldl (fun p x => collectExprVars fuel' x p.1 p.2) p1
          addTy t (addRow eff p2)
      | .recLit fs t =>
          addTy t (fs.foldl (fun p (_, fe) => collectExprVars fuel' fe p.1 p.2) (tvs, rvs))
      | .recUpdate base ups t =>
          let p1 := collectExprVars fuel' base tvs rvs
          addTy t (ups.foldl (fun p (_, ue) => collectExprVars fuel' ue p.1 p.2) p1)
      | .field tg _ t => addTy t (collectExprVars fuel' tg tvs rvs)
      | .variant _ pay t => addTy t (collectExprVars fuel' pay tvs rvs)
      | .enumCtor _ _ args t =>
          addTy t (args.foldl (fun p x => collectExprVars fuel' x p.1 p.2) (tvs, rvs))
      | .matchExpr scr arms t =>
          let p1 := collectExprVars fuel' scr tvs rvs
          let p2 := arms.foldl (fun p (pat, gOpt, body) =>
              let pa := collectPatVars tyWalkFuel pat p.1 p.2
              let pb := match gOpt with | some ge => collectExprVars fuel' ge pa.1 pa.2 | none => pa
              collectExprVars fuel' body pb.1 pb.2
            ) p1
          addTy t p2
      | .traitCall _ _ selfTy extraTys rowArgs args ef t =>
          let p1 := addTy selfTy (tvs, rvs)
          let p2 := extraTys.foldl (fun p x => addTy x p) p1
          let p3 := rowArgs.foldl (fun p x => addRow x p) p2
          let p4 := args.foldl (fun p x => collectExprVars fuel' x p.1 p.2) p3
          addTy t (addRow ef p4)
      | .perform _ _ args t =>
          addTy t (args.foldl (fun p x => collectExprVars fuel' x p.1 p.2) (tvs, rvs))
      | .handle _ body clauses outEff t =>
          let p1 := collectExprVars fuel' body tvs rvs
          let p2 := clauses.foldl (fun p cl =>
              let pa := cl.params.foldl (fun q (_, pt) => addTy pt q) p
              let pb := addTy cl.ret pa
              collectExprVars fuel' cl.body pb.1 pb.2
            ) p1
          addTy t (addRow outEff p2)
      | .resume arg t => addTy t (collectExprVars fuel' arg tvs rvs)
      | .mask _ body t => addTy t (collectExprVars fuel' body tvs rvs)

def collectPatBindings : Nat → DumpPat → List (String × DumpTy)
  | 0, _ => []
  | _ + 1, .wild _ | _ + 1, .lit _ => []
  | _ + 1, .var x t => [(x, t)]
  | fuel' + 1, .record _ fs => fs.foldl (fun acc (_, sp, _) => acc ++ collectPatBindings fuel' sp) []
  | fuel' + 1, .variant _ _ sp _ => collectPatBindings fuel' sp
  | fuel' + 1, .enumPat _ _ _ subs => subs.foldl (fun acc (sp, _) => acc ++ collectPatBindings fuel' sp) []
  | fuel' + 1, .orPat p₁ _ _ => collectPatBindings fuel' p₁

end Rowa.Check
