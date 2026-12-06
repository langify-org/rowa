import Rowa.Syntax
import Std.Data.HashMap

namespace Rowa

/-! ## Unified Row-Polymorphic Types + Sound Extensions (`Array<T>`, `Extern<Tag>`) -/

mutual
inductive Ty where
  | int
  | bool
  | str
  | unit
  | extern  (tag : String) -- Branded opaque host handle `Extern<DomNode>`
  | array   (elem : Ty)    -- Immutable, invariant `Array<T>`
  | var     (id : Nat)
  | arrow   (params : List Ty) (ret : Ty) (eff : Row)
  | record  (row : Row)
  | variant (row : Row)
  deriving Repr, BEq, Inhabited

inductive Row where
  | empty
  | var    (id : Nat)
  | extend (label : String) (ty : Ty) (tail : Row)
  deriving Repr, BEq, Inhabited
end

/-- FFI boundary firewall: only primitives and nominal opaque `Extern<Tag>` handles may cross `extern effect`. -/
def isFfiSafeTy : Ty → Bool
  | .int | .bool | .str | .unit | .extern _ => true
  | _ => false

/-- Polymorphic type scheme `∀ αs ρs. T`. -/
structure Scheme where
  tyVars  : List Nat
  rowVars : List Nat
  ty      : Ty
  deriving Repr, Inhabited

inductive TPattern where
  | tag      (ctor : String) (bindVar : Option String) (payloadTy : Ty)
  | wildcard (bindVar : Option String) (scrutTy : Ty)
  deriving Repr, Inhabited

mutual
/-- Elaborated expression annotated with inferred types and instantiation arguments. -/
inductive TExpr where
  | litInt     (val : Int)
  | litBool    (val : Bool)
  | litStr     (val : String)
  | litUnit
  | localVar   (name : String) (ty : Ty)
  | selfRef    (name : String) (ty : Ty)
  | topFnRef   (name : String) (instTyArgs : List Ty) (instRowArgs : List Row) (ty : Ty)
  | builtin    (name : String) (args : List TExpr) (ty : Ty)
  | unaryNeg   (expr : TExpr)
  | unaryNot   (expr : TExpr)
  | binOp      (op : BinOp) (lhs rhs : TExpr) (ty : Ty)
  | letIn      (name : String) (val : TExpr) (valTy : Ty) (body : TExpr) (ty : Ty)
  | ifThenElse (cond thenBr elseBr : TExpr) (ty : Ty)
  | lam        (params : List (String × Ty)) (body : TExpr) (eff : Row) (ty : Ty)
  | app        (fn : TExpr) (args : List TExpr) (eff : Row) (ty : Ty)
  | arrLit     (elems : List TExpr) (elemTy : Ty) (ty : Ty)
  | arrIndex   (target : TExpr) (index : TExpr) (ty : Ty)
  | recLit     (fields : List (String × TExpr)) (ty : Ty)
  | recUpdate  (base : TExpr) (fields : List (String × TExpr)) (ty : Ty)
  | field      (target : TExpr) (label : String) (ty : Ty)
  | tag        (ctor : String) (payload : TExpr) (ty : Ty)
  | matchExpr  (scrutinee : TExpr) (arms : List (TPattern × TExpr)) (ty : Ty)
  | perform    (effName : String) (opName : String) (args : List TExpr) (ty : Ty)
  | handleWith (handledEffs : List String) (body : TExpr) (clauses : List THandlerClause) (outerEff : Row) (ty : Ty)
  | resume     (arg : TExpr) (ty : Ty)
  deriving Repr

inductive THandlerClause where
  | mk (effName : String) (opName : String) (params : List (String × Ty)) (opRetTy : Ty) (body : TExpr)
  deriving Repr
end

instance : Inhabited TExpr := ⟨.litUnit⟩
instance : Inhabited THandlerClause := ⟨.mk "" "" [] .unit .litUnit⟩

def TExpr.ty : TExpr → Ty
  | .litInt _              => .int
  | .litBool _             => .bool
  | .litStr _              => .str
  | .litUnit               => .unit
  | .localVar _ t          => t
  | .selfRef _ t           => t
  | .topFnRef _ _ _ t      => t
  | .builtin _ _ t         => t
  | .unaryNeg _            => .int
  | .unaryNot _            => .bool
  | .binOp _ _ _ t         => t
  | .letIn _ _ _ _ t       => t
  | .ifThenElse _ _ _ t    => t
  | .lam _ _ _ t           => t
  | .app _ _ _ t           => t
  | .arrLit _ _ t          => t
  | .arrIndex _ _ t        => t
  | .recLit _ t            => t
  | .recUpdate _ _ t       => t
  | .field _ _ t           => t
  | .tag _ _ t             => t
  | .matchExpr _ _ t       => t
  | .perform _ _ _ t       => t
  | .handleWith _ _ _ _ t  => t
  | .resume _ t            => t

/-- Elaborated effect operation signature. -/
structure TEffectOpInfo where
  name     : String
  tyVars   : List Nat
  rowVars  : List Nat
  paramTys : List Ty
  retTy    : Ty
  deriving Repr, Inhabited

structure TEffectInfo where
  isPub    : Bool := false
  isExtern : Bool := false
  name     : String
  ops      : List TEffectOpInfo
  deriving Repr, Inhabited

/-- Elaborated polymorphic function declaration. -/
structure TFnDecl where
  isPub   : Bool
  name    : String
  tyVars  : List Nat
  rowVars : List Nat
  params  : List (String × Ty)
  retTy   : Ty
  effRow  : Row
  body    : TExpr
  deriving Repr, Inhabited

structure TProgram where
  effects : List TEffectInfo
  fns     : List TFnDecl
  deriving Repr, Inhabited

/-- Exported public signature surface of a checked module. -/
structure ModuleInterface where
  modPath    : String
  pubAliases : List TypeAliasDecl := []
  pubEffects : List TEffectInfo := []
  pubFns     : List (String × Scheme) := []
  deriving Repr, Inhabited

/-! ## Pretty-printing Types & Rows -/

mutual
partial def ppTy : Ty → String
  | .int        => "Int"
  | .bool       => "Bool"
  | .str        => "String"
  | .unit       => "Unit"
  | .extern tag => s!"Extern<{tag}>"
  | .array elem => s!"Array<{ppTy elem}>"
  | .var id     => s!"t{id}"
  | .arrow ps ret eff =>
    let psStr := String.intercalate ", " (ps.map ppTy)
    let effStr := ppEffRow eff
    s!"({psStr}) -> {ppTy ret}{effStr}"
  | .record r =>
    let (items, tail) := flattenRow r
    let fs := items.map fun (k, t) => s!"{k}: {ppTy t}"
    let tailStr := match tail with
      | none    => ""
      | some rv => if fs.isEmpty then s!"r{rv}" else s!" | r{rv}"
    "{ " ++ String.intercalate ", " fs ++ tailStr ++ " }"
  | .variant r =>
    let (items, tail) := flattenRow r
    let cs := items.map fun (k, t) =>
      match t with
      | .unit => k
      | _     => s!"{k}({ppTy t})"
    let tailStr := match tail with
      | none    => ""
      | some rv => if cs.isEmpty then s!"r{rv}" else s!" | r{rv}"
    "[ " ++ String.intercalate " | " cs ++ tailStr ++ " ]"

partial def ppEffRow (r : Row) : String :=
  let (items, tail) := flattenRow r
  let names := items.map Prod.fst
  match names, tail with
  | [], none    => ""
  | [], some rv => s!" / \{r{rv}}"
  | _, none     => " / { " ++ String.intercalate ", " names ++ " }"
  | _, some rv  => " / { " ++ String.intercalate ", " names ++ s!" | r{rv} }"

partial def flattenRow : Row → List (String × Ty) × Option Nat
  | .empty          => ([], none)
  | .var rv         => ([], some rv)
  | .extend l t tl  =>
    let (rest, v) := flattenRow tl
    ((l, t) :: rest, v)
end

/-! ## Inference Monad & Substitution -/

inductive EnvEntry where
  | localMono (ty : Ty)
  | selfMono  (ty : Ty)
  | topPoly   (scheme : Scheme)
  | builtinFn (name : String) (arity : Nat)
  deriving Repr, Inhabited

structure InferState where
  nextId    : Nat := 0
  tySubst   : Std.HashMap Nat Ty := {}
  rowSubst  : Std.HashMap Nat Row := {}

structure InferCtx where
  env         : Std.HashMap String EnvEntry := {}
  effects     : Std.HashMap String TEffectInfo := {}
  typeAliases : Std.HashMap String TypeAliasDecl := {}
  currEff     : Row := .empty
  resumeCtx   : Option (Ty × Ty) := none

abbrev InferM (α : Type) := ReaderT InferCtx (StateT InferState (Except String)) α

private def freshId : InferM Nat := do
  let st ← get
  modify fun s => { s with nextId := s.nextId + 1 }
  return st.nextId

private def freshTyVar : InferM Ty := .var <$> freshId
private def freshRowVar : InferM Row := .var <$> freshId

mutual
partial def applySubstTy (subst : InferState) : Ty → Ty
  | .int        => .int
  | .bool       => .bool
  | .str        => .str
  | .unit       => .unit
  | .extern tag => .extern tag
  | .array elem => .array (applySubstTy subst elem)
  | .var id     =>
    match subst.tySubst.get? id with
    | some t => applySubstTy subst t
    | none   => .var id
  | .arrow ps ret eff =>
    .arrow (ps.map (applySubstTy subst)) (applySubstTy subst ret) (applySubstRow subst eff)
  | .record r  => .record (applySubstRow subst r)
  | .variant r => .variant (applySubstRow subst r)

partial def applySubstRow (subst : InferState) : Row → Row
  | .empty         => .empty
  | .var id        =>
    match subst.rowSubst.get? id with
    | some r => applySubstRow subst r
    | none   => .var id
  | .extend l t tl =>
    .extend l (applySubstTy subst t) (applySubstRow subst tl)
end

partial def applySubstTExpr (subst : InferState) : TExpr → TExpr
  | .litInt n        => .litInt n
  | .litBool b       => .litBool b
  | .litStr s        => .litStr s
  | .litUnit         => .litUnit
  | .localVar x t    => .localVar x (applySubstTy subst t)
  | .selfRef f t     => .selfRef f (applySubstTy subst t)
  | .topFnRef f ts rs t =>
    .topFnRef f (ts.map (applySubstTy subst)) (rs.map (applySubstRow subst)) (applySubstTy subst t)
  | .builtin b args t =>
    .builtin b (args.map (applySubstTExpr subst)) (applySubstTy subst t)
  | .unaryNeg e      => .unaryNeg (applySubstTExpr subst e)
  | .unaryNot e      => .unaryNot (applySubstTExpr subst e)
  | .binOp op l r t  => .binOp op (applySubstTExpr subst l) (applySubstTExpr subst r) (applySubstTy subst t)
  | .letIn x v vt b t =>
    .letIn x (applySubstTExpr subst v) (applySubstTy subst vt) (applySubstTExpr subst b) (applySubstTy subst t)
  | .ifThenElse c tb eb t =>
    .ifThenElse (applySubstTExpr subst c) (applySubstTExpr subst tb) (applySubstTExpr subst eb) (applySubstTy subst t)
  | .lam ps b eff t =>
    .lam (ps.map fun (p, pt) => (p, applySubstTy subst pt)) (applySubstTExpr subst b) (applySubstRow subst eff) (applySubstTy subst t)
  | .app f args eff t =>
    .app (applySubstTExpr subst f) (args.map (applySubstTExpr subst)) (applySubstRow subst eff) (applySubstTy subst t)
  | .arrLit es et t =>
    .arrLit (es.map (applySubstTExpr subst)) (applySubstTy subst et) (applySubstTy subst t)
  | .arrIndex tgt idx t =>
    .arrIndex (applySubstTExpr subst tgt) (applySubstTExpr subst idx) (applySubstTy subst t)
  | .recLit fs t =>
    .recLit (fs.map fun (k, e) => (k, applySubstTExpr subst e)) (applySubstTy subst t)
  | .recUpdate base fs t =>
    .recUpdate (applySubstTExpr subst base) (fs.map fun (k, e) => (k, applySubstTExpr subst e)) (applySubstTy subst t)
  | .field tgt lbl t =>
    .field (applySubstTExpr subst tgt) lbl (applySubstTy subst t)
  | .tag ctor p t =>
    .tag ctor (applySubstTExpr subst p) (applySubstTy subst t)
  | .matchExpr scr arms t =>
    let arms' := arms.map fun (pat, body) =>
      let pat' := match pat with
        | .tag c bv pt     => TPattern.tag c bv (applySubstTy subst pt)
        | .wildcard bv st  => TPattern.wildcard bv (applySubstTy subst st)
      (pat', applySubstTExpr subst body)
    .matchExpr (applySubstTExpr subst scr) arms' (applySubstTy subst t)
  | .perform eff op args t =>
    .perform eff op (args.map (applySubstTExpr subst)) (applySubstTy subst t)
  | .handleWith effs body cs outEff t =>
    let cs' := cs.map fun (.mk en on ps ort b) =>
      THandlerClause.mk
        en
        on
        (ps.map fun (p, pt) => (p, applySubstTy subst pt))
        (applySubstTy subst ort)
        (applySubstTExpr subst b)
    .handleWith effs (applySubstTExpr subst body) cs' (applySubstRow subst outEff) (applySubstTy subst t)
  | .resume arg t =>
    .resume (applySubstTExpr subst arg) (applySubstTy subst t)

private def zonkTy (t : Ty) : InferM Ty := do
  return applySubstTy (← get) t

private def zonkRow (r : Row) : InferM Row := do
  return applySubstRow (← get) r

/-! ## Free Variables & Occurs Checks -/

mutual
partial def occursTyInTy (v : Nat) : Ty → Bool
  | .int | .bool | .str | .unit | .extern _ => false
  | .array elem    => occursTyInTy v elem
  | .var id        => v == id
  | .arrow ps r ef => ps.any (occursTyInTy v) || occursTyInTy v r || occursTyInRow v ef
  | .record row    => occursTyInRow v row
  | .variant row   => occursTyInRow v row

partial def occursTyInRow (v : Nat) : Row → Bool
  | .empty         => false
  | .var _         => false
  | .extend _ t tl => occursTyInTy v t || occursTyInRow v tl
end

mutual
partial def occursRowInTy (rv : Nat) : Ty → Bool
  | .int | .bool | .str | .unit | .extern _ | .var _ => false
  | .array elem    => occursRowInTy rv elem
  | .arrow ps r ef => ps.any (occursRowInTy rv) || occursRowInTy rv r || occursRowInRow rv ef
  | .record row    => occursRowInRow rv row
  | .variant row   => occursRowInRow rv row

partial def occursRowInRow (rv : Nat) : Row → Bool
  | .empty         => false
  | .var id        => rv == id
  | .extend _ t tl => occursRowInTy rv t || occursRowInRow rv tl
end

private partial def rowTailVar : Row → Option Nat
  | .empty         => none
  | .var rv        => some rv
  | .extend _ _ tl => rowTailVar tl

/-! ## Unified Row & Type Unification (`unifyTy` / `unifyRow`) -/

private def bindTyVar (v : Nat) (t : Ty) : InferM Unit := do
  if t == .var v then return ()
  if occursTyInTy v t then
    throw s!"type error: infinite type t{v} = {ppTy t}"
  modify fun s => { s with tySubst := s.tySubst.insert v t }

private def bindRowVar (rv : Nat) (r : Row) : InferM Unit := do
  if r == .var rv then return ()
  if occursRowInRow rv r then
    throw s!"type error: infinite row r{rv}"
  modify fun s => { s with rowSubst := s.rowSubst.insert rv r }

mutual
partial def extractRowLabel (ctxDesc : String) (forbidTailVar : Option Nat) (lbl : String) (r : Row)
    : InferM (Ty × Row) := do
  let r ← zonkRow r
  match r with
  | .empty =>
    throw s!"type error: missing {ctxDesc} '{lbl}'"
  | .extend l t tail =>
    if l == lbl then
      return (t, tail)
    else
      let (foundTy, restTail) ← extractRowLabel ctxDesc forbidTailVar lbl tail
      return (foundTy, .extend l t restTail)
  | .var rv =>
    if forbidTailVar == some rv then
      throw s!"type error: cannot unify distinct row extensions on shared row variable r{rv} (missing '{lbl}')"
    let freshT ← freshTyVar
    let freshR ← freshRowVar
    bindRowVar rv (.extend lbl freshT freshR)
    return (freshT, freshR)

partial def unifyRow (ctxDesc : String) (r1 r2 : Row) : InferM Unit := do
  let r1 ← zonkRow r1
  let r2 ← zonkRow r2
  match r1, r2 with
  | .empty, .empty => return ()
  | .var v1, .var v2 =>
    if v1 != v2 then bindRowVar v1 (.var v2)
  | .var v1, _ => bindRowVar v1 r2
  | _, .var v2 => bindRowVar v2 r1
  | .extend lbl t1 tail1, _ =>
    let tail1Var := rowTailVar tail1
    let (t2, tail2) ← extractRowLabel ctxDesc tail1Var lbl r2
    unifyTy t1 t2
    unifyRow ctxDesc tail1 tail2
  | .empty, .extend lbl _ _ =>
    throw s!"type error: unexpected {ctxDesc} '{lbl}'"

partial def unifyTy (t1 t2 : Ty) : InferM Unit := do
  let t1 ← zonkTy t1
  let t2 ← zonkTy t2
  match t1, t2 with
  | .int, .int   => return ()
  | .bool, .bool => return ()
  | .str, .str   => return ()
  | .unit, .unit => return ()
  | .extern tag1, .extern tag2 =>
    if tag1 == tag2 then return ()
    else throw s!"type error: opaque Extern<{tag1}> cannot unify with Extern<{tag2}>"
  -- Invariant unification on `Array<T>` eliminates covariant array unsoundness!
  | .array e1, .array e2 =>
    unifyTy e1 e2
  | .var v1, .var v2 =>
    if v1 != v2 then bindTyVar v1 (.var v2)
  | .var v, t => bindTyVar v t
  | t, .var v => bindTyVar v t
  | .arrow ps1 ret1 eff1, .arrow ps2 ret2 eff2 =>
    if ps1.length != ps2.length then
      throw s!"type error: function arity mismatch ({ps1.length} vs {ps2.length})"
    for (p1, p2) in ps1.zip ps2 do
      unifyTy p1 p2
    unifyTy ret1 ret2
    unifyRow "effect" eff1 eff2
  | .record r1, .record r2   => unifyRow "record field" r1 r2
  | .variant r1, .variant r2 => unifyRow "variant case" r1 r2
  | _, _ =>
    throw s!"type error: cannot unify {ppTy t1} with {ppTy t2}"
end

/-! ## Generalization & Instantiation -/

private def insertUnique (xs : List Nat) (x : Nat) : List Nat :=
  if xs.contains x then xs else xs ++ [x]

mutual
partial def collectVarsTy (t : Ty) (acc : List Nat × List Nat) : List Nat × List Nat :=
  match t with
  | .int | .bool | .str | .unit | .extern _ => acc
  | .array elem => collectVarsTy elem acc
  | .var id => (insertUnique acc.1 id, acc.2)
  | .arrow ps ret eff =>
    let acc1 := ps.foldl (fun a p => collectVarsTy p a) acc
    let acc2 := collectVarsTy ret acc1
    collectVarsRow eff acc2
  | .record r  => collectVarsRow r acc
  | .variant r => collectVarsRow r acc

partial def collectVarsRow (r : Row) (acc : List Nat × List Nat) : List Nat × List Nat :=
  match r with
  | .empty         => acc
  | .var rv        => (acc.1, insertUnique acc.2 rv)
  | .extend _ t tl =>
    let acc1 := collectVarsTy t acc
    collectVarsRow tl acc1
end

mutual
partial def substVarsTy (tm : Std.HashMap Nat Ty) (rm : Std.HashMap Nat Row) : Ty → Ty
  | .int        => .int
  | .bool       => .bool
  | .str        => .str
  | .unit       => .unit
  | .extern tag => .extern tag
  | .array elem => .array (substVarsTy tm rm elem)
  | .var id     => tm.getD id (.var id)
  | .arrow ps ret eff =>
    .arrow (ps.map (substVarsTy tm rm)) (substVarsTy tm rm ret) (substVarsRow tm rm eff)
  | .record r  => .record (substVarsRow tm rm r)
  | .variant r => .variant (substVarsRow tm rm r)

partial def substVarsRow (tm : Std.HashMap Nat Ty) (rm : Std.HashMap Nat Row) : Row → Row
  | .empty         => .empty
  | .var rv        => rm.getD rv (.var rv)
  | .extend l t tl => .extend l (substVarsTy tm rm t) (substVarsRow tm rm tl)
end

private def instantiateScheme (sc : Scheme) : InferM (Ty × List Ty × List Row) := do
  let mut tm : Std.HashMap Nat Ty := {}
  let mut rm : Std.HashMap Nat Row := {}
  let mut tyArgs : List Ty := []
  let mut rowArgs : List Row := []
  for tv in sc.tyVars do
    let ft ← freshTyVar
    tm := tm.insert tv ft
    tyArgs := tyArgs ++ [ft]
  for rv in sc.rowVars do
    let fr ← freshRowVar
    rm := rm.insert rv fr
    rowArgs := rowArgs ++ [fr]
  return (substVarsTy tm rm sc.ty, tyArgs, rowArgs)

/-! ## Surface Type Elaboration -/

structure TyNameEnv where
  tyNames  : Std.HashMap String Ty := {}
  rowNames : Std.HashMap String Row := {}

partial def elaborateTyExpr (te : TyExpr) : StateT TyNameEnv InferM Ty := do
  match te with
  | .con "Int"    => return .int
  | .con "Bool"   => return .bool
  | .con "String" => return .str
  | .con "Unit"   => return .unit
  | .con aliasName =>
    let ctx ← read
    match ctx.typeAliases.get? aliasName with
    | some decl =>
      if !decl.params.isEmpty then
        throw s!"type alias '{aliasName}' expects {decl.params.length} type argument(s)"
      elaborateTyExpr decl.body
    | none => throw s!"unknown type '{aliasName}'"
  | .app "Array" [elemTe] =>
    return .array (← elaborateTyExpr elemTe)
  | .app "Array" args =>
    throw s!"'Array<T>' expects 1 type argument, got {args.length}"
  | .app "Extern" [.con tag] =>
    return .extern tag
  | .app "Extern" _ =>
    throw "'Extern<Tag>' expects a single UpperCase phantom tag identifier (e.g. Extern<DomNode>)"
  | .app aliasName args =>
    let ctx ← read
    match ctx.typeAliases.get? aliasName with
    | some decl =>
      if decl.params.length != args.length then
        throw s!"type alias '{aliasName}' expects {decl.params.length} type argument(s), got {args.length}"
      let argTys ← args.mapM elaborateTyExpr
      let saved ← get
      let mut subMap := saved.tyNames
      for (pName, aTy) in decl.params.zip argTys do
        subMap := subMap.insert pName aTy
      set { saved with tyNames := subMap }
      let res ← elaborateTyExpr decl.body
      modify fun cur => { cur with tyNames := saved.tyNames }
      return res
    | none => throw s!"unknown parameterized type '{aliasName}'"
  | .var name =>
    let env ← get
    match env.tyNames.get? name with
    | some t => return t
    | none   =>
      let ft ← liftM freshTyVar
      modify fun e => { e with tyNames := e.tyNames.insert name ft }
      return ft
  | .record fields restOpt =>
    let tail ← match restOpt with
      | none => pure Row.empty
      | some rv =>
        let env ← get
        match env.rowNames.get? rv with
        | some r => pure r
        | none   =>
          let fr ← liftM freshRowVar
          modify fun e => { e with rowNames := e.rowNames.insert rv fr }
          pure fr
    let mut r := tail
    for (lbl, fte) in fields.reverse do
      let ft ← elaborateTyExpr fte
      r := .extend lbl ft r
    return .record r
  | .variant cases restOpt =>
    let tail ← match restOpt with
      | none => pure Row.empty
      | some rv =>
        let env ← get
        match env.rowNames.get? rv with
        | some r => pure r
        | none   =>
          let fr ← liftM freshRowVar
          modify fun e => { e with rowNames := e.rowNames.insert rv fr }
          pure fr
    let mut r := tail
    for (tag, pOpt) in cases.reverse do
      let pt ← match pOpt with
        | some pte => elaborateTyExpr pte
        | none     => pure .unit
      r := .extend tag pt r
    return .variant r
  | .arrow ps ret effOpt =>
    let pts ← ps.mapM elaborateTyExpr
    let rt ← elaborateTyExpr ret
    let effRow ← match effOpt with
      | none => liftM freshRowVar
      | some (effNames, restOpt) =>
        let tail ← match restOpt with
          | none => pure Row.empty
          | some rv =>
            let env ← get
            match env.rowNames.get? rv with
            | some r => pure r
            | none   =>
              let fr ← liftM freshRowVar
              modify fun e => { e with rowNames := e.rowNames.insert rv fr }
              pure fr
        let mut r := tail
        for en in effNames.reverse do
          r := .extend en .unit r
        pure r
    return .arrow pts rt effRow

/-! ## Tail-Resumptive Validation for Handlers -/

mutual
partial def containsResume : Expr → Bool
  | .litInt _ | .litBool _ | .litStr _ | .litUnit | .var _ => false
  | .resume _           => true
  | .unaryNeg e         => containsResume e
  | .unaryNot e         => containsResume e
  | .binOp _ l r        => containsResume l || containsResume r
  | .letIn _ v b        => containsResume v || containsResume b
  | .ifThenElse c tb eb => containsResume c || containsResume tb || containsResume eb
  | .lam _ _            => false
  | .app f args         => containsResume f || args.any containsResume
  | .arrLit es          => es.any containsResume
  | .arrIndex tgt idx   => containsResume tgt || containsResume idx
  | .recLit fs          => fs.any (fun (_, e) => containsResume e)
  | .recUpdate b fs     => containsResume b || fs.any (fun (_, e) => containsResume e)
  | .field e _          => containsResume e
  | .tag _ e            => containsResume e
  | .matchExpr s arms   => containsResume s || arms.any (fun (_, b) => containsResume b)
  | .perform _ _ args   => args.any containsResume
  | .handleWith b cs    => containsResume b || cs.any (fun c => containsResume c.body)

partial def checkTailResume (e : Expr) : Except String Unit := do
  match e with
  | .resume arg =>
    if containsResume arg then
      throw "handler error: nested resume(...) is not allowed"
  | .letIn _ val body =>
    if containsResume val then
      throw "handler error: resume(...) must be in tail position of the handler clause"
    checkTailResume body
  | .ifThenElse cond tb eb =>
    if containsResume cond then
      throw "handler error: resume(...) cannot appear inside an 'if' condition"
    checkTailResume tb
    checkTailResume eb
  | .matchExpr scr arms =>
    if containsResume scr then
      throw "handler error: resume(...) cannot appear inside a 'match' scrutinee"
    for (_, b) in arms do
      checkTailResume b
  | other =>
    if containsResume other then
      throw "handler error: resume(...) must be in tail position of the handler clause"
end

/-! ## Expression Type & Effect Inference -/

partial def inferExpr (expr : Expr) : InferM TExpr := do
  let ctx ← read
  match expr with
  | .litInt n  => return .litInt n
  | .litBool b => return .litBool b
  | .litStr s  => return .litStr s
  | .litUnit   => return .litUnit

  | .var name =>
    match ctx.env.get? name with
    | some (.localMono t) =>
      return .localVar name (← zonkTy t)
    | some (.selfMono t) =>
      return .selfRef name (← zonkTy t)
    | some (.topPoly sc) =>
      let (instTy, tyArgs, rowArgs) ← instantiateScheme sc
      return .topFnRef name tyArgs rowArgs instTy
    | some (.builtinFn _ _) =>
      throw s!"builtin '{name}' must be called directly as a function"
    | none =>
      throw s!"unbound variable '{name}'"

  | .unaryNeg e =>
    let te ← inferExpr e
    unifyTy te.ty .int
    return .unaryNeg te

  | .unaryNot e =>
    let te ← inferExpr e
    unifyTy te.ty .bool
    return .unaryNot te

  | .binOp op lhs rhs =>
    let tl ← inferExpr lhs
    let tr ← inferExpr rhs
    match op with
    | .add | .sub | .mul | .div | .mod =>
      unifyTy tl.ty .int
      unifyTy tr.ty .int
      return .binOp op tl tr .int
    | .lt | .le | .gt | .ge =>
      unifyTy tl.ty .int
      unifyTy tr.ty .int
      return .binOp op tl tr .bool
    | .and | .or =>
      unifyTy tl.ty .bool
      unifyTy tr.ty .bool
      return .binOp op tl tr .bool
    | .strConcat =>
      unifyTy tl.ty .str
      unifyTy tr.ty .str
      return .binOp op tl tr .str
    | .eq | .neq =>
      let eqTy ← zonkTy tl.ty
      unifyTy eqTy tr.ty
      return .binOp op tl tr .bool

  | .letIn name val body =>
    let tVal ← inferExpr val
    let valTy ← zonkTy tVal.ty
    let tBody ← withReader (fun c => { c with env := c.env.insert name (.localMono valTy) }) do
      inferExpr body
    return .letIn name tVal valTy tBody (← zonkTy tBody.ty)

  | .ifThenElse cond thenBr elseBr =>
    let tCond ← inferExpr cond
    unifyTy tCond.ty .bool
    let tThen ← inferExpr thenBr
    let tElse ← inferExpr elseBr
    unifyTy tThen.ty tElse.ty
    return .ifThenElse tCond tThen tElse (← zonkTy tThen.ty)

  | .lam params body =>
    let mut paramPairs : List (String × Ty) := []
    let mut env' := ctx.env
    for p in params do
      let pt ← freshTyVar
      paramPairs := paramPairs ++ [(p, pt)]
      env' := env'.insert p (.localMono pt)
    let lamEff ← freshRowVar
    let tBody ← withReader (fun c => { c with env := env', currEff := lamEff }) do
      inferExpr body
    let retTy ← zonkTy tBody.ty
    let effRow ← zonkRow lamEff
    let fnTy := Ty.arrow (paramPairs.map Prod.snd) retTy effRow
    return .lam paramPairs tBody effRow fnTy

  | .app (.var fnName) args =>
    match ctx.env.get? fnName with
    | some (.builtinFn bName arity) =>
      if args.length != arity then
        throw s!"builtin '{bName}' expects {arity} argument(s), got {args.length}"
      let tArgs ← args.mapM inferExpr
      match bName, tArgs with
      | "strLen", [a] =>
        unifyTy a.ty .str
        return .builtin "strLen" [a] .int
      | "strEq", [a, b] =>
        unifyTy a.ty .str
        unifyTy b.ty .str
        return .builtin "strEq" [a, b] .bool
      | "intToStr", [a] =>
        unifyTy a.ty .int
        return .builtin "intToStr" [a] .str
      | "arrLen", [xs] =>
        let elemTy ← freshTyVar
        unifyTy xs.ty (.array elemTy)
        return .builtin "arrLen" [xs] .int
      | "arrPush", [xs, x] =>
        let elemTy ← freshTyVar
        unifyTy xs.ty (.array elemTy)
        unifyTy x.ty elemTy
        let resTy := Ty.array (← zonkTy elemTy)
        return .builtin "arrPush" [xs, x] resTy
      | "arrSet", [xs, idx, x] =>
        let elemTy ← freshTyVar
        unifyTy xs.ty (.array elemTy)
        unifyTy idx.ty .int
        unifyTy x.ty elemTy
        let resTy := Ty.array (← zonkTy elemTy)
        return .builtin "arrSet" [xs, idx, x] resTy
      | _, _ => throw s!"unknown builtin '{bName}'"
    | _ =>
      let tFn ← inferExpr (.var fnName)
      let tArgs ← args.mapM inferExpr
      let retTy ← freshTyVar
      unifyTy tFn.ty (.arrow (tArgs.map TExpr.ty) retTy ctx.currEff)
      return .app tFn tArgs (← zonkRow ctx.currEff) (← zonkTy retTy)

  | .app fnExpr args =>
    let tFn ← inferExpr fnExpr
    let tArgs ← args.mapM inferExpr
    let retTy ← freshTyVar
    unifyTy tFn.ty (.arrow (tArgs.map TExpr.ty) retTy ctx.currEff)
    return .app tFn tArgs (← zonkRow ctx.currEff) (← zonkTy retTy)

  | .arrLit elems =>
    let elemTy ← freshTyVar
    let mut tElems : List TExpr := []
    for e in elems do
      let te ← inferExpr e
      unifyTy te.ty elemTy
      tElems := tElems ++ [te]
    let finalElem ← zonkTy elemTy
    return .arrLit tElems finalElem (.array finalElem)

  | .arrIndex target idx =>
    let tTgt ← inferExpr target
    let tIdx ← inferExpr idx
    let elemTy ← freshTyVar
    unifyTy tTgt.ty (.array elemTy)
    unifyTy tIdx.ty .int
    return .arrIndex tTgt tIdx (← zonkTy elemTy)

  | .recLit fields =>
    let mut seen : List String := []
    for (lbl, _) in fields do
      if seen.contains lbl then
        throw s!"duplicate field '{lbl}' in record literal"
      seen := lbl :: seen
    let mut tFields : List (String × TExpr) := []
    for (lbl, e) in fields do
      let te ← inferExpr e
      tFields := tFields ++ [(lbl, te)]
    let mut row := Row.empty
    for (lbl, te) in tFields.reverse do
      row := .extend lbl (← zonkTy te.ty) row
    return .recLit tFields (.record row)

  | .recUpdate base fields =>
    let tBase ← inferExpr base
    let mut tFields : List (String × TExpr) := []
    for (lbl, e) in fields do
      let te ← inferExpr e
      tFields := tFields ++ [(lbl, te)]
    let restRow ← freshRowVar
    let mut expectedBaseRow := restRow
    let mut resultRow := restRow
    for (lbl, te) in tFields.reverse do
      let oldFieldTy ← freshTyVar
      expectedBaseRow := .extend lbl oldFieldTy expectedBaseRow
      resultRow := .extend lbl (← zonkTy te.ty) resultRow
    unifyTy tBase.ty (.record expectedBaseRow)
    return .recUpdate tBase tFields (.record (← zonkRow resultRow))

  | .field target label =>
    let tTgt ← inferExpr target
    let fieldTy ← freshTyVar
    let restRow ← freshRowVar
    unifyTy tTgt.ty (.record (.extend label fieldTy restRow))
    return .field tTgt label (← zonkTy fieldTy)

  | .tag ctor payload =>
    let tPay ← inferExpr payload
    let restRow ← freshRowVar
    let varTy := Ty.variant (.extend ctor (← zonkTy tPay.ty) restRow)
    return .tag ctor tPay varTy

  | .matchExpr scrutinee arms =>
    if arms.isEmpty then
      throw "match expression must have at least one arm"
    let tScr ← inferExpr scrutinee
    let resTy ← freshTyVar
    let mut tagCases : List (String × Ty) := []
    let mut hasWildcard := false
    let mut tArms : List (TPattern × TExpr) := []
    for (pat, armBody) in arms do
      match pat with
      | .tag ctor bindOpt =>
        if tagCases.any (fun (c, _) => c == ctor) then
          throw s!"duplicate match case '{ctor}'"
        let pTy ← freshTyVar
        tagCases := tagCases ++ [(ctor, pTy)]
        let env' := match bindOpt with
          | some v => ctx.env.insert v (.localMono pTy)
          | none   => ctx.env
        let tArm ← withReader (fun c => { c with env := env' }) (inferExpr armBody)
        unifyTy tArm.ty resTy
        tArms := tArms ++ [(.tag ctor bindOpt pTy, tArm)]
      | .wildcard bindOpt =>
        hasWildcard := true
        let scrTy ← zonkTy tScr.ty
        let env' := match bindOpt with
          | some v => ctx.env.insert v (.localMono scrTy)
          | none   => ctx.env
        let tArm ← withReader (fun c => { c with env := env' }) (inferExpr armBody)
        unifyTy tArm.ty resTy
        tArms := tArms ++ [(.wildcard bindOpt scrTy, tArm)]
    let tailRow ← if hasWildcard then freshRowVar else pure Row.empty
    let mut expectedVarRow := tailRow
    for (ctor, pTy) in tagCases.reverse do
      expectedVarRow := .extend ctor pTy expectedVarRow
    unifyTy tScr.ty (.variant expectedVarRow)
    return .matchExpr tScr tArms (← zonkTy resTy)

  | .perform effName opName args =>
    let effInfo ← match ctx.effects.get? effName with
      | some info => pure info
      | none      => throw s!"unknown effect '{effName}'"
    let opInfo ← match effInfo.ops.find? (fun o => o.name == opName) with
      | some op => pure op
      | none    => throw s!"effect '{effName}' has no operation '{opName}'"
    if args.length != opInfo.paramTys.length then
      throw s!"effect operation '{effName}.{opName}' expects {opInfo.paramTys.length} argument(s), got {args.length}"
    let mut tm : Std.HashMap Nat Ty := {}
    let mut rm : Std.HashMap Nat Row := {}
    for tv in opInfo.tyVars do
      tm := tm.insert tv (← freshTyVar)
    for rv in opInfo.rowVars do
      rm := rm.insert rv (← freshRowVar)
    let instParams := opInfo.paramTys.map (substVarsTy tm rm)
    let instRet := substVarsTy tm rm opInfo.retTy
    let tArgs ← args.mapM inferExpr
    for (ta, expectedPt) in tArgs.zip instParams do
      unifyTy ta.ty expectedPt
    let restEff ← freshRowVar
    unifyRow "effect" ctx.currEff (.extend effName .unit restEff)
    return .perform effName opName tArgs (← zonkTy instRet)

  | .handleWith body clauses =>
    if clauses.isEmpty then
      throw "handle expression must specify at least one handler clause"
    let mut handledEffs : List String := []
    for cl in clauses do
      if !handledEffs.contains cl.effName then
        handledEffs := handledEffs ++ [cl.effName]
    for effName in handledEffs do
      let effInfo ← match ctx.effects.get? effName with
        | some info => pure info
        | none      => throw s!"unknown effect '{effName}' in handler"
      for op in effInfo.ops do
        if !clauses.any (fun c => c.effName == effName && c.opName == op.name) then
          throw s!"handler for effect '{effName}' is missing operation '{op.name}'"
      for cl in clauses do
        if cl.effName == effName && !effInfo.ops.any (fun o => o.name == cl.opName) then
          throw s!"effect '{effName}' has no operation '{cl.opName}'"
    for cl in clauses do
      match checkTailResume cl.body with
      | .ok ()   => pure ()
      | .error e => throw e
    let outerEff := ctx.currEff
    let innerEff := handledEffs.foldr (fun eff acc => Row.extend eff .unit acc) outerEff
    let tBody ← withReader (fun c => { c with currEff := innerEff }) (inferExpr body)
    let resTy ← zonkTy tBody.ty
    let mut tClauses : List THandlerClause := []
    for cl in clauses do
      let effInfo := ctx.effects.get? cl.effName |>.get!
      let opInfo := effInfo.ops.find? (fun o => o.name == cl.opName) |>.get!
      if cl.params.length != opInfo.paramTys.length then
        throw s!"handler clause '{cl.effName}.{cl.opName}' expects {opInfo.paramTys.length} parameter(s), got {cl.params.length}"
      let mut tm : Std.HashMap Nat Ty := {}
      let mut rm : Std.HashMap Nat Row := {}
      for tv in opInfo.tyVars do
        tm := tm.insert tv (← freshTyVar)
      for rv in opInfo.rowVars do
        rm := rm.insert rv (← freshRowVar)
      let instParams := opInfo.paramTys.map (substVarsTy tm rm)
      let instRet := substVarsTy tm rm opInfo.retTy
      let mut env' := ctx.env
      let mut paramPairs : List (String × Ty) := []
      for (pName, pTy) in cl.params.zip instParams do
        env' := env'.insert pName (.localMono pTy)
        paramPairs := paramPairs ++ [(pName, pTy)]
      let tClauseBody ← withReader
        (fun c => { c with env := env', currEff := outerEff, resumeCtx := some (instRet, resTy) })
        (inferExpr cl.body)
      unifyTy tClauseBody.ty resTy
      tClauses := tClauses ++ [THandlerClause.mk
        cl.effName
        cl.opName
        paramPairs
        (← zonkTy instRet)
        tClauseBody
      ]
    return .handleWith handledEffs tBody tClauses (← zonkRow outerEff) (← zonkTy resTy)

  | .resume arg =>
    match ctx.resumeCtx with
    | none =>
      throw "'resume(...)' can only be used inside a 'handle ... with' clause"
    | some (opRetTy, handleResTy) =>
      let tArg ← inferExpr arg
      unifyTy tArg.ty opRetTy
      return .resume tArg (← zonkTy handleResTy)

/-! ## Modular & Whole-Program Inference -/

private def seedBuiltins (env0 : Std.HashMap String EnvEntry) : Std.HashMap String EnvEntry :=
  env0
    |>.insert "strLen"   (.builtinFn "strLen" 1)
    |>.insert "strEq"    (.builtinFn "strEq" 2)
    |>.insert "intToStr" (.builtinFn "intToStr" 1)
    |>.insert "arrLen"   (.builtinFn "arrLen" 1)
    |>.insert "arrPush"  (.builtinFn "arrPush" 2)
    |>.insert "arrSet"   (.builtinFn "arrSet" 3)

/-- Typecheck a single module against already-checked `imported` module interfaces. -/
partial def inferModule
    (modPath : String)
    (imported : List ModuleInterface)
    (prog : Program)
    (startNextId : Nat := 0)
    : Except String (TProgram × ModuleInterface × Nat) := do
  let run : InferM (TProgram × ModuleInterface) := do
    -- 1. Seed imported `pub` aliases, `pub` effects, and `pub` functions
    let mut aliasMap : Std.HashMap String TypeAliasDecl := {}
    let mut effMap   : Std.HashMap String TEffectInfo := {}
    let mut env      : Std.HashMap String EnvEntry := seedBuiltins {}

    for iface in imported do
      for a in iface.pubAliases do
        aliasMap := aliasMap.insert a.name a
      for e in iface.pubEffects do
        effMap := effMap.insert e.name e
      for (fnName, sc) in iface.pubFns do
        env := env.insert fnName (.topPoly sc)

    -- 2. Register local type aliases
    for a in prog.typeAliases do
      if aliasMap.contains a.name then
        throw s!"{modPath}: duplicate type alias '{a.name}'"
      aliasMap := aliasMap.insert a.name a

    -- 3. Elaborate local effect declarations & enforce `pub effect` + `extern effect` soundness rules!
    let mut localEffInfos : List TEffectInfo := []
    for effDecl in prog.effects do
      if effMap.contains effDecl.name then
        throw s!"{modPath}: duplicate effect '{effDecl.name}'"
      let mut ops : List TEffectOpInfo := []
      for op in effDecl.ops do
        -- Iron Rule #3: `pub effect` and `extern effect` must have explicit closed operation types!
        if effDecl.isPub || effDecl.isExtern then
          for (pName, ptOpt) in op.params do
            if ptOpt.isNone then
              let kind := if effDecl.isExtern then "extern effect" else "pub effect"
              throw s!"{modPath}: {kind} '{effDecl.name}.{op.name}' must specify an explicit type for parameter '{pName}'"
          if op.retTy.isNone then
            let kind := if effDecl.isExtern then "extern effect" else "pub effect"
            throw s!"{modPath}: {kind} '{effDecl.name}.{op.name}' must specify an explicit return type"

        let ((paramTys, retTy), nameEnv) ← withReader (fun c => { c with typeAliases := aliasMap }) do
          (do
            let mut pts : List Ty := []
            for (_, ptOpt) in op.params do
              let pt ← match ptOpt with
                | some te => elaborateTyExpr te
                | none    => liftM freshTyVar
              pts := pts ++ [pt]
            let rt ← match op.retTy with
              | some te => elaborateTyExpr te
              | none    => liftM freshTyVar
            return (pts, rt)
          ).run {}

        let explicitTvs := nameEnv.tyNames.toList.filterMap fun (_, t) =>
          match t with | .var id => some id | _ => none
        let explicitRvs := nameEnv.rowNames.toList.filterMap fun (_, r) =>
          match r with | .var id => some id | _ => none

        -- Iron Rule #2: `extern effect` FFI boundary type firewall!
        if effDecl.isExtern then
          if !explicitTvs.isEmpty || !explicitRvs.isEmpty then
            throw s!"{modPath}: extern effect '{effDecl.name}.{op.name}' cannot be polymorphic across the FFI boundary"
          for pt in paramTys do
            if !isFfiSafeTy pt then
              throw s!"{modPath}: extern effect '{effDecl.name}.{op.name}' parameter type {ppTy pt} is not FFI-safe (allowed: Int, Bool, String, Unit, Extern<Tag>)"
          if !isFfiSafeTy retTy then
            throw s!"{modPath}: extern effect '{effDecl.name}.{op.name}' return type {ppTy retTy} is not FFI-safe (allowed: Int, Bool, String, Unit, Extern<Tag>)"

        ops := ops ++ [{ name := op.name, tyVars := explicitTvs, rowVars := explicitRvs, paramTys, retTy }]
      let info : TEffectInfo := {
        isPub    := effDecl.isPub
        isExtern := effDecl.isExtern
        name     := effDecl.name
        ops      := ops
      }
      effMap := effMap.insert effDecl.name info
      localEffInfos := localEffInfos ++ [info]

    -- 4. Infer local functions sequentially
    let mut tFns : List TFnDecl := []
    for fnDecl in prog.fns do
      if env.contains fnDecl.name then
        throw s!"{modPath}: duplicate function name '{fnDecl.name}'"
      let ((paramPairs, annRetOpt), _) ← withReader (fun c => { c with typeAliases := aliasMap }) do
        (do
          let mut ps : List (String × Ty) := []
          for (pName, ptOpt) in fnDecl.params do
            let pt ← match ptOpt with
              | some te => elaborateTyExpr te
              | none    => liftM freshTyVar
            ps := ps ++ [(pName, pt)]
          let rtOpt ← match fnDecl.retTy with
            | some te => some <$> elaborateTyExpr te
            | none    => pure none
          return (ps, rtOpt)
        ).run {}
      let fnRetTy ← match annRetOpt with
        | some rt => pure rt
        | none    => freshTyVar
      let fnEff ← freshRowVar
      let selfMonoTy := Ty.arrow (paramPairs.map Prod.snd) fnRetTy fnEff
      let mut bodyEnv := env.insert fnDecl.name (.selfMono selfMonoTy)
      for (pName, pTy) in paramPairs do
        bodyEnv := bodyEnv.insert pName (.localMono pTy)
      let tBody ← withReader
        (fun c => { c with env := bodyEnv, effects := effMap, typeAliases := aliasMap, currEff := fnEff })
        (inferExpr fnDecl.body)
      unifyTy tBody.ty fnRetTy

      let st ← get
      let mut effInfos' : List TEffectInfo := []
      for ei in localEffInfos do
        let ops' := ei.ops.map fun o =>
          { o with
            paramTys := o.paramTys.map (applySubstTy st)
            retTy    := applySubstTy st o.retTy }
        let ei' := { ei with ops := ops' }
        effMap := effMap.insert ei.name ei'
        effInfos' := effInfos' ++ [ei']
      localEffInfos := effInfos'

      let mut effFreeTvs : List Nat := []
      let mut effFreeRvs : List Nat := []
      for ei in localEffInfos do
        for o in ei.ops do
          let (otvs, orvs) := collectVarsTy (.arrow o.paramTys o.retTy .empty) ([], [])
          for v in otvs do
            if !o.tyVars.contains v && !effFreeTvs.contains v then
              effFreeTvs := effFreeTvs ++ [v]
          for rv in orvs do
            if !o.rowVars.contains rv && !effFreeRvs.contains rv then
              effFreeRvs := effFreeRvs ++ [rv]

      let finalParams := paramPairs.map fun (p, pt) => (p, applySubstTy st pt)
      let finalRet := applySubstTy st fnRetTy
      let finalEff := applySubstRow st fnEff
      let finalBody := applySubstTExpr st tBody
      let fullFnTy := Ty.arrow (finalParams.map Prod.snd) finalRet finalEff
      let (rawTvs, rawRvs) := collectVarsTy fullFnTy ([], [])
      let tvs := rawTvs.filter fun v => !effFreeTvs.contains v
      let rvs := rawRvs.filter fun rv => !effFreeRvs.contains rv
      let scheme : Scheme := { tyVars := tvs, rowVars := rvs, ty := fullFnTy }
      env := env.insert fnDecl.name (.topPoly scheme)
      tFns := tFns ++ [{
        isPub   := fnDecl.isPub
        name    := fnDecl.name
        tyVars  := tvs
        rowVars := rvs
        params  := finalParams
        retTy   := finalRet
        effRow  := finalEff
        body    := finalBody
      }]

    let finalSt ← get
    let zonedEffs := localEffInfos.map fun ei =>
      { ei with ops := ei.ops.map fun o =>
        { o with
          paramTys := o.paramTys.map (applySubstTy finalSt)
          retTy    := applySubstTy finalSt o.retTy } }
    let zonedFns := tFns.map fun f =>
      { f with
        params := f.params.map fun (p, pt) => (p, applySubstTy finalSt pt)
        retTy  := applySubstTy finalSt f.retTy
        effRow := applySubstRow finalSt f.effRow
        body   := applySubstTExpr finalSt f.body }

    let pubFns : List (String × Scheme) :=
      (zonedFns.filter (·.isPub)).map fun f =>
        let fnTy := Ty.arrow (f.params.map Prod.snd) f.retTy f.effRow
        (f.name, { tyVars := f.tyVars, rowVars := f.rowVars, ty := fnTy })

    let iface : ModuleInterface := {
      modPath    := modPath
      pubAliases := prog.typeAliases.filter (·.isPub)
      pubEffects := zonedEffs.filter (·.isPub)
      pubFns     := pubFns
    }
    return ({ effects := zonedEffs, fns := zonedFns }, iface)

  let ((tprog, iface), endSt) ← (run.run {}).run { nextId := startNextId }
  return (tprog, iface, endSt.nextId)

/-- Single-file convenience wrapper. -/
partial def inferProgram (prog : Program) : Except String TProgram := do
  let (tprog, _, _) ← inferModule "<input>" [] prog 0
  return tprog

end Rowa
