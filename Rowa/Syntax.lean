namespace Rowa

/-- Binary operators in Rowa. -/
inductive BinOp where
  | add | sub | mul | div | mod
  | eq | neq | lt | le | gt | ge
  | and | or
  | strConcat -- `++`
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Surface type annotations. -/
inductive TyExpr where
  | con     (name : String) -- `Int`, `Bool`, `String`, `Unit`, or alias
  | app     (name : String) (args : List TyExpr) -- `Array<Int>`, `Extern<DomNode>`
  | var     (name : String) -- `a`, `b`
  | record  (fields : List (String × TyExpr)) (rest : Option String)
  | variant (cases : List (String × Option TyExpr)) (rest : Option String)
  | arrow   (params : List TyExpr) (ret : TyExpr) (eff : Option (List String × Option String))
  deriving Repr, BEq, Inhabited

/-- Match arm pattern on structural variants. -/
inductive Pattern where
  | tag      (ctor : String) (bindVar : Option String)
  | wildcard (bindVar : Option String)
  deriving Repr, BEq, Inhabited

mutual
/-- Core surface expressions of Rowa. -/
inductive Expr where
  | litInt     (val : Int)
  | litBool    (val : Bool)
  | litStr     (val : String)
  | litUnit
  | var        (name : String)
  | unaryNeg   (expr : Expr)
  | unaryNot   (expr : Expr)
  | binOp      (op : BinOp) (lhs rhs : Expr)
  | letIn      (name : String) (val : Expr) (body : Expr)
  | ifThenElse (cond thenBr elseBr : Expr)
  | lam        (params : List String) (body : Expr)
  | app        (fn : Expr) (args : List Expr)
  | arrLit     (elems : List Expr)
  | arrIndex   (target : Expr) (index : Expr)
  | recLit     (fields : List (String × Expr))
  | recUpdate  (base : Expr) (fields : List (String × Expr))
  | field      (target : Expr) (label : String)
  | tag        (ctor : String) (payload : Expr)
  | matchExpr  (scrutinee : Expr) (arms : List (Pattern × Expr))
  | perform    (effName : String) (opName : String) (args : List Expr)
  | handleWith (body : Expr) (clauses : List HandlerClause)
  | resume     (arg : Expr)
  deriving Repr

/-- Effect handler clause: `Eff.op(x, y) => body`. -/
inductive HandlerClause where
  | mk (effName : String) (opName : String) (params : List String) (body : Expr)
  deriving Repr
end

instance : Inhabited Expr := ⟨.litUnit⟩
instance : Inhabited HandlerClause := ⟨.mk "" "" [] .litUnit⟩

def HandlerClause.effName : HandlerClause → String | .mk e _ _ _ => e
def HandlerClause.opName  : HandlerClause → String | .mk _ o _ _ => o
def HandlerClause.params  : HandlerClause → List String | .mk _ _ ps _ => ps
def HandlerClause.body    : HandlerClause → Expr | .mk _ _ _ b => b

/-- Single operation inside an `effect` declaration. -/
structure EffectOpDecl where
  name   : String
  params : List (String × Option TyExpr)
  retTy  : Option TyExpr
  deriving Repr, BEq, Inhabited

/-- Top-level `[pub] [extern] effect Name { ... }` declaration. -/
structure EffectDecl where
  isPub    : Bool := false
  isExtern : Bool := false
  name     : String
  ops      : List EffectOpDecl
  deriving Repr, BEq, Inhabited

/-- Top-level `[pub] fn name(params) { body }` declaration. -/
structure FnDecl where
  isPub  : Bool
  name   : String
  params : List (String × Option TyExpr)
  retTy  : Option TyExpr
  body   : Expr
  deriving Repr, Inhabited

/-- Top-level `[pub] type Name = TyExpr`. -/
structure TypeAliasDecl where
  isPub  : Bool := false
  name   : String
  params : List String
  body   : TyExpr
  deriving Repr, BEq, Inhabited

/-- Complete single-file Rowa AST. -/
structure Program where
  imports     : List String := []
  typeAliases : List TypeAliasDecl := []
  effects     : List EffectDecl := []
  fns         : List FnDecl := []
  deriving Repr, Inhabited

end Rowa
