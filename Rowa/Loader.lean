import Rowa.Syntax
import Rowa.Parser
import Rowa.Infer
import Std.Data.HashMap

namespace Rowa

/-! ## Private Symbol Hygiene for Imported Modules -/

mutual
private partial def renameTyExpr
    (aliasRen : Std.HashMap String String)
    (effRen : Std.HashMap String String) : TyExpr → TyExpr
  | .con name => .con (aliasRen.getD name name)
  | .app name args => .app (aliasRen.getD name name) (args.map (renameTyExpr aliasRen effRen))
  | .var v => .var v
  | .record fs rest =>
    .record (fs.map fun (k, t) => (k, renameTyExpr aliasRen effRen t)) rest
  | .variant cs rest =>
    .variant (cs.map fun (k, topt) => (k, topt.map (renameTyExpr aliasRen effRen))) rest
  | .arrow ps ret effOpt =>
    let effOpt' := effOpt.map fun (ens, rv) =>
      (ens.map (fun en => effRen.getD en en), rv)
    .arrow (ps.map (renameTyExpr aliasRen effRen)) (renameTyExpr aliasRen effRen ret) effOpt'
end

mutual
private partial def renameExpr
    (fnRen : Std.HashMap String String)
    (effRen : Std.HashMap String String)
    (bound : List String) : Expr → Expr
  | .litInt n  => .litInt n
  | .litBool b => .litBool b
  | .litStr s  => .litStr s
  | .litUnit   => .litUnit
  | .var x =>
    if bound.contains x then .var x else .var (fnRen.getD x x)
  | .unaryNeg e => .unaryNeg (renameExpr fnRen effRen bound e)
  | .unaryNot e => .unaryNot (renameExpr fnRen effRen bound e)
  | .binOp op l r =>
    .binOp op (renameExpr fnRen effRen bound l) (renameExpr fnRen effRen bound r)
  | .letIn x v b =>
    .letIn x (renameExpr fnRen effRen bound v) (renameExpr fnRen effRen (x :: bound) b)
  | .ifThenElse c tb eb =>
    .ifThenElse (renameExpr fnRen effRen bound c)
      (renameExpr fnRen effRen bound tb)
      (renameExpr fnRen effRen bound eb)
  | .lam ps b =>
    .lam ps (renameExpr fnRen effRen (ps ++ bound) b)
  | .app f args =>
    .app (renameExpr fnRen effRen bound f) (args.map (renameExpr fnRen effRen bound))
  | .arrLit es =>
    .arrLit (es.map (renameExpr fnRen effRen bound))
  | .arrIndex tgt idx =>
    .arrIndex (renameExpr fnRen effRen bound tgt) (renameExpr fnRen effRen bound idx)
  | .recLit fs =>
    .recLit (fs.map fun (k, e) => (k, renameExpr fnRen effRen bound e))
  | .recUpdate base fs =>
    .recUpdate (renameExpr fnRen effRen bound base)
      (fs.map fun (k, e) => (k, renameExpr fnRen effRen bound e))
  | .field tgt lbl =>
    .field (renameExpr fnRen effRen bound tgt) lbl
  | .tag ctor p =>
    .tag ctor (renameExpr fnRen effRen bound p)
  | .matchExpr scr arms =>
    let arms' := arms.map fun (pat, body) =>
      let bVars := match pat with
        | .tag _ (some v)    => v :: bound
        | .wildcard (some v) => v :: bound
        | _                  => bound
      (pat, renameExpr fnRen effRen bVars body)
    .matchExpr (renameExpr fnRen effRen bound scr) arms'
  | .perform eff op args =>
    .perform (effRen.getD eff eff) op (args.map (renameExpr fnRen effRen bound))
  | .handleWith body cs =>
    let cs' := cs.map (renameClause fnRen effRen bound)
    .handleWith (renameExpr fnRen effRen bound body) cs'
  | .resume arg =>
    .resume (renameExpr fnRen effRen bound arg)

private partial def renameClause
    (fnRen : Std.HashMap String String)
    (effRen : Std.HashMap String String)
    (bound : List String) : HandlerClause → HandlerClause
  | .mk eff op ps b =>
    .mk (effRen.getD eff eff) op ps (renameExpr fnRen effRen (ps ++ bound) b)
end

/-- Mangle non-`pub` declarations in imported modules so private symbols never collide at link time. -/
private def manglePrivateSymbols (modIdx : Nat) (prog : Program) : Program := Id.run do
  let mut aliasRen : Std.HashMap String String := {}
  let mut effRen   : Std.HashMap String String := {}
  let mut fnRen    : Std.HashMap String String := {}

  for a in prog.typeAliases do
    if !a.isPub then
      aliasRen := aliasRen.insert a.name s!"__T{modIdx}_{a.name}"
  for e in prog.effects do
    if !e.isPub then
      effRen := effRen.insert e.name s!"__E{modIdx}_{e.name}"
  for f in prog.fns do
    if !f.isPub then
      fnRen := fnRen.insert f.name s!"__m{modIdx}_{f.name}"

  let aliases' := prog.typeAliases.map fun a =>
    { a with
      name := aliasRen.getD a.name a.name
      body := renameTyExpr aliasRen effRen a.body }
  let effects' := prog.effects.map fun e =>
    { e with
      name := effRen.getD e.name e.name
      ops  := e.ops.map fun op =>
        { op with
          params := op.params.map fun (p, topt) => (p, topt.map (renameTyExpr aliasRen effRen))
          retTy  := op.retTy.map (renameTyExpr aliasRen effRen) } }
  let fns' := prog.fns.map fun f =>
    let pNames := f.params.map Prod.fst
    { f with
      name   := fnRen.getD f.name f.name
      params := f.params.map fun (p, topt) => (p, topt.map (renameTyExpr aliasRen effRen))
      retTy  := f.retTy.map (renameTyExpr aliasRen effRen)
      body   := renameExpr fnRen effRen pNames f.body }
  return { prog with typeAliases := aliases', effects := effects', fns := fns' }

/-! ## DAG Module Loader & Modular Typechecker -/

structure LoadedModule where
  canonPath     : String
  displayPath   : String
  directImports : List String
  ast           : Program

private def resolveImportPath (fromFile : System.FilePath) (impStr : String) : System.FilePath :=
  let impPath := System.FilePath.mk impStr
  let withExt := if impPath.extension.isSome then impPath else impPath.withExtension "rowa"
  match fromFile.parent with
  | some dir => dir / withExt
  | none     => withExt

/-- Load module graph in topological DAG order, rejecting cycles immediately. -/
partial def loadModuleDAG (entryPath : String) : IO (Except String (List LoadedModule)) := do
  let rec visit
      (reqPath : System.FilePath)
      (visiting : List String)
      (loaded : List LoadedModule)
      : IO (Except String (List LoadedModule)) := do
    let existsFile ← reqPath.pathExists
    if !existsFile then
      return .error s!"module error: file not found '{reqPath}'"
    let realPathObj ← IO.FS.realPath reqPath
    let canon := realPathObj.toString
    if visiting.contains canon then
      let chain := String.intercalate " -> " (visiting.reverse ++ [canon])
      return .error s!"module error: circular import detected: {chain}"
    if loaded.any (fun m => m.canonPath == canon) then
      return .ok loaded
    let src ← IO.FS.readFile realPathObj
    match parseProgram src with
    | .error err =>
      return .error s!"{reqPath}: {err}"
    | .ok ast =>
      let mut curLoaded := loaded
      let mut resolvedDeps : List String := []
      for imp in ast.imports do
        let depFile := resolveImportPath realPathObj imp
        match ← visit depFile (canon :: visiting) curLoaded with
        | .error e => return .error e
        | .ok nextLoaded =>
          curLoaded := nextLoaded
          let depCanon := (← IO.FS.realPath depFile).toString
          if !resolvedDeps.contains depCanon then
            resolvedDeps := resolvedDeps ++ [depCanon]
      let entry : LoadedModule := {
        canonPath     := canon
        displayPath   := reqPath.toString
        directImports := resolvedDeps
        ast           := ast
      }
      return .ok (curLoaded ++ [entry])

  visit (System.FilePath.mk entryPath) [] []

/-- Load, modularly typecheck in DAG order, and link into a whole-program `TProgram` (+ root `TProgram` for `check`). -/
partial def loadAndInferEntry (entryPath : String) : IO (Except String (TProgram × TProgram)) := do
  match ← loadModuleDAG entryPath with
  | .error e => return .error e
  | .ok mods =>
    if mods.isEmpty then
      return .error "module error: empty module graph"
    let runCheck : Except String (TProgram × TProgram) := do
      let total := mods.length
      let mut ifaceMap : Std.HashMap String ModuleInterface := {}
      let mut allEffects : List TEffectInfo := []
      let mut allFns : List TFnDecl := []
      let mut rootTProg : TProgram := { effects := [], fns := [] }
      let mut nextVarId : Nat := 0
      let mut idx : Nat := 0

      for m in mods do
        let isRoot := idx + 1 == total
        let preppedAst := if isRoot then m.ast else manglePrivateSymbols idx m.ast
        let directIfaces := m.directImports.filterMap fun dep => ifaceMap.get? dep
        let (modTProg, modIface, nextId') ← inferModule m.displayPath directIfaces preppedAst nextVarId
        nextVarId := nextId'
        ifaceMap := ifaceMap.insert m.canonPath modIface

        for eff in modTProg.effects do
          if !allEffects.any (fun existing => existing.name == eff.name) then
            allEffects := allEffects ++ [eff]

        if isRoot then
          rootTProg := modTProg
          allFns := allFns ++ modTProg.fns
        else
          -- Only root module's `pub fn`s become Wasm module exports!
          let nonRootFns := modTProg.fns.map fun f => { f with isPub := false }
          allFns := allFns ++ nonRootFns

        idx := idx + 1

      return ({ effects := allEffects, fns := allFns }, rootTProg)
    return runCheck

end Rowa
