import Rowa.Syntax
import Rowa.Parser
import Rowa.Infer
import Std.Data.HashMap

namespace Rowa

/-! ## Private Symbol Hygiene for Imported Modules -/

mutual
private partial def renameTyExpr
    (tyRen : Std.HashMap String String)
    (effRen : Std.HashMap String String) : TyExpr → TyExpr
  | .con name => .con (tyRen.getD name name)
  | .app name args => .app (tyRen.getD name name) (args.map (renameTyExpr tyRen effRen))
  | .var v => .var v
  | .record fs rest =>
    .record (fs.map fun (k, t) => (k, renameTyExpr tyRen effRen t)) rest
  | .variant cs rest =>
    .variant (cs.map fun (k, topt) => (k, topt.map (renameTyExpr tyRen effRen))) rest
  | .arrow ps ret effOpt =>
    let effOpt' := effOpt.map fun (ens, rv) =>
      (ens.map (fun en => effRen.getD en en), rv)
    .arrow (ps.map (renameTyExpr tyRen effRen)) (renameTyExpr tyRen effRen ret) effOpt'
end

private def renamePattern
    (tyRen : Std.HashMap String String)
    (ctorRen : Std.HashMap String String) : Pattern → Pattern
  | .ctor enumOpt cName bvs =>
    let enumOpt' := enumOpt.map fun en => tyRen.getD en en
    let cName' := match enumOpt with
      | some _ => ctorRen.getD cName cName
      | none   => ctorRen.getD cName cName
    .ctor enumOpt' cName' bvs
  | .wildcard bv => .wildcard bv

mutual
private partial def renameExpr
    (fnRen : Std.HashMap String String)
    (tyRen : Std.HashMap String String)
    (ctorRen : Std.HashMap String String)
    (effRen : Std.HashMap String String)
    (bound : List String) : Expr → Expr
  | .litInt n  => .litInt n
  | .litBool b => .litBool b
  | .litStr s  => .litStr s
  | .litUnit   => .litUnit
  | .var x =>
    if bound.contains x then .var x else .var (fnRen.getD x x)
  | .unaryNeg e => .unaryNeg (renameExpr fnRen tyRen ctorRen effRen bound e)
  | .unaryNot e => .unaryNot (renameExpr fnRen tyRen ctorRen effRen bound e)
  | .binOp op l r =>
    .binOp op (renameExpr fnRen tyRen ctorRen effRen bound l) (renameExpr fnRen tyRen ctorRen effRen bound r)
  | .letIn x v b =>
    .letIn x (renameExpr fnRen tyRen ctorRen effRen bound v) (renameExpr fnRen tyRen ctorRen effRen (x :: bound) b)
  | .ifThenElse c tb eb =>
    .ifThenElse (renameExpr fnRen tyRen ctorRen effRen bound c)
      (renameExpr fnRen tyRen ctorRen effRen bound tb)
      (renameExpr fnRen tyRen ctorRen effRen bound eb)
  | .lam ps b =>
    .lam ps (renameExpr fnRen tyRen ctorRen effRen (ps ++ bound) b)
  | .app f args =>
    .app (renameExpr fnRen tyRen ctorRen effRen bound f) (args.map (renameExpr fnRen tyRen ctorRen effRen bound))
  | .arrLit es =>
    .arrLit (es.map (renameExpr fnRen tyRen ctorRen effRen bound))
  | .arrIndex tgt idx =>
    .arrIndex (renameExpr fnRen tyRen ctorRen effRen bound tgt) (renameExpr fnRen tyRen ctorRen effRen bound idx)
  | .recLit fs =>
    .recLit (fs.map fun (k, e) => (k, renameExpr fnRen tyRen ctorRen effRen bound e))
  | .recUpdate base fs =>
    .recUpdate (renameExpr fnRen tyRen ctorRen effRen bound base)
      (fs.map fun (k, e) => (k, renameExpr fnRen tyRen ctorRen effRen bound e))
  | .field tgt lbl =>
    .field (renameExpr fnRen tyRen ctorRen effRen bound tgt) lbl
  | .ctor enumOpt cName args =>
    let enumOpt' := enumOpt.map fun en => tyRen.getD en en
    let cName' := ctorRen.getD cName cName
    .ctor enumOpt' cName' (args.map (renameExpr fnRen tyRen ctorRen effRen bound))
  | .matchExpr scr arms =>
    let arms' := arms.map fun (pat, body) =>
      let bVars := match pat with
        | .ctor _ _ bs   => bs.filterMap id ++ bound
        | .wildcard bv?  => (match bv? with | some v => [v] | none => []) ++ bound
      (renamePattern tyRen ctorRen pat, renameExpr fnRen tyRen ctorRen effRen bVars body)
    .matchExpr (renameExpr fnRen tyRen ctorRen effRen bound scr) arms'
  | .perform eff op args =>
    .perform (effRen.getD eff eff) op (args.map (renameExpr fnRen tyRen ctorRen effRen bound))
  | .handleWith body cs =>
    let cs' := cs.map (renameClause fnRen tyRen ctorRen effRen bound)
    .handleWith (renameExpr fnRen tyRen ctorRen effRen bound body) cs'
  | .resume arg =>
    .resume (renameExpr fnRen tyRen ctorRen effRen bound arg)

private partial def renameClause
    (fnRen : Std.HashMap String String)
    (tyRen : Std.HashMap String String)
    (ctorRen : Std.HashMap String String)
    (effRen : Std.HashMap String String)
    (bound : List String) : HandlerClause → HandlerClause
  | .mk eff op ps b =>
    .mk (effRen.getD eff eff) op ps (renameExpr fnRen tyRen ctorRen effRen (ps ++ bound) b)
end

/-- Mangle non-`pub` declarations in imported modules so private symbols never collide at link time. -/
private def manglePrivateSymbols (modIdx : Nat) (prog : Program) : Program := Id.run do
  let mut tyRen   : Std.HashMap String String := {}
  let mut ctorRen : Std.HashMap String String := {}
  let mut effRen  : Std.HashMap String String := {}
  let mut fnRen   : Std.HashMap String String := {}

  for a in prog.typeAliases do
    if !a.isPub then
      tyRen := tyRen.insert a.name s!"__T{modIdx}_{a.name}"
  for ed in prog.enums do
    if !ed.isPub then
      tyRen := tyRen.insert ed.name s!"__N{modIdx}_{ed.name}"
      for (cName, _) in ed.ctors do
        ctorRen := ctorRen.insert cName s!"__C{modIdx}_{cName}"
  for e in prog.effects do
    if !e.isPub then
      effRen := effRen.insert e.name s!"__E{modIdx}_{e.name}"
  for f in prog.fns do
    if !f.isPub then
      fnRen := fnRen.insert f.name s!"__m{modIdx}_{f.name}"

  let aliases' := prog.typeAliases.map fun a =>
    { a with
      name := tyRen.getD a.name a.name
      body := renameTyExpr tyRen effRen a.body }
  let enums' := prog.enums.map fun ed =>
    { ed with
      name  := tyRen.getD ed.name ed.name
      ctors := ed.ctors.map fun (cName, fs) =>
        (ctorRen.getD cName cName, fs.map (renameTyExpr tyRen effRen)) }
  let effects' := prog.effects.map fun e =>
    { e with
      name := effRen.getD e.name e.name
      ops  := e.ops.map fun op =>
        { op with
          params := op.params.map fun (p, topt) => (p, topt.map (renameTyExpr tyRen effRen))
          retTy  := op.retTy.map (renameTyExpr tyRen effRen) } }
  let fns' := prog.fns.map fun f =>
    let pNames := f.params.map Prod.fst
    { f with
      name   := fnRen.getD f.name f.name
      params := f.params.map fun (p, topt) => (p, topt.map (renameTyExpr tyRen effRen))
      retTy  := f.retTy.map (renameTyExpr tyRen effRen)
      body   := renameExpr fnRen tyRen ctorRen effRen pNames f.body }
  return { prog with typeAliases := aliases', enums := enums', effects := effects', fns := fns' }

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

partial def loadAndInferEntry (entryPath : String) : IO (Except String (TProgram × TProgram)) := do
  match ← loadModuleDAG entryPath with
  | .error e => return .error e
  | .ok mods =>
    if mods.isEmpty then
      return .error "module error: empty module graph"
    let runCheck : Except String (TProgram × TProgram) := do
      let total := mods.length
      let mut ifaceMap : Std.HashMap String ModuleInterface := {}
      let mut allEnums   : List TEnumInfo := []
      let mut allEffects : List TEffectInfo := []
      let mut allFns     : List TFnDecl := []
      let mut rootTProg  : TProgram := {}
      let mut nextVarId  : Nat := 0
      let mut idx        : Nat := 0

      for m in mods do
        let isRoot := idx + 1 == total
        let preppedAst := if isRoot then m.ast else manglePrivateSymbols idx m.ast
        let directIfaces := m.directImports.filterMap fun dep => ifaceMap.get? dep
        let (modTProg, modIface, nextId') ← inferModule m.displayPath directIfaces preppedAst nextVarId
        nextVarId := nextId'
        ifaceMap := ifaceMap.insert m.canonPath modIface

        for en in modTProg.enums do
          if !allEnums.any (fun existing => existing.name == en.name) then
            allEnums := allEnums ++ [en]
        for eff in modTProg.effects do
          if !allEffects.any (fun existing => existing.name == eff.name) then
            allEffects := allEffects ++ [eff]

        if isRoot then
          rootTProg := modTProg
          allFns := allFns ++ modTProg.fns
        else
          let nonRootFns := modTProg.fns.map fun f => { f with isPub := false }
          allFns := allFns ++ nonRootFns

        idx := idx + 1

      return ({ enums := allEnums, effects := allEffects, fns := allFns }, rootTProg)
    return runCheck

end Rowa
