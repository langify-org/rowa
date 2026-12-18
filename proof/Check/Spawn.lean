import Check.Decl

/-!
# Independent Two-Layer `spawn` Fiber-Isolation Validator (`Check/Spawn.lean`)

Re-verifies 1-shot fiber linearity across `asyncSpawn` and `asyncSpawnBg` on `DumpProgram`
independently of `packages/rowac/infer/analysis/spawn.rowa` (`Boundary.theorem_spawn_isolation`):

1. **Strictly 1-shot tail-resumptive clause check** (`isStrictlyTailResumptiveDumpClause`): every
   control-flow path of a handler clause that intercepts an effect across a `spawn` boundary must
   terminate in a single tail `resume(v)` whose argument contains no nested `resume`.
2. **Single-pass `O(|AST|)` mask-depth-aware frame-stack & interprocedural fixed-point analysis**:
   computes direct body effects, callable closure summaries, and `spawn` boundary crossings in one
   pass per function body. `handle` pushes per-effect linearity frames (`true` = non-tail-resumptive
   / 0-shot aborting / multi-shot, `false` = strictly 1-shot tail-resumptive), `mask<E>` pops the
   innermost frame (shifting `(E, d)` to `(E, d + 1)`), and second-order delegation from an
   intercepting 1-shot clause propagates the clause body's own effects onto the outer stack.
-/

namespace Rowa.Check

open Rowa.Bridge

abbrev spawnWalkFuel : Nat := 4096
abbrev spawnPatFuel  : Nat := 128
abbrev spawnFixFuel  : Nat := 64

/-! ### Kernel-reducible balanced string map (`O(log N)`, zero `Array`/`USize`) -/

inductive RBColor where
  | red
  | black
  deriving DecidableEq, Repr

inductive SpawnMap (α : Type) where
  | leaf
  | node (c : RBColor) (l : SpawnMap α) (k : String) (v : α) (r : SpawnMap α)
  deriving Repr

def SpawnMap.find? {α : Type} : SpawnMap α → String → Option α
  | .leaf, _ => none
  | .node _ l k v r, target =>
      if target == k then some v
      else if decide (target < k) then l.find? target
      else r.find? target

def SpawnMap.balance {α : Type} : RBColor → SpawnMap α → String → α → SpawnMap α → SpawnMap α
  | .black, .node .red (.node .red a x vx b) y vy c, z, vz, d
  | .black, .node .red a x vx (.node .red b y vy c), z, vz, d
  | .black, a, x, vx, .node .red (.node .red b y vy c) z vz d
  | .black, a, x, vx, .node .red b y vy (.node .red c z vz d) =>
      .node .red (.node .black a x vx b) y vy (.node .black c z vz d)
  | c, l, k, v, r => .node c l k v r

def SpawnMap.ins {α : Type} (k : String) (v : α) : SpawnMap α → SpawnMap α
  | .leaf => .node .red .leaf k v .leaf
  | .node c l k' v' r =>
      if k == k' then .node c l k v r
      else if decide (k < k') then SpawnMap.balance c (l.ins k v) k' v' r
      else SpawnMap.balance c l k' v' (r.ins k v)

def SpawnMap.insert {α : Type} (m : SpawnMap α) (k : String) (v : α) : SpawnMap α :=
  match m.ins k v with
  | .node _ l k' v' r => .node .black l k' v' r
  | .leaf => .leaf

/-! ### Strictly 1-shot tail-resumptive predicate on `DumpExpr` -/

def containsDumpResume : Nat → DumpExpr → Bool
  | 0, _ => true
  | _ + 1, .lit _ | _ + 1, .var _ _ | _ + 1, .mutGet _ _ | _ + 1, .topFn _ _ _ _ => false
  | _ + 1, .resume _ _ => true
  | fuel + 1, .field x _ _ | fuel + 1, .variant _ x _
  | fuel + 1, .mutSet _ x _ | fuel + 1, .mask _ x _ | fuel + 1, .lam _ x _ _
  | fuel + 1, .tyLam _ x _ | fuel + 1, .tyApp x _ _ =>
      containsDumpResume fuel x
  | fuel + 1, .letIn _ v _ b _ | fuel + 1, .letMut _ v _ b _ =>
      containsDumpResume fuel v || containsDumpResume fuel b
  | fuel + 1, .ifElse c tb eb _ =>
      containsDumpResume fuel c || containsDumpResume fuel tb || containsDumpResume fuel eb
  | fuel + 1, .app f args _ _ =>
      containsDumpResume fuel f || args.any (containsDumpResume fuel)
  | fuel + 1, .prim _ _ args _ | fuel + 1, .enumCtor _ _ args _
  | fuel + 1, .traitCall _ _ _ _ _ args _ _ | fuel + 1, .perform _ _ args _ =>
      args.any (containsDumpResume fuel)
  | fuel + 1, .recLit fs _ =>
      fs.any (fun (_, e) => containsDumpResume fuel e)
  | fuel + 1, .recUpdate b fs _ =>
      containsDumpResume fuel b || fs.any (fun (_, e) => containsDumpResume fuel e)
  | fuel + 1, .matchExpr s arms _ =>
      containsDumpResume fuel s || arms.any (fun (_, gOpt, b) =>
        (match gOpt with | some ge => containsDumpResume fuel ge | none => false) ||
          containsDumpResume fuel b)
  | fuel + 1, .handle _ b _ _ _ =>
      containsDumpResume fuel b

def isStrictlyTailResumptiveDumpClause : Nat → DumpExpr → Bool
  | 0, _ => false
  | _ + 1, .resume arg _ => !containsDumpResume spawnWalkFuel arg
  | fuel + 1, .letIn _ v _ b _ | fuel + 1, .letMut _ v _ b _ =>
      !containsDumpResume spawnWalkFuel v && isStrictlyTailResumptiveDumpClause fuel b
  | fuel + 1, .ifElse c tb eb _ =>
      !containsDumpResume spawnWalkFuel c &&
      isStrictlyTailResumptiveDumpClause fuel tb &&
      isStrictlyTailResumptiveDumpClause fuel eb
  | fuel + 1, .matchExpr s arms _ =>
      !containsDumpResume spawnWalkFuel s && !arms.isEmpty &&
      arms.all (fun (_, gOpt, b) =>
        (match gOpt with | some ge => !containsDumpResume spawnWalkFuel ge | none => true) &&
          isStrictlyTailResumptiveDumpClause fuel b)
  | _ + 1, _ => false

/-! ### Summaries, depth-tagged effects & handler frame stacks -/

abbrev DepthEff := String × Nat

structure CallableSummary where
  effs      : List DepthEff := []
  paramIdxs : List Nat := []
  deriving Repr

structure ForbidParamEffs where
  paramIdx : Nat
  effs     : List String
  deriving Repr

structure SpawnFnSummary where
  declTy          : DumpTy
  spawnEffs       : List DepthEff := []
  spawnParamIdxs  : List Nat := []
  forbidSpawnArgs : List ForbidParamEffs := []
  deriving Repr

structure SpawnAnalysisRes where
  effs       : List DepthEff := []
  paramIdxs  : List Nat := []
  forbidArgs : List ForbidParamEffs := []
  errOpt     : Option String := none

structure SpawnTriple where
  spawn    : SpawnAnalysisRes := {}
  direct   : CallableSummary := {}
  callable : CallableSummary := {}

def mergeUniqueStrs (a b : List String) : List String :=
  b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a

def mergeUniqueNats (a b : List Nat) : List Nat :=
  b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a

def mergeUniqueDepthEffs (a b : List DepthEff) : List DepthEff :=
  b.foldl (fun acc x =>
    if acc.any (fun y => y.1 == x.1 && y.2 == x.2) then acc else acc ++ [x]) a

def mergeCallableSummary (a b : CallableSummary) : CallableSummary :=
  if a.effs.isEmpty && a.paramIdxs.isEmpty then b
  else if b.effs.isEmpty && b.paramIdxs.isEmpty then a
  else { effs := mergeUniqueDepthEffs a.effs b.effs, paramIdxs := mergeUniqueNats a.paramIdxs b.paramIdxs }

def mergeForbidParamEffs (a b : List ForbidParamEffs) : List ForbidParamEffs :=
  b.foldl (fun acc it =>
    if it.effs.isEmpty then acc
    else if acc.any (fun ex => ex.paramIdx == it.paramIdx) then
      acc.map (fun ex =>
        if ex.paramIdx == it.paramIdx then { ex with effs := mergeUniqueStrs ex.effs it.effs }
        else ex)
    else acc ++ [it]) a

def mergeSpawnRes (a b : SpawnAnalysisRes) : SpawnAnalysisRes :=
  if a.effs.isEmpty && a.paramIdxs.isEmpty && a.forbidArgs.isEmpty && a.errOpt.isNone then b
  else if b.effs.isEmpty && b.paramIdxs.isEmpty && b.forbidArgs.isEmpty && b.errOpt.isNone then a
  else {
    effs := mergeUniqueDepthEffs a.effs b.effs
    paramIdxs := mergeUniqueNats a.paramIdxs b.paramIdxs
    forbidArgs := mergeForbidParamEffs a.forbidArgs b.forbidArgs
    errOpt := a.errOpt.orElse (fun () => b.errOpt)
  }

def spawnFnSummaryEq (a b : SpawnFnSummary) : Bool :=
  a.spawnEffs.length == b.spawnEffs.length &&
  a.spawnParamIdxs.length == b.spawnParamIdxs.length &&
  a.forbidSpawnArgs.length == b.forbidSpawnArgs.length &&
  a.forbidSpawnArgs.all (fun fa =>
    match b.forbidSpawnArgs.find? (fun fb => fb.paramIdx == fa.paramIdx) with
    | some fb => fa.effs.length == fb.effs.length
    | none => false)

def isIntrinsicFiberSafeEff (lbl : String) : Bool :=
  lbl == "Async" || lbl == "AsyncScope" || lbl == "St" || hasLocalPrefix lbl || hasRegionPrefix lbl

def concreteRowEffNames (r : DumpRow DumpTy) : List String :=
  let (items, _) := flattenDumpRow r
  items.foldl (fun acc (l, _) =>
    if isIntrinsicFiberSafeEff l || acc.contains l then acc else acc ++ [l]) []

def concreteRowDepthEffs (r : DumpRow DumpTy) : List DepthEff :=
  (concreteRowEffNames r).map (fun l => (l, 0))

def concreteArrowDepthEffs : DumpTy → List DepthEff
  | .arrow _ _ eff => concreteRowDepthEffs eff
  | _ => []

def dischargedEffsOnDeclArg (declTy : DumpTy) (argIdx : Nat) : List String :=
  match declTy with
  | .arrow ps _ retEff =>
      match ps[argIdx]? with
      | some (.arrow _ _ pEff) | some (.forallTy _ _ _ pEff) =>
          let paramEffs := concreteRowEffNames pEff
          let outEffs := concreteRowEffNames retEff
          paramEffs.filter (fun en => !outEffs.contains en)
      | _ => []
  | _ => []

mutual
  def canCarryCallableTy : Nat → DumpTy → Bool
    | 0, _ => true
    | _ + 1, .arrow _ _ _ | _ + 1, .forallTy _ _ _ _ | _ + 1, .var _ => true
    | f + 1, .array el => canCarryCallableTy f el
    | f + 1, .ref _ el => canCarryCallableTy f el
    | f + 1, .enumTy _ args => args.any (canCarryCallableTy f)
    | f + 1, .record r | f + 1, .variant r => canCarryCallableRow f r
    | _ + 1, _ => false

  def canCarryCallableRow : Nat → DumpRow DumpTy → Bool
    | 0, _ => true
    | _ + 1, .empty => false
    | _ + 1, .var _ => true
    | f + 1, .extend _ ty tl => canCarryCallableTy f ty || canCarryCallableRow f tl
end

def guardCallable (e : DumpExpr) (c : CallableSummary) : CallableSummary :=
  if c.effs.isEmpty && c.paramIdxs.isEmpty then {}
  else if canCarryCallableTy tyWalkFuel (dumpExprTy e) then c
  else {}

def collectPatNames : Nat → DumpPat → List String
  | 0, _ => []
  | _ + 1, .wild _ | _ + 1, .lit _ => []
  | _ + 1, .var x _ => [x]
  | fuel + 1, .record _ fs => fs.foldl (fun acc (_, sp, _) => mergeUniqueStrs acc (collectPatNames fuel sp)) []
  | fuel + 1, .variant _ _ sp _ => collectPatNames fuel sp
  | fuel + 1, .enumPat _ _ _ subs => subs.foldl (fun acc (sp, _) => mergeUniqueStrs acc (collectPatNames fuel sp)) []
  | fuel + 1, .orPat p _ _ => collectPatNames fuel p

abbrev LocalSumEnv := List (String × CallableSummary)

def lookupLocalSum (m : LocalSumEnv) (x : String) : Option CallableSummary :=
  (m.find? (fun (k, _) => k == x)).map Prod.snd

def setLocalSum (m : LocalSumEnv) (x : String) (v : CallableSummary) : LocalSumEnv :=
  (x, v) :: m.filter (fun (k, _) => k != x)

def dropShadowedLocals (m : LocalSumEnv) (names : List String) : LocalSumEnv :=
  if names.isEmpty then m else m.filter (fun (k, _) => !names.contains k)

def findStringIdx : List String → String → Option Nat
  | [], _ => none
  | x :: xs, target => if x == target then some 0 else (findStringIdx xs target).map (· + 1)

def matchingParamIdxsByRowVars (paramRowVars : List (List Int)) (ty : DumpTy) : List Nat :=
  if paramRowVars.all List.isEmpty then []
  else
    let rvs := collectRowVarsInTy tyWalkFuel ty []
    if rvs.isEmpty then []
    else
      (paramRowVars.zipIdx).filterMap (fun (prvs, i) =>
        if prvs.any rvs.contains then some i else none)

def maskShiftEffList (maskedEff : String) (effs : List DepthEff) : List DepthEff :=
  effs.foldl (fun acc (nm, d) =>
    let next := if nm == maskedEff then (nm, d + 1) else (nm, d)
    mergeUniqueDepthEffs acc [next]) []

def handleUnbindEffList (handledEffs : List String) (effs : List DepthEff) :
    List String × List DepthEff :=
  effs.foldl (fun (caught, bubbled) (nm, d) =>
    if handledEffs.contains nm then
      match d with
      | 0 => (mergeUniqueStrs caught [nm], bubbled)
      | d' + 1 => (caught, mergeUniqueDepthEffs bubbled [(nm, d')])
    else
      (caught, mergeUniqueDepthEffs bubbled [(nm, d)])) ([], [])

def stripDepthTags (effs : List DepthEff) : List DepthEff :=
  effs.foldl (fun acc (nm, _) => mergeUniqueDepthEffs acc [(nm, 0)]) []

abbrev FrameStacks := List (String × List Bool)

def pushFrameStack (stacks : FrameStacks) (handledEffs nonTailHere : List String) : FrameStacks :=
  handledEffs.foldl (fun m en =>
    let prev := match m.find? (fun (k, _) => k == en) with | some (_, fs) => fs | none => []
    (en, nonTailHere.contains en :: prev) :: m.filter (fun (k, _) => k != en)) stacks

def popFrameStack (stacks : FrameStacks) (maskedEff : String) : FrameStacks :=
  match stacks.find? (fun (k, _) => k == maskedEff) with
  | none => stacks
  | some (_, frames) =>
      let rest := frames.drop 1
      let base := stacks.filter (fun (k, _) => k != maskedEff)
      if rest.isEmpty then base else (maskedEff, rest) :: base

def activeNonTailNamesOfStacks (stacks : FrameStacks) : List String :=
  stacks.foldl (fun acc (k, fs) =>
    match fs with
    | true :: _ => mergeUniqueStrs acc [k]
    | _ => acc) []

def checkCrossedAgainstStacks (fnName : String) (crossedEffs : List DepthEff)
    (stacks : FrameStacks) : Option String :=
  if crossedEffs.isEmpty || stacks.isEmpty then none
  else
    let hitOpt := crossedEffs.findSome? (fun (nm, depth) =>
      let frames := match stacks.find? (fun (k, _) => k == nm) with | some (_, fs) => fs | none => []
      match frames[depth]? with
      | some true => some nm
      | _ => none)
    hitOpt.map (fun en =>
      s!"[{fnName}] non-tail-resumptive or multi-shot handler for '{en}' cannot intercept operations across 'spawn' fiber boundary")

/-! ### Single-pass `O(|AST|)` walk computing `(spawn, direct, callable)` -/

mutual
  def collectMutAssignedCallables (fuel : Nat) (fnName : String) (summaries : SpawnMap SpawnFnSummary)
      (fnParams : List String) (paramRowVars : List (List Int)) (localMap : LocalSumEnv)
      (varName : String) (e : DumpExpr) (acc : CallableSummary) : CallableSummary :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
        match e with
        | .lit _ | .var _ _ | .mutGet _ _ | .topFn _ _ _ _ => acc
        | .mutSet x rhs _ =>
            let a1 :=
              if x == varName then
                mergeCallableSummary acc
                  (walkSpawnExpr fuel' fnName summaries fnParams paramRowVars localMap [] rhs).callable
              else acc
            collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName rhs a1
        | .field x _ _ | .variant _ x _ | .resume x _ | .mask _ x _ | .tyLam _ x _ | .tyApp x _ _ =>
            collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName x acc
        | .letIn x v vt b _ | .letMut x v vt b _ =>
            let a1 := collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName v acc
            if x == varName then a1
            else
              let vSum :=
                if canCarryCallableTy tyWalkFuel vt then
                  (walkSpawnExpr fuel' fnName summaries fnParams paramRowVars localMap [] v).callable
                else {}
              collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars (setLocalSum localMap x vSum) varName b a1
        | .ifElse c tb eb _ =>
            let a1 := collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName c acc
            let a2 := collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName tb a1
            collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName eb a2
        | .lam ps b _ _ =>
            let pNames := ps.map Prod.fst
            if pNames.contains varName then acc
            else collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars (dropShadowedLocals localMap pNames) varName b acc
        | .app f args _ _ =>
            let a1 := collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName f acc
            args.foldl (fun a x => collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName x a) a1
        | .prim _ _ args _ | .enumCtor _ _ args _ | .traitCall _ _ _ _ _ args _ _ | .perform _ _ args _ =>
            args.foldl (fun a x => collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName x a) acc
        | .recLit fs _ =>
            fs.foldl (fun a (_, fe) => collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName fe a) acc
        | .recUpdate b fs _ =>
            let a1 := collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName b acc
            fs.foldl (fun a (_, fe) => collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName fe a) a1
        | .matchExpr s arms _ =>
            let a1 := collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName s acc
            arms.foldl (fun a (pat, gOpt, body) =>
              let pNames := collectPatNames spawnPatFuel pat
              if pNames.contains varName then a
              else
                let lm1 := dropShadowedLocals localMap pNames
                let a2 := match gOpt with
                  | some ge => collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars lm1 varName ge a
                  | none => a
                collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars lm1 varName body a2) a1
        | .handle _ b cs _ _ =>
            let a1 := collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap varName b acc
            cs.foldl (fun a cl =>
              let pNames := cl.params.map Prod.fst
              if pNames.contains varName then a
              else collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars (dropShadowedLocals localMap pNames) varName cl.body a) a1

  def walkSpawnExpr (fuel : Nat) (fnName : String) (summaries : SpawnMap SpawnFnSummary)
      (fnParams : List String) (paramRowVars : List (List Int))
      (localMap : LocalSumEnv) (stacks : FrameStacks) (e : DumpExpr) : SpawnTriple :=
    match fuel with
    | 0 => { spawn := { errOpt := some s!"[{fnName}] spawn safety check fuel exhausted" } }
    | fuel' + 1 =>
        let go := walkSpawnExpr fuel' fnName summaries fnParams paramRowVars
        match e with
        | .lit _ => {}
        | .var x ty | .mutGet x ty =>
            let cal : CallableSummary :=
              if !canCarryCallableTy tyWalkFuel ty then {}
              else
                match lookupLocalSum localMap x with
                | some sum => sum
                | none =>
                    match findStringIdx fnParams x with
                    | some idx => { effs := concreteArrowDepthEffs ty, paramIdxs := [idx] }
                    | none => { effs := concreteArrowDepthEffs ty, paramIdxs := matchingParamIdxsByRowVars paramRowVars ty }
            { callable := cal }
        | .topFn callee _ _ fnTy =>
            match summaries.find? callee with
            | some sch => {
                spawn := { effs := sch.spawnEffs, errOpt := checkCrossedAgainstStacks fnName sch.spawnEffs stacks }
                callable := { effs := concreteArrowDepthEffs sch.declTy }
              }
            | none => { callable := { effs := concreteArrowDepthEffs fnTy } }
        | .perform en _ args _ =>
            let baseDir : CallableSummary :=
              if isIntrinsicFiberSafeEff en then {} else { effs := [(en, 0)] }
            let folded := args.foldl (fun (acc : SpawnTriple) a =>
              let ta := go localMap stacks a
              {
                spawn := mergeSpawnRes acc.spawn ta.spawn
                direct := mergeCallableSummary acc.direct ta.direct
                callable := mergeCallableSummary acc.callable ta.callable
              }) { direct := baseDir }
            { folded with callable := guardCallable e folded.callable }
        | .field tg _ _ | .variant _ tg _ | .resume tg _ =>
            let t := go localMap stacks tg
            { t with callable := guardCallable e t.callable }
        | .mutSet _ rhs _ =>
            let t := go localMap stacks rhs
            { spawn := t.spawn, direct := t.direct, callable := {} }
        | .mask maskedEff body _ =>
            let sub := go localMap (popFrameStack stacks maskedEff) body
            {
              spawn := { sub.spawn with effs := maskShiftEffList maskedEff sub.spawn.effs }
              direct := { sub.direct with effs := maskShiftEffList maskedEff sub.direct.effs }
              callable := guardCallable e { sub.callable with effs := maskShiftEffList maskedEff sub.callable.effs }
            }
        | .lam ps body _ _ =>
            let sub := go (dropShadowedLocals localMap (ps.map Prod.fst)) stacks body
            { spawn := sub.spawn, direct := {}, callable := sub.direct }
        | .tyLam _ body _ | .tyApp body _ _ =>
            go localMap stacks body
        | .letIn x v _ b _ =>
            let tv := go localMap stacks v
            let lm1 :=
              if tv.callable.effs.isEmpty && tv.callable.paramIdxs.isEmpty && (lookupLocalSum localMap x).isNone then
                localMap
              else setLocalSum localMap x tv.callable
            let tb := go lm1 stacks b
            {
              spawn := mergeSpawnRes tv.spawn tb.spawn
              direct := mergeCallableSummary tv.direct tb.direct
              callable := guardCallable e tb.callable
            }
        | .letMut x v vt b _ =>
            let tv := go localMap stacks v
            let allCall :=
              if canCarryCallableTy tyWalkFuel vt then
                collectMutAssignedCallables fuel' fnName summaries fnParams paramRowVars localMap x b tv.callable
              else {}
            let lm1 :=
              if allCall.effs.isEmpty && allCall.paramIdxs.isEmpty && (lookupLocalSum localMap x).isNone then
                localMap
              else setLocalSum localMap x allCall
            let tb := go lm1 stacks b
            {
              spawn := mergeSpawnRes tv.spawn tb.spawn
              direct := mergeCallableSummary tv.direct tb.direct
              callable := guardCallable e tb.callable
            }
        | .ifElse c tb eb _ =>
            let tc := go localMap stacks c
            let tt := go localMap stacks tb
            let te := go localMap stacks eb
            {
              spawn := mergeSpawnRes tc.spawn (mergeSpawnRes tt.spawn te.spawn)
              direct := mergeCallableSummary tc.direct (mergeCallableSummary tt.direct te.direct)
              callable := guardCallable e (mergeCallableSummary tt.callable te.callable)
            }
        | .prim bName _ args _ =>
            let tArgs := args.map (go localMap stacks)
            let subSpawn := tArgs.foldl (fun acc t => mergeSpawnRes acc t.spawn) {}
            let subDir0 := tArgs.foldl (fun acc t => mergeCallableSummary acc t.direct) {}
            let subCall := guardCallable e (tArgs.foldl (fun acc t => mergeCallableSummary acc t.callable) {})
            let dir := match bName, tArgs with
              | "__rt_run_st", [th]
              | "__rt_run_st_array", [th] | "__rt_run_st_i8_array", [th]
              | "__rt_async_scope", [th]
              | "__rt_fiber_spawn_bg", [th]
              | "__rt_task_spawn", [_, th] => mergeCallableSummary subDir0 th.callable
              | _, _ => subDir0
            let sp := match bName, tArgs with
              | "__rt_task_spawn", [_, th]
              | "__rt_fiber_spawn_bg", [th] =>
                  mergeSpawnRes subSpawn {
                    effs := th.callable.effs
                    paramIdxs := th.callable.paramIdxs
                    errOpt := checkCrossedAgainstStacks fnName th.callable.effs stacks
                  }
              | _, _ => subSpawn
            { spawn := sp, direct := dir, callable := subCall }
        | .app fnExpr args _ _ =>
            let tf := go localMap stacks fnExpr
            let targetSchOpt := match fnExpr with
              | .topFn fnNm _ _ _ => summaries.find? fnNm
              | _ => none
            let activeNonTailTop := activeNonTailNamesOfStacks stacks
            let paramForbidHere : List ForbidParamEffs := match fnExpr with
              | .var pNm _ =>
                  if (lookupLocalSum localMap pNm).isNone && !activeNonTailTop.isEmpty then
                    match findStringIdx fnParams pNm with
                    | some pIdx => [{ paramIdx := pIdx, effs := activeNonTailTop }]
                    | none => []
                  else []
              | _ => []
            let (argsSpawn, argsDir, argsCall, argCallListRev) :=
              (args.zipIdx).foldl
                (fun (spAcc, dirAcc, callAcc, revCalls) (a, idx) =>
                  let extraNonTail := match targetSchOpt with
                    | some sch =>
                        sch.forbidSpawnArgs.foldl (fun ea fa =>
                          if fa.paramIdx == idx then mergeUniqueStrs ea fa.effs else ea) []
                    | none => []
                  let discharged := match targetSchOpt with
                    | some sch => dischargedEffsOnDeclArg sch.declTy idx
                    | none => []
                  let handledHere := mergeUniqueStrs discharged extraNonTail
                  let argStacks := pushFrameStack stacks handledHere extraNonTail
                  let ta := go localMap argStacks a
                  let (_, bubbled) := handleUnbindEffList handledHere ta.spawn.effs
                  let spNext := mergeSpawnRes spAcc { ta.spawn with effs := bubbled }
                  let aCallFiltered : CallableSummary :=
                    if discharged.isEmpty then ta.callable
                    else {
                      effs := ta.callable.effs.filter (fun (en, _) => !discharged.contains en)
                      paramIdxs := ta.callable.paramIdxs
                    }
                  let dirNext := mergeCallableSummary dirAcc (mergeCallableSummary ta.direct aCallFiltered)
                  let callNext := mergeCallableSummary callAcc ta.callable
                  (spNext, dirNext, callNext, ta.callable :: revCalls))
                (tf.spawn, mergeCallableSummary tf.direct tf.callable, tf.callable, ([] : List CallableSummary))
            let argCalls := argCallListRev.reverse
            let spawnedViaParams : CallableSummary := match targetSchOpt with
              | some sch =>
                  sch.spawnParamIdxs.foldl (fun acc pIdx =>
                    match argCalls[pIdx]? with
                    | some ac => mergeCallableSummary acc ac
                    | none => acc) {}
              | none => {}
            let totalSpawn := mergeSpawnRes argsSpawn {
              effs := spawnedViaParams.effs
              paramIdxs := spawnedViaParams.paramIdxs
              forbidArgs := paramForbidHere
              errOpt := checkCrossedAgainstStacks fnName spawnedViaParams.effs stacks
            }
            { spawn := totalSpawn, direct := argsDir, callable := guardCallable e argsCall }
        | .traitCall _ _ _ _ _ args callEff _ =>
            let baseDir : CallableSummary := { effs := concreteRowDepthEffs callEff }
            let folded := args.foldl (fun (acc : SpawnTriple) a =>
              let ta := go localMap stacks a
              {
                spawn := mergeSpawnRes acc.spawn ta.spawn
                direct := mergeCallableSummary acc.direct (mergeCallableSummary ta.direct ta.callable)
                callable := mergeCallableSummary acc.callable ta.callable
              }) { direct := baseDir }
            { folded with callable := guardCallable e folded.callable }
        | .enumCtor _ _ args _ =>
            let folded := args.foldl (fun (acc : SpawnTriple) a =>
              let ta := go localMap stacks a
              {
                spawn := mergeSpawnRes acc.spawn ta.spawn
                direct := mergeCallableSummary acc.direct ta.direct
                callable := mergeCallableSummary acc.callable ta.callable
              }) {}
            { folded with callable := guardCallable e folded.callable }
        | .recLit fs _ =>
            let folded := fs.foldl (fun (acc : SpawnTriple) (_, fe) =>
              let tf := go localMap stacks fe
              {
                spawn := mergeSpawnRes acc.spawn tf.spawn
                direct := mergeCallableSummary acc.direct tf.direct
                callable := mergeCallableSummary acc.callable tf.callable
              }) {}
            { folded with callable := guardCallable e folded.callable }
        | .recUpdate b fs _ =>
            let tb := go localMap stacks b
            let folded := fs.foldl (fun (acc : SpawnTriple) (_, fe) =>
              let tf := go localMap stacks fe
              {
                spawn := mergeSpawnRes acc.spawn tf.spawn
                direct := mergeCallableSummary acc.direct tf.direct
                callable := mergeCallableSummary acc.callable tf.callable
              }) tb
            { folded with callable := guardCallable e folded.callable }
        | .matchExpr s arms _ =>
            let ts := go localMap stacks s
            let folded := arms.foldl (fun (acc : SpawnTriple) (pat, gOpt, body) =>
              let lm1 := dropShadowedLocals localMap (collectPatNames spawnPatFuel pat)
              let tg : SpawnTriple := match gOpt with | some ge => go lm1 stacks ge | none => {}
              let tb := go lm1 stacks body
              {
                spawn := mergeSpawnRes acc.spawn (mergeSpawnRes tg.spawn tb.spawn)
                direct := mergeCallableSummary acc.direct (mergeCallableSummary tg.direct tb.direct)
                callable := mergeCallableSummary acc.callable tb.callable
              }) { spawn := ts.spawn, direct := ts.direct, callable := {} }
            { folded with callable := guardCallable e folded.callable }
        | .handle handledEffs body clauses _ _ =>
            let nonTailHere := clauses.foldl (fun acc cl =>
              if isStrictlyTailResumptiveDumpClause spawnWalkFuel cl.body then acc
              else mergeUniqueStrs acc [cl.eff]) []
            let bodyStacks := pushFrameStack stacks handledEffs nonTailHere
            let tb := go localMap bodyStacks body
            let (caughtAtZero, spBubbled) := handleUnbindEffList handledEffs tb.spawn.effs
            let (_, dirBubbled) := handleUnbindEffList handledEffs tb.direct.effs
            let (_, callBubbled) := handleUnbindEffList handledEffs tb.callable.effs
            let initTriple : SpawnTriple := {
              spawn := { tb.spawn with effs := spBubbled }
              direct := { tb.direct with effs := dirBubbled }
              callable := { tb.callable with effs := callBubbled }
            }
            let folded := clauses.foldl (fun (acc : SpawnTriple) cl =>
              let lm1 := dropShadowedLocals localMap (cl.params.map Prod.fst)
              let tcl := go lm1 stacks cl.body
              let delegated : SpawnAnalysisRes :=
                if caughtAtZero.contains cl.eff then
                  {
                    effs := tcl.direct.effs
                    paramIdxs := tcl.direct.paramIdxs
                    errOpt := checkCrossedAgainstStacks fnName tcl.direct.effs stacks
                  }
                else {}
              {
                spawn := mergeSpawnRes acc.spawn (mergeSpawnRes tcl.spawn delegated)
                direct := mergeCallableSummary acc.direct tcl.direct
                callable := mergeCallableSummary acc.callable tcl.callable
              }) initTriple
            { folded with callable := guardCallable e folded.callable }
end

def analyzeFnSpawn (summaries : SpawnMap SpawnFnSummary) (decl : DumpFnDecl) : SpawnAnalysisRes :=
  let pNames := decl.params.map Prod.fst
  let pRowVars := decl.params.map (fun (_, pt) => collectRowVarsInTy tyWalkFuel pt [])
  let raw := (walkSpawnExpr spawnWalkFuel decl.name summaries pNames pRowVars [] [] decl.body).spawn
  { raw with effs := stripDepthTags raw.effs }

def solveSpawnSummaries : Nat → List DumpFnDecl → SpawnMap SpawnFnSummary →
    Except String (SpawnMap SpawnFnSummary)
  | 0, _, _ => .error "spawn safety fixed-point analysis did not converge"
  | fuel' + 1, fns, cur =>
      let (nextMap, changed) := fns.foldl (fun (m, chg) decl =>
        let declArrow := DumpTy.arrow (decl.params.map Prod.snd) decl.ret decl.eff
        let prev := (m.find? decl.name).getD { declTy := declArrow }
        let res := analyzeFnSpawn m decl
        let next : SpawnFnSummary := {
          declTy := declArrow
          spawnEffs := res.effs
          spawnParamIdxs := res.paramIdxs
          forbidSpawnArgs := res.forbidArgs
        }
        if spawnFnSummaryEq prev next then (m, chg)
        else (m.insert decl.name next, true)) (cur, false)
      if changed then solveSpawnSummaries fuel' fns nextMap
      else .ok nextMap

/-- Whole-program two-layer `spawn` fiber-isolation check over `g.fns`. -/
def checkProgramSpawnSafety (g : ValidatorGlobal) : Except String Unit := do
  let initMap := g.fns.foldl (fun m decl =>
    m.insert decl.name { declTy := .arrow (decl.params.map Prod.snd) decl.ret decl.eff }) .leaf
  let finalSummaries ← solveSpawnSummaries spawnFixFuel g.fns initMap
  for decl in g.fns do
    let res := analyzeFnSpawn finalSummaries decl
    match res.errOpt with
    | some errMsg => throw errMsg
    | none => pure ()

end Rowa.Check
