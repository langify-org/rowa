import Check.Lower.Ty
import Check.Assumption

/-!
# Lowering Environment and Monad (`Check/Lower/Monad.lean`)

The state of the kernel lowering: the scope it lowers under (`LowerEnv`), the result of lowering
one expression (`Lowered`), the open-recursion handle the per-construct helpers receive
(`LowerRec`), and the monad that accumulates the assumption context `Γ_ext` and the effect
signature of the function (`LowerM`).

The lowering runs on validated input (`ValidatedFn`) and reads the `DumpTy` annotations of the
dump without checking them. Every failure here is therefore either a construct the kernel syntax
cannot express or a coercion the kernel has no term for; neither is a type error report.
-/

namespace Rowa.Check

open Rowa.Soundness
open Rowa.Bridge

/-- A local of the lowered term: one De Bruijn slot, with the dump type it was bound at. The
    dump type is kept for the constructs that are directed by it (`match` occurrences, the
    temporaries of the selective CPS), not for checking. -/
structure LocalBind where
  name : String
  core : CoreTy
  dump : DumpTy

/-- Innermost binding first: position `i` is De Bruijn index `i`. -/
abbrev Locals := List LocalBind

def findLocalVar : Locals → String → Option (Nat × CoreTy × DumpTy)
  | [], _ => none
  | b :: xs, target =>
      if b.name == target then some (0, b.core, b.dump)
      else (findLocalVar xs target).map (fun (i, rct, rdt) => (i + 1, rct, rdt))

/-- A lowered expression and the kernel type it was built at. -/
structure Lowered where
  ann : AnnotatedExpr
  ty  : CoreTy

structure MutCellCap where
  name     : String
  cellTy   : CoreTy
  effLabel : String

/-- The continuation of the handler clause being lowered. -/
structure ResumeCap where
  /-- Local that holds the continuation. -/
  name  : String
  /-- Type of the value the operation returns to its `perform` site. -/
  argTy : CoreTy
  /-- Answer type of the handler. -/
  resTy : CoreTy
  /-- Effect row of the continuation. -/
  eff   : Row CoreTy

structure LowerEnv where
  fnName        : String
  cfg           : LowerConfig
  locals        : Locals
  muts          : List MutCellCap
  activeEff     : Row CoreTy
  activeDumpEff : DumpRow DumpTy
  resume        : Option ResumeCap := none
  /-- Kernel labels of the handler nest whose operation clause is being lowered, innermost
      first: the frames between the clause and the source handler's outer row. A `perform` or a
      call inside the clause that names one of them is masked past it. -/
  nestLabels    : List String := []

def LowerEnv.lowerTy (env : LowerEnv) (t : DumpTy) : CoreTy :=
  lowerDumpTyFull tyWalkFuel env.cfg t

def LowerEnv.lowerEff (env : LowerEnv) (r : DumpRow DumpTy) : Row CoreTy :=
  lowerEffRowFull tyWalkFuel env.cfg r

def LowerEnv.bind (env : LowerEnv) (b : LocalBind) : LowerEnv :=
  { env with locals := b :: env.locals }

/-- Lowering state: the assumption context `Γ_ext` and the effect signature entries of every
    kernel effect label performed or handled in the function, both derived from declarations. -/
structure LowerState where
  assumptions     : List VerifiedAssumption := []
  sigEntries      : List (String × EffEntry) := []
  nextDirectMutId : Nat := 0

abbrev LowerM := ExceptT String (StateM LowerState)

def liftPure {α : Type} (r : Except String α) : LowerM α :=
  match r with
  | .ok v => pure v
  | .error msg => throw msg

def allocVerifiedSlot (a : VerifiedAssumption) : LowerM Nat := do
  let st ← get
  let k := st.assumptions.length
  set { st with assumptions := st.assumptions ++ [a] }
  return k

def freshDirectMutId : LowerM Nat := do
  let st ← get
  let id := st.nextDirectMutId
  set { st with nextDirectMutId := id + 1 }
  return id

/-- Records the signature of kernel effect label `label`; one label has exactly one signature. -/
def registerEffSig (label : String) (entry : EffEntry) : LowerM Unit := do
  let st ← get
  match st.sigEntries.find? (fun (l, _) => l == label) with
  | some (_, prev) =>
      if coreTyEq prev.paramTy entry.paramTy && coreTyEq prev.retTy entry.retTy && prev.mode == entry.mode then
        return ()
      else
        throw s!"effect label '{label}' used at two different signatures"
  | none => set { st with sigEntries := st.sigEntries ++ [(label, entry)] }

/-- Effect signature of a lowered function: the recorded entries, `.control` elsewhere. -/
def effSigOfEntries (entries : List (String × EffEntry)) : EffSig :=
  fun l =>
    match entries.find? (fun (l', _) => l' == l) with
    | some (_, e) => e
    | none => { paramTy := .unit, retTy := .unit, mode := .control }

/-- A reference to a fresh assumption slot. The assumption context follows the locals, so slot
    `k` is De Bruijn index `env.locals.length + k`. Inside enclosing `runSt` / `asyncScope`
    `tyLam` scopes, the assumption will be generalized with `forallTy` on scope exit and is
    instantiated here at each enclosing region type variable (outermost first). -/
def allocVerifiedVar (env : LowerEnv) (a : VerifiedAssumption) : LowerM AnnotatedExpr := do
  let k ← allocVerifiedSlot a
  let base := AnnotatedExpr.var (env.locals.length + k)
  let regDepths :=
    (env.cfg.regQuantStack.zipIdx.filterMap (fun (isReg, d) => if isReg then some d else none)).reverse
  return regDepths.foldl (fun acc d => .tyApp (.tvar d) acc) base

/-- Open-recursion handle of the lowering: the per-construct helpers are not recursive
    themselves and reach their sub-expressions through it, so the only recursion is the fuel
    recursion of `lowerExpr`. -/
structure LowerRec where
  infer : LowerEnv → DumpExpr → LowerM Lowered

end Rowa.Check
