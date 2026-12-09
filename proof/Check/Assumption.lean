import Syntax

/-!
# External Assumption Algebra and Certification Tiers (`Check/Assumption.lean`)

`VerifiedAssumption` is the closed set of context entries (`Γ_ext`) a lowered function may be
typed against, and `CertTier` classifies a function by the entries it used. `Boundary.lean`
pins the classification of every constructor.
-/

namespace Rowa.Check

open Rowa.Soundness

/-- Closed algebra of every external context assumption (`Γ_ext`) permitted during
    Translation Validation lowering (`Check/Lower/*.lean` -> `checkCalculusExpr`).
    Crucially, there is **no** generic/unverified coercion constructor: every assumption's
    `CoreTy` is derived from a verified declaration table entry (`g.fns`, `g.enums`,
    `g.effects`, `g.traits`) or a verified primitive/pattern rule. -/
inductive VerifiedAssumption where
  | topFnRef      (fnName : String) (ty : CoreTy)
  | primIntrinsic (opName : String) (ty : CoreTy)
  | nominalIntro  (enumName ctorName : String) (ty : CoreTy)
  | nominalElim   (enumName : String) (ty : CoreTy)
  | traitMethod   (traitName methodName : String) (ty : CoreTy)
  deriving Repr

def VerifiedAssumption.ty : VerifiedAssumption → CoreTy
  | .topFnRef _ t
  | .primIntrinsic _ t
  | .nominalIntro _ _ t
  | .nominalElim _ t
  | .traitMethod _ _ t => t

/-- Rebuilds an assumption with its type transformed by `f`. -/
def VerifiedAssumption.mapTy (f : CoreTy → CoreTy) : VerifiedAssumption → VerifiedAssumption
  | .topFnRef nm t => .topFnRef nm (f t)
  | .primIntrinsic op t => .primIntrinsic op (f t)
  | .nominalIntro en cn t => .nominalIntro en cn (f t)
  | .nominalElim en t => .nominalElim en (f t)
  | .traitMethod tr mn t => .traitMethod tr mn (f t)

/-- Rebuilds an assumption with its type transformed monadically by `f`. -/
def VerifiedAssumption.mapTyM {m : Type → Type} [Monad m] (f : CoreTy → m CoreTy) :
    VerifiedAssumption → m VerifiedAssumption
  | .topFnRef nm t => return .topFnRef nm (← f t)
  | .primIntrinsic op t => return .primIntrinsic op (← f t)
  | .nominalIntro en cn t => return .nominalIntro en cn (← f t)
  | .nominalElim en t => return .nominalElim en (← f t)
  | .traitMethod tr mn t => return .traitMethod tr mn (← f t)

/-- `true` for undischarged core-semantics gap constructors (`Ω`). Every `VerifiedAssumption`
    constructor is now a declaration/link interface (`Δ`) or backend primitive contract, so no
    undischarged gap constructor remains in the algebra (`∀ a, a.isGap = false`). -/
def VerifiedAssumption.isGap : VerifiedAssumption → Bool
  | .topFnRef _ _
  | .primIntrinsic _ _
  | .nominalIntro _ _ _
  | .nominalElim _ _
  | .traitMethod _ _ _ => false

/-- Certification tier of one `CoreFnDecl`, determined solely by its assumption context.
    - `closed`   (A): no assumptions at all; `HasType` holds in the empty external context.
    - `declOnly` (B): only `Δ`/primitive assumptions; `HasType` holds relative to declarations.
    - `hasGap`   (C): unreachable (`0` gap constructors remain in `VerifiedAssumption`). -/
inductive CertTier where
  | closed
  | declOnly
  | hasGap
  deriving DecidableEq, Repr

def classifyTier (assumptions : List VerifiedAssumption) : CertTier :=
  if assumptions.isEmpty then .closed
  else if assumptions.any VerifiedAssumption.isGap then .hasGap
  else .declOnly

/-- Whole-program certification report: function counts per tier (`tierC` is provably `0`). -/
structure CertReport where
  total : Nat := 0
  tierA : Nat := 0
  tierB : Nat := 0
  tierC : Nat := 0
  deriving Repr, DecidableEq

def CertReport.add (a b : CertReport) : CertReport :=
  {
    total := a.total + b.total
    tierA := a.tierA + b.tierA
    tierB := a.tierB + b.tierB
    tierC := a.tierC + b.tierC
  }

def CertReport.record (r : CertReport) (assumptions : List VerifiedAssumption) : CertReport :=
  let b2n (b : Bool) : Nat := if b then 1 else 0
  let tier := classifyTier assumptions
  {
    total := r.total + 1
    tierA := r.tierA + b2n (tier == .closed)
    tierB := r.tierB + b2n (tier == .declOnly)
    tierC := r.tierC + b2n (tier == .hasGap)
  }

end Rowa.Check
