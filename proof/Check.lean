import Check.RowDec
import Check.Kernel
import Check.DumpTy
import Check.Decl
import Check.Prim
import Check.Validate
import Check.Spawn
import Check.Assumption
import Check.Lower.Ty
import Check.Lower.Monad
import Check.Lower.Coerce
import Check.Lower.Match
import Check.Lower.Mut
import Check.Lower.Handle
import Check.Lower.OpPoly
import Check.Lower.Expr
import Check.Pipeline

/-!
# Proved Core Calculus Typechecker & `rowac dump-core` Translation Validator (`Check.lean`)

Umbrella of `namespace Rowa.Check`. The import graph is the trust structure:

    Config ─ Check/RowDec ─ Check/Kernel ────────────────────────────┐
    Bridge ─ Check/DumpTy ─ Check/Decl ─┬─ Check/Prim ─ Check/Validate ─┤
                                        ├─ Check/Spawn ─────────────────┤
                                        └─ Check/Lower/* ───────────────┴─ Check/Pipeline

1. **Proved kernel** (`RowDec`, `Kernel`; imports `Config` only, never `Bridge`):
   decidable row and type equivalence (`checkTyEquiv_sound`, `checkRowSub_sound`) and the
   total executable typechecker `checkCalculusExpr` over `AnnotatedExpr`, whose `.ok τ` result
   is mechanically proved to imply `HasType sig emptyStore Γ ε e.erase τ`
   (`checkCalculusExpr_sound`, `checkCalculusExpr_effect_soundness`). It cannot see the dump
   format.
2. **Unproved `DumpTy` validator** (`DumpTy`, `Decl`, `Prim`, `Validate`): `checkDumpExpr`
   re-checks every compiler annotation of a `DumpExpr` against the declaration tables and the
   closed `PrimOp` rules, and enforces the lexical scope of handler-clause rigid variables.
   It is the sole owner of `DumpTy`-level checks.
3. **Unproved kernel lowering** (`Assumption`, `Lower/*`): translates a `ValidatedFn` into an
   `AnnotatedExpr` under an explicit assumption context `Γ_ext : List VerifiedAssumption`. It
   shares the declaration resolvers of `Decl` with the validator and never imports it.
   User effect labels form a multiset in a row, and the calculus has no weakening for a row
   with a variable tail: a call made under more handler frames than the callee's row names is
   wrapped in `mask` (`callMasks`), which skips exactly the surplus frames.
   The lowering is not proved to preserve the meaning of the dumped function.
4. **Pipeline** (`Pipeline`): `validateFn -> lowerDumpFn -> kernelAccept`. The resulting
   `HasType` is relative to `Γ_ext`; `classifyTier` reports per function whether `Γ_ext` is
   empty (tier A) or holds only declaration and primitive interface assumptions (tier B).
   No constructor of `VerifiedAssumption` is an undischarged gap, so tier C is unreachable.
-/
