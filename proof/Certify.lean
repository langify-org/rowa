import Bridge
import Check
import Eval

/-!
# `rowa-certify` — Mechanized Lean 4 Translation Validator & Differential Conformance CLI

Subcommands:
- `rowa-certify check <core1.json> [<core2.json> ...]`:
  Parses `rowac dump-core` JSON outputs and certifies every `CoreFnDecl` via `Rowa.Check.certifyDumpProgram`,
  requiring 100% of functions to pass both `checkDumpExpr` and the kernel-proved `checkCalculusExpr`
  (`checkCalculusExpr_sound` -> `HasType`).
- `rowa-certify eval <core.json> <fnName>`:
  Evaluates `<fnName>` in Lean 4's independent delimited-continuation Core IR reference evaluator
  (`Rowa.Eval.evalDumpProgram`) and prints its canonical output for differential testing against Wasmtime.
-/

open Rowa.Bridge
open Rowa.Check
open Rowa.Eval

private def fmtReport (r : CertReport) : String :=
  s!"A(closed)={r.tierA} B(decl-only)={r.tierB} C(gap)={r.tierC} of {r.total}" ++
  s!" | gap fns: match={r.fnsWithMatchElim} handle={r.fnsWithHandleElim} perform={r.fnsWithEffectOp}" ++
  s!" resume={r.fnsWithResumeCont} letMut={r.fnsWithMutCap}"

private def checkFiles (maxGap : Option Nat) (files : List String) : IO UInt32 := do
  if files.isEmpty then
    IO.eprintln "Usage: rowa-certify check [--max-gap <n>] <core1.json> [<core2.json> ...]"
    return 1
  let mut grand : CertReport := {}
  for path in files do
    let raw ← IO.FS.readFile path
    match parseDumpProgram raw with
    | .error err =>
        IO.eprintln s!"✗ [{path}] JSON parse error: {err}"
        return 1
    | .ok prog =>
        match certifyDumpProgram prog with
        | .error err =>
            IO.eprintln s!"✗ [{path}] Core IR certification failed: {err}"
            return 1
        | .ok report =>
            grand := grand.add report
            IO.println s!"✓ [{path}] {fmtReport report}"
  IO.println s!"✓ Total across {files.length} target(s): {fmtReport grand}"
  IO.println s!"  discharged (A+B) = {grand.tierA + grand.tierB}/{grand.total}; undischarged gap (C) = {grand.tierC}/{grand.total}"
  match maxGap with
  | some limit =>
      if grand.tierC > limit then
        IO.eprintln s!"✗ tier C regression: {grand.tierC} function(s) rely on undischarged gap assumptions, limit is {limit}"
        return 1
      if grand.tierC < limit then
        IO.println s!"  note: tier C is {grand.tierC}, below the pinned limit {limit}; lower --max-gap to lock the gain"
      return 0
  | none => return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "check" :: "--max-gap" :: n :: files =>
      match n.toNat? with
      | some limit => checkFiles (some limit) files
      | none =>
          IO.eprintln s!"--max-gap expects a natural number, got '{n}'"
          return 1
  | "check" :: files => checkFiles none files
  | ["eval", path, fnName] =>
      let raw ← IO.FS.readFile path
      match parseDumpProgram raw with
      | .error err =>
          IO.eprintln s!"✗ [{path}] JSON parse error: {err}"
          return 1
      | .ok prog =>
          match evalDumpProgram prog fnName with
          | .error err =>
              IO.eprintln s!"✗ [{path}::{fnName}] evaluation error: {err}"
              return 1
          | .ok outStr =>
              IO.println outStr
              return 0
  | _ =>
      IO.eprintln "Usage:\n  rowa-certify check [--max-gap <n>] <core1.json> [...]\n  rowa-certify eval <core.json> <fnName>"
      return 1
