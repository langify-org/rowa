import Bridge
import Check
import Eval

/-!
# `rowa-certify` — Mechanized Lean 4 Translation Validator & Differential Conformance CLI

Subcommands:
- `rowa-certify check <core1.json> [<core2.json> ...]`:
  Parses `rowac dump-core` JSON outputs and certifies every `CoreFnDecl` via `Rowa.Check.certifyDumpProgram`,
  requiring 100% of functions to pass both the `DumpTy` validator `checkDumpExpr` and, after lowering, the kernel-proved `checkCalculusExpr`
  (`checkCalculusExpr_sound` -> `HasType`).
- `rowa-certify profile <core.json> [<fnName> ...]`:
  Certifies each function (or only the named ones) separately and prints the ones that are slow
  (>= 200ms), tier C, or rejected.
- `rowa-certify eval <core.json> <fnName>`:
  Evaluates `<fnName>` in Lean 4's independent delimited-continuation Core IR reference evaluator
  (`Rowa.Eval.evalDumpProgram`) and prints its canonical output for differential testing against Wasmtime.
- `rowa-certify eval-exports <core.json>`:
  Evaluates every monomorphic 0-argument `pub fn` export in `Rowa.Eval.evalDumpProgram` and prints
  `<fnName>() => <value>` lines matching `rowa run` for differential conformance against Wasmtime.
-/

open Rowa.Bridge
open Rowa.Check
open Rowa.Eval

private def fmtReport (r : CertReport) : String :=
  s!"A(closed)={r.tierA} B(decl-only)={r.tierB} C(gap)={r.tierC} of {r.total}"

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
  | "profile" :: path :: only =>
      let raw ← IO.FS.readFile path
      match parseDumpProgram raw with
      | .error err =>
          IO.eprintln s!"JSON parse error: {err}"
          return 1
      | .ok prog =>
          let g : ValidatorGlobal := {
            enums := prog.enums, effects := prog.effects, traits := prog.traits,
            impls := prog.impls, fns := prog.fns }
          for decl in prog.fns.filter (fun d => only.isEmpty || only.contains d.name) do
            let t0 ← IO.monoMsNow
            let tier ← match certifyDumpFn g decl with
              | .ok assumptions =>
                  if assumptions.any (·.isGap) then pure "C"
                  else pure "ok"
              | .error err => pure s!"ERR {err.take 1500}"
            let t1 ← IO.monoMsNow
            if t1 - t0 ≥ 200 || tier != "ok" then
              IO.println s!"{t1 - t0}ms {tier} {decl.name}"
          return 0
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
  | ["eval-exports", path] =>
      let raw ← IO.FS.readFile path
      match parseDumpProgram raw with
      | .error err =>
          IO.eprintln s!"✗ [{path}] JSON parse error: {err}"
          return 1
      | .ok prog =>
          let targets := prog.fns.filter (fun d =>
            d.isPub && d.tyVars.isEmpty && d.rowVars.isEmpty && d.params.isEmpty)
          if targets.isEmpty then
            IO.eprintln s!"✗ [{path}] no 0-arg public exports found"
            return 1
          for decl in targets do
            match evalDumpProgram prog decl.name with
            | .error err =>
                IO.eprintln s!"✗ [{path}::{decl.name}] evaluation error: {err}"
                return 1
            | .ok outStr =>
                let rendered :=
                  match decl.ret with
                  | .int64 => s!"{outStr}L"
                  | _ => outStr
                IO.println s!"{decl.name}() => {rendered}"
          return 0
  | _ =>
      IO.eprintln "Usage:\n  rowa-certify check [--max-gap <n>] <core1.json> [...]\n  rowa-certify profile <core.json> [<fnName> ...]\n  rowa-certify eval <core.json> <fnName>\n  rowa-certify eval-exports <core.json>"
      return 1
