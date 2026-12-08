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

def main (args : List String) : IO UInt32 := do
  match args with
  | "check" :: files =>
      if files.isEmpty then
        IO.eprintln "Usage: rowa-certify check <core1.json> [<core2.json> ...]"
        return 1
      let mut grandTotal := 0
      let mut grandKernel := 0
      let mut grandClosed := 0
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
            | .ok (tot, kern, closed) =>
                grandTotal := grandTotal + tot
                grandKernel := grandKernel + kern
                grandClosed := grandClosed + closed
                IO.println s!"✓ [{path}] certified {tot} CoreFnDecl(s) ({kern}/{tot} kernel-proved HasType, {closed} closed pure)"
      IO.println s!"✓ Certified {grandTotal} total CoreFnDecl(s) ({grandKernel}/{grandTotal} kernel-proved HasType, {grandClosed} closed pure) across {files.length} target(s)"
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
  | _ =>
      IO.eprintln "Usage:\n  rowa-certify check <core1.json> [...]\n  rowa-certify eval <core.json> <fnName>"
      return 1
