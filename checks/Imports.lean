import Lean.Elab.ParseImportsFast

/-! Direct imports between the mathematical objects in this repository.
Every source is checked, so a forbidden edge cannot hide behind a local helper. -/

open Lean

def allowed : List (Name × List Name) :=
  [(`Rowa.Core, []),
   (`Rowa.Row, []),
   (`Rowa.Effect, [`Rowa.Row]),
   (`Rowa.Algebra.RelativeMonad, []),
   (`Rowa.Algebra.Instances, [`Rowa.Algebra.RelativeMonad, `Rowa.Core.Substitution, `Rowa.Effect.Free])]

def main : IO Unit := do
  for file in ← System.FilePath.walkDir "Rowa" do
    unless file.extension == some "lean" do continue
    let src ← moduleNameOfFileName file (some ".")
    let some (area, deps) := allowed.find? (fun (a, _) => a.isPrefixOf src)
      | throw <| IO.userError s!"{src} has no declared import boundary"
    let header ← parseImports' (← IO.FS.readFile file) file.toString
    for imp in header.imports do
      let dst := imp.module
      if (`Rowa).isPrefixOf dst && !(area :: deps).any (fun a => a.isPrefixOf dst) then
        throw <| IO.userError s!"{src} cannot import {dst}"
