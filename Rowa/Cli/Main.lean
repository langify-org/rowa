import Rowa

open Rowa

/-- Pretty-print a generalized top-level function signature (simplifying unconstrained pure effect rows). -/
private def ppFnSig (f : TFnDecl) : String := Id.run do
  let paramTys := f.params.map Prod.snd
  let displayEff : Row := match f.effRow with
    | .var rv =>
      let usedElsewhere := paramTys.any (occursRowInTy rv) || occursRowInTy rv f.retTy
      if usedElsewhere then f.effRow else .empty
    | other => other
  let psStr := String.intercalate ", " (f.params.map fun (p, t) => s!"{p}: {ppTy t}")
  let pubPrefix := if f.isPub then "pub " else ""
  let effSuffix := match displayEff with
    | .empty => " / {}"
    | r      => ppEffRow r
  return s!"{pubPrefix}fn {f.name}({psStr}) -> {ppTy f.retTy}{effSuffix}"

private def replaceExtWasm (path : String) : String :=
  ((System.FilePath.mk path).withExtension "wasm").toString

private def usage : String :=
  "rowa v0.2 — Sound Row-Polymorphic WasmGC Language (written in Lean 4)\n\n" ++
  "Usage:\n" ++
  "  rowa check <file.rowa>                          Check module DAG and print inferred signatures\n" ++
  "  rowa build <file.rowa> [-o out.wasm]            Compile module DAG to a standalone WasmGC binary\n" ++
  "  rowa run   <file.rowa> [--host h.mjs] [fnName]  Compile and run on Node.js (V8 WasmGC + JSPI)\n"

private def parseRunArgs (args : List String) : Except String (String × Option String × Option String) := do
  match args with
  | [] => throw "missing <file.rowa> path"
  | path :: rest =>
    let rec loop (xs : List String) (host? fn? : Option String) : Except String (Option String × Option String) :=
      match xs with
      | [] => .ok (host?, fn?)
      | "--host" :: h :: tl => loop tl (some h) fn?
      | "--host" :: [] => .error "expected JS module path after '--host'"
      | f :: tl =>
        if fn?.isSome then .error s!"unexpected extra argument '{f}'"
        else loop tl host? (some f)
    let (h?, f?) ← loop rest none none
    return (path, h?, f?)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", path] =>
    match ← loadAndInferEntry path with
    | .error err =>
      IO.eprintln s!"✗ {err}"
      return 1
    | .ok (_, rootProg) =>
      for eff in rootProg.effects do
        let pfx := (if eff.isPub then "pub " else "") ++ (if eff.isExtern then "extern " else "")
        IO.println s!"{pfx}effect {eff.name} \{"
        for op in eff.ops do
          let ps := String.intercalate ", " (op.paramTys.map ppTy)
          IO.println s!"  fn {op.name}({ps}) -> {ppTy op.retTy}"
        IO.println "}"
      for fnDecl in rootProg.fns do
        IO.println (ppFnSig fnDecl)
      return 0

  | ["build", path] =>
    let outPath := replaceExtWasm path
    match ← loadAndInferEntry path with
    | .error err =>
      IO.eprintln s!"✗ {err}"
      return 1
    | .ok (linkedProg, _) =>
      match compileProgramToWasm linkedProg with
      | .error err =>
        IO.eprintln s!"✗ {err}"
        return 1
      | .ok bytes =>
        IO.FS.writeBinFile outPath bytes
        let pubNames := (linkedProg.fns.filter (·.isPub)).map (·.name)
        IO.println s!"✓ Built {outPath} ({bytes.size} bytes) — exports: {String.intercalate ", " pubNames}"
        return 0

  | ["build", path, "-o", outPath] =>
    match ← loadAndInferEntry path with
    | .error err =>
      IO.eprintln s!"✗ {err}"
      return 1
    | .ok (linkedProg, _) =>
      match compileProgramToWasm linkedProg with
      | .error err =>
        IO.eprintln s!"✗ {err}"
        return 1
      | .ok bytes =>
        IO.FS.writeBinFile outPath bytes
        let pubNames := (linkedProg.fns.filter (·.isPub)).map (·.name)
        IO.println s!"✓ Built {outPath} ({bytes.size} bytes) — exports: {String.intercalate ", " pubNames}"
        return 0

  | "run" :: rest =>
    let (path, hostOpt, targetFn?) ← match parseRunArgs rest with
      | .ok res => pure res
      | .error e =>
        IO.eprintln s!"✗ {e}"
        return 1
    match ← loadAndInferEntry path with
    | .error err =>
      IO.eprintln s!"✗ {err}"
      return 1
    | .ok (linkedProg, _) =>
      match compileProgramToWasm linkedProg with
      | .error err =>
        IO.eprintln s!"✗ {err}"
        return 1
      | .ok bytes =>
        let stamp ← IO.monoNanosNow
        let tmpWasm := s!"/tmp/rowa-run-{stamp}.wasm"
        IO.FS.writeBinFile tmpWasm bytes
        let pubFns := linkedProg.fns.filter (·.isPub)
        let selected ← match targetFn? with
          | none => pure pubFns
          | some fnName =>
            match pubFns.find? (fun f => f.name == fnName) with
            | some f => pure [f]
            | none   =>
              try IO.FS.removeFile tmpWasm catch _ => pure ()
              IO.eprintln s!"✗ No exported 'pub fn {fnName}' found"
              return 1

        -- Build metadata `[name, retKind, usesExternEff]`
        let metaJsonEntries := selected.map fun f => Id.run do
          let defaultRowArgs := f.rowVars.map fun _ => Row.empty
          let mut rm0 : Std.HashMap Nat Row := {}
          for (rv, ra) in f.rowVars.zip defaultRowArgs do
            rm0 := rm0.insert rv ra
          let hasExtEff := !(canonEffNames (closeRow (substVarsRow {} rm0 f.effRow))).isEmpty
          let kind := match closeTy f.retTy with
            | .bool => "bool"
            | .unit => "unit"
            | .int  => "int"
            | .str  => "str"
            | _     => "wasm-gc-ref"
          s!"[\"{f.name}\",\"{kind}\",{if hasExtEff then "true" else "false"}]"
        let metaJson := "[" ++ String.intercalate "," metaJsonEntries ++ "]"
        let hostArg := hostOpt.getD ""

        let jsRunner :=
          "const fs = require('node:fs');\n" ++
          "const path = require('node:path');\n" ++
          "const { pathToFileURL } = require('node:url');\n" ++
          "(async () => {\n" ++
          "  const wasmBytes = fs.readFileSync(process.argv[1]);\n" ++
          "  const targets = JSON.parse(process.argv[2]);\n" ++
          "  const hostPath = process.argv[3];\n" ++
          "  const userHandlers = hostPath ? ((await import(pathToFileURL(path.resolve(hostPath)).href)).default || {}) : {};\n" ++
          "  const defaultHandlers = {\n" ++
          "    Console: { log: (msg) => { console.log(msg); return 0; } }\n" ++
          "  };\n" ++
          "  const mod = new WebAssembly.Module(wasmBytes, { builtins: ['js-string'], importedStringConstants: 'str' });\n" ++
          "  const imports = {};\n" ++
          "  for (const imp of WebAssembly.Module.imports(mod)) {\n" ++
          "    if (imp.module.startsWith('effect:')) {\n" ++
          "      const effName = imp.module.slice('effect:'.length);\n" ++
          "      const impl = (userHandlers[effName] && userHandlers[effName][imp.name]) ||\n" ++
          "                   (defaultHandlers[effName] && defaultHandlers[effName][imp.name]);\n" ++
          "      if (!impl) {\n" ++
          "        throw new Error(`Missing host handler for extern effect '${effName}.${imp.name}' (pass --host <file.mjs>)`);\n" ++
          "      }\n" ++
          "      if (!imports[imp.module]) imports[imp.module] = {};\n" ++
          "      imports[imp.module][imp.name] = new WebAssembly.Suspending(async (...args) => {\n" ++
          "        const res = await impl(...args);\n" ++
          "        if (res === undefined || res === null) return 0;\n" ++
          "        if (typeof res === 'boolean') return res ? 1 : 0;\n" ++
          "        return res;\n" ++
          "      });\n" ++
          "    }\n" ++
          "  }\n" ++
          "  const inst = new WebAssembly.Instance(mod, imports);\n" ++
          "  for (const [name, kind, isAsync] of targets) {\n" ++
          "    const fn = isAsync ? WebAssembly.promising(inst.exports[name]) : inst.exports[name];\n" ++
          "    const raw = await fn();\n" ++
          "    let fmt = raw;\n" ++
          "    if (kind === 'bool') fmt = raw !== 0 ? 'true' : 'false';\n" ++
          "    else if (kind === 'unit') fmt = '()';\n" ++
          "    else if (kind === 'wasm-gc-ref') fmt = '<wasm-gc-value>';\n" ++
          "    console.log(`${name}() => ${fmt}`);\n" ++
          "  }\n" ++
          "})().catch((e) => { console.error(e); process.exit(1); });\n"

        let out ← IO.Process.output {
          cmd  := "node"
          args := #["-e", jsRunner, tmpWasm, metaJson, hostArg]
        }
        try IO.FS.removeFile tmpWasm catch _ => pure ()
        if out.exitCode != 0 then
          IO.eprintln s!"✗ Wasm runtime error:\n{out.stderr}"
          return out.exitCode
        IO.print out.stdout
        return 0

  | _ =>
    IO.println usage
    return 1
