import Rowa

open Rowa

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

private def tyAbiKind (t : Ty) : String :=
  match closeTy t with
  | .int      => "int"
  | .bool     => "bool"
  | .str      => "str"
  | .bytes    => "bytes"
  | .unit     => "unit"
  | .extern _ => "extern"
  | _         => "wasm-gc-ref"

private def replaceExtWasm (path : String) : String :=
  ((System.FilePath.mk path).withExtension "wasm").toString

private def usage : String :=
  "rowa v0.3 — Pure Core Wasm 3.0 Row-Polymorphic Compiler (written in Lean 4)\n\n" ++
  "Usage:\n" ++
  "  rowa check <file.rowa>                          Check module DAG and print inferred signatures\n" ++
  "  rowa build <file.rowa> [-o out.wasm]            Compile module DAG to a pure Core Wasm 3.0 binary\n" ++
  "  rowa run   <file.rowa> [--host h.mjs] [fnName]  Compile and run on standard WasmGC + JSPI\n"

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
      for en in rootProg.enums do
        let pfx := if en.isPub then "pub " else ""
        IO.println s!"{pfx}enum {en.name} \{"
        for (cName, fTys) in en.ctors do
          if fTys.isEmpty then
            IO.println s!"  {cName}"
          else
            IO.println s!"  {cName}({String.intercalate ", " (fTys.map ppTy)})"
        IO.println "}"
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

        -- Exported function metadata `[name, retKind, usesExternEff]`
        let metaJsonEntries := selected.map fun f => Id.run do
          let defaultRowArgs := f.rowVars.map fun _ => Row.empty
          let mut rm0 : Std.HashMap Nat Row := {}
          for (rv, ra) in f.rowVars.zip defaultRowArgs do
            rm0 := rm0.insert rv ra
          let hasExtEff := !(canonEffNames (closeRow (substVarsRow {} rm0 f.effRow))).isEmpty
          let kind := tyAbiKind f.retTy
          s!"[\"{f.name}\",\"{kind}\",{if hasExtEff then "true" else "false"}]"
        let metaJson := "[" ++ String.intercalate "," metaJsonEntries ++ "]"

        -- Extern effect operation ABI metadata `{"Eff.op": [["pKind", ...], "retKind"]}`
        let mut effMetaPairs : List String := []
        for eff in linkedProg.effects do
          if eff.isExtern then
            for op in eff.ops do
              let pKinds := op.paramTys.map fun pt => s!"\"{tyAbiKind pt}\""
              let rKind := tyAbiKind op.retTy
              effMetaPairs := effMetaPairs ++ [
                s!"\"{eff.name}.{op.name}\":[[{String.intercalate "," pKinds}],\"{rKind}\"]"
              ]
        let effMetaJson := "{" ++ String.intercalate "," effMetaPairs ++ "}"
        let hostArg := hostOpt.getD ""

        let jsRunner :=
          "const fs = require('node:fs');\n" ++
          "const path = require('node:path');\n" ++
          "const { pathToFileURL } = require('node:url');\n" ++
          "const dec = new TextDecoder();\n" ++
          "const enc = new TextEncoder();\n" ++
          "(async () => {\n" ++
          "  const wasmBytes = fs.readFileSync(process.argv[1]);\n" ++
          "  const targets = JSON.parse(process.argv[2]);\n" ++
          "  const effMeta = JSON.parse(process.argv[3]);\n" ++
          "  const hostPath = process.argv[4];\n" ++
          "  const userHandlers = hostPath ? ((await import(pathToFileURL(path.resolve(hostPath)).href)).default || {}) : {};\n" ++
          "  const defaultHandlers = {\n" ++
          "    Console: { log: (msg) => { console.log(msg); } },\n" ++
          "    Fs: {\n" ++
          "      readFile: (p) => fs.readFileSync(p, 'utf8'),\n" ++
          "      writeBytes: (p, bytes) => { fs.writeFileSync(p, bytes); }\n" ++
          "    }\n" ++
          "  };\n" ++
          "  // Pure Core WebAssembly 3.0 instantiation — ZERO special builtin flags!\n" ++
          "  const mod = new WebAssembly.Module(wasmBytes);\n" ++
          "  let inst;\n" ++
          "  const readBytes = (ref) => {\n" ++
          "    const len = inst.exports.__rowa_bytes_len(ref);\n" ++
          "    const out = new Uint8Array(len);\n" ++
          "    for (let i = 0; i < len; i++) out[i] = inst.exports.__rowa_bytes_get(ref, i);\n" ++
          "    return out;\n" ++
          "  };\n" ++
          "  const writeBytes = (u8) => {\n" ++
          "    const ref = inst.exports.__rowa_bytes_new(u8.length);\n" ++
          "    for (let i = 0; i < u8.length; i++) inst.exports.__rowa_bytes_set(ref, i, u8[i]);\n" ++
          "    return ref;\n" ++
          "  };\n" ++
          "  const fromWasm = (val, kind) => {\n" ++
          "    if (kind === 'str') return dec.decode(readBytes(val));\n" ++
          "    if (kind === 'bytes') return readBytes(val);\n" ++
          "    if (kind === 'bool') return val !== 0;\n" ++
          "    if (kind === 'unit') return undefined;\n" ++
          "    return val;\n" ++
          "  };\n" ++
          "  const toWasm = (val, kind) => {\n" ++
          "    if (kind === 'str') return writeBytes(enc.encode(String(val)));\n" ++
          "    if (kind === 'bytes') return writeBytes(val instanceof Uint8Array ? val : new Uint8Array(val));\n" ++
          "    if (kind === 'bool') return val ? 1 : 0;\n" ++
          "    if (kind === 'unit' || val === undefined || val === null) return 0;\n" ++
          "    return val;\n" ++
          "  };\n" ++
          "  const imports = {};\n" ++
          "  for (const imp of WebAssembly.Module.imports(mod)) {\n" ++
          "    if (imp.module.startsWith('effect:')) {\n" ++
          "      const effName = imp.module.slice('effect:'.length);\n" ++
          "      const grp = userHandlers[effName] || defaultHandlers[effName];\n" ++
          "      const impl = grp && grp[imp.name] ? grp[imp.name].bind(grp) : null;\n" ++
          "      if (!impl) {\n" ++
          "        throw new Error(`Missing host handler for extern effect '${effName}.${imp.name}'`);\n" ++
          "      }\n" ++
          "      const [pKinds, rKind] = effMeta[`${effName}.${imp.name}`] || [[], 'int'];\n" ++
          "      if (!imports[imp.module]) imports[imp.module] = {};\n" ++
          "      imports[imp.module][imp.name] = new WebAssembly.Suspending(async (...rawArgs) => {\n" ++
          "        const jsArgs = rawArgs.map((a, i) => fromWasm(a, pKinds[i] || 'int'));\n" ++
          "        const res = await impl(...jsArgs);\n" ++
          "        return toWasm(res, rKind);\n" ++
          "      });\n" ++
          "    }\n" ++
          "  }\n" ++
          "  inst = new WebAssembly.Instance(mod, imports);\n" ++
          "  for (const [name, kind, isAsync] of targets) {\n" ++
          "    const fn = isAsync ? WebAssembly.promising(inst.exports[name]) : inst.exports[name];\n" ++
          "    const raw = await fn();\n" ++
          "    let fmt;\n" ++
          "    if (kind === 'str') fmt = fromWasm(raw, 'str');\n" ++
          "    else if (kind === 'bytes') fmt = `<Bytes ${readBytes(raw).length}B>`;\n" ++
          "    else if (kind === 'bool') fmt = raw !== 0 ? 'true' : 'false';\n" ++
          "    else if (kind === 'unit') fmt = '()';\n" ++
          "    else if (kind === 'int') fmt = raw;\n" ++
          "    else fmt = '<wasm-gc-value>';\n" ++
          "    console.log(`${name}() => ${fmt}`);\n" ++
          "  }\n" ++
          "})().catch((e) => { console.error(e); process.exit(1); });\n"

        let out ← IO.Process.output {
          cmd  := "node"
          args := #["-e", jsRunner, tmpWasm, metaJson, effMetaJson, hostArg]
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
