# nix/lib.nix — Nix-native build combinators for Rowa modules and WASI 0.3 components ("Nix as Cargo")
{
  pkgs,
  lib,
}:
let
  wasmOpt = "component-model-async=y,component-model-more-async-builtins=y,gc=y,function-references=y,tail-call=y,exceptions=y";
  wasmFlags = "-C cache=n -W ${wasmOpt}";
  coreFlags = "-C cache=n -W gc=y,function-references=y,tail-call=y,exceptions=y";
  wasmtimeBin = lib.getExe pkgs.wasmtime;
  wasmToolsBin = "${pkgs.wasm-tools}/bin/wasm-tools";

  compileCwasm =
    name: wasm:
    pkgs.runCommand "${name}.cwasm" { } ''
      ${wasmtimeBin} compile -C parallel-compilation=y -S p3=y ${wasmFlags} ${wasm} -o "$out"
    '';

  mkToolchain =
    {
      compilerWasm,
      stdDir,
    }:
    let
      compilerCwasm = compileCwasm "rowac" compilerWasm;
      runCompiler =
        argsStr:
        "${wasmtimeBin} run --allow-precompiled -S p3=y ${wasmFlags} -S \"cwd=$PWD\" --dir=. --dir=/ --env ROWA_STD_DIR=${stdDir} ${compilerCwasm} ${argsStr}";
    in
    rec {
      inherit compilerWasm compilerCwasm stdDir;

      # Compile a `.rowa` entrypoint (Core Wasm 3.0 module or WASI 0.3 Component) and validate with `wasm-tools`.
      build =
        {
          name,
          src,
          entry,
        }:
        pkgs.runCommand "${name}.wasm" { } ''
          cd ${src}
          ${runCompiler "build ${lib.escapeShellArg entry} -o \"$out\""} >/dev/null
          ${wasmToolsBin} validate --features all "$out"
        '';

      # Lower a `.rowa` entrypoint to canonical Core IR JSON (`rowac dump-core`).
      dumpCore =
        {
          name,
          src,
          entry,
        }:
        pkgs.runCommand "${name}.core.json" { } ''
          cd ${src}
          ${runCompiler "dump-core ${lib.escapeShellArg entry} -o \"$out\""} >/dev/null
        '';

      # Link an ordered chain of WASI 0.3 components (`upstream -> ... -> downstream`) in Pure Rowa.
      compose =
        {
          name,
          components,
          wits ? [ ],
        }:
        let
          compArgs = lib.escapeShellArgs (map toString components);
          witArgs = lib.concatMapStringsSep " " (w: "--wit ${lib.escapeShellArg (toString w)}") wits;
        in
        pkgs.runCommand "${name}.wasm" { } ''
          ${runCompiler "compose ${compArgs} ${witArgs} -o \"$out\""} >/dev/null
          ${wasmToolsBin} validate --features all "$out"
        '';

      # Compile all `.rowa` test files in `targets` into a single self-reporting WASI 0.3 test component.
      buildTestSuite =
        {
          name,
          src,
          targets ? [ "tests" ],
          filter ? "",
        }:
        let
          filterArg = lib.optionalString (filter != "") "--filter ${lib.escapeShellArg filter}";
          targetArgs = lib.escapeShellArgs targets;
        in
        pkgs.runCommand "${name}.wasm" { } ''
          cd ${src}
          ${runCompiler "compile-test -o \"$out\" ${filterArg} ${targetArgs}"}
          ${wasmToolsBin} validate --features all "$out"
        '';

      # Compile a `.rowa` entrypoint or zero-arg `pub fn` harness into a runnable WASI 0.3 CLI component.
      buildRun =
        {
          name,
          src,
          entry,
          fn ? null,
        }:
        let
          fnArg = lib.optionalString (fn != null) "--fn ${lib.escapeShellArg fn}";
        in
        pkgs.runCommand "${name}.wasm" { } ''
          cd ${src}
          ${runCompiler "compile-run ${lib.escapeShellArg entry} -o \"$out\" ${fnArg}"}
          ${wasmToolsBin} validate --features all "$out"
        '';

      # Check formatting across `targets` inside `src`.
      checkFmt =
        {
          name ? "rowa-check-fmt",
          src,
          targets ? [ ],
        }:
        pkgs.runCommand name { } ''
          cd ${src}
          ${runCompiler "fmt --check ${lib.escapeShellArgs targets}"}
          touch "$out"
        '';

      # Execute a WASI 0.3 component (precompiled to `.cwasm` by Nix) as a check or data-producing derivation.
      runComponent =
        {
          name,
          wasm,
          src ? null,
          args ? [ ],
          env ? { },
          http ? false,
          network ? false,
          writableWorkdir ? false,
          captureStdout ? false,
          expectFailure ? false,
          extraDeps ? [ ],
        }:
        let
          cwasm = compileCwasm name wasm;
          envFlags = lib.concatStringsSep " " (
            lib.mapAttrsToList (k: v: "--env ${lib.escapeShellArg "${k}=${v}"}") env
          );
          httpFlag = lib.optionalString http "-S http=y";
          netFlag = lib.optionalString network "-S inherit-network=y -S allow-ip-name-lookup=y";
          cdCmd =
            if src == null then
              ""
            else if writableWorkdir then
              "cp -r ${src} work && chmod -R u+w work && cd work"
            else
              "cd ${src}";
           redirect = if captureStdout then "> \"$out\"" else "";
          touchCmd = lib.optionalString (!captureStdout) "touch \"$out\"";
          invoc = "${wasmtimeBin} run --allow-precompiled -S p3=y ${httpFlag} ${netFlag} ${wasmFlags} -S \"cwd=$PWD\" --dir=. --dir=/ ${envFlags} ${cwasm} ${lib.escapeShellArgs args} ${redirect}";
        in
        pkgs.runCommand name { deps = extraDeps; } ''
          ${cdCmd}
          ${if expectFailure then "! (${invoc})" else invoc}
          ${touchCmd}
        '';

      # Execute Pure Core Wasm 3.0 exported functions and assert exact scalar outputs.
      verifyCoreExports =
        {
          name,
          cases,
        }:
        let
          lines = map (
            c:
            "test \"$(${wasmtimeBin} run ${coreFlags} --invoke ${lib.escapeShellArg c.export} ${c.wasm} 2>/dev/null)\" = ${lib.escapeShellArg c.expected}"
          ) cases;
        in
        pkgs.runCommand name { } ''
          ${lib.concatStringsSep "\n" lines}
          touch "$out"
        '';
    };
in
{
  inherit
    wasmOpt
    wasmFlags
    coreFlags
    compileCwasm
    mkToolchain
    ;
}
