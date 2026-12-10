# nix/lib.nix — Nix-native WebAssembly Component build combinators for Rowa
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

  wasmtimeTarget = pkgs.stdenv.hostPlatform.rust.rustcTarget;

  compileCwasm =
    name: wasm:
    pkgs.runCommand "${name}.cwasm" { } ''
      ${wasmtimeBin} compile --target ${wasmtimeTarget} -C parallel-compilation=y -S p3=y ${wasmFlags} ${wasm} -o "$out"
    '';

  # Assemble a single self-contained directory of named Rowa packages for `ROWA_PATH`.
  # Copies (rather than absolute `/nix/store` symlinks, which WASI `cap-std` `openAt` rejects) and
  # selects `<dep>/src` at Nix evaluation time when a package uses the `src/mod.rowa` layout.
  mkRowaPath =
    deps:
    let
      copyCommands = lib.mapAttrsToList (
        name: dep:
        let
          pkgRoot =
            if !builtins.pathExists "${dep}/mod.rowa" && builtins.pathExists "${dep}/src/mod.rowa" then
              "${dep}/src"
            else
              "${dep}";
        in
        "cp -rL ${lib.escapeShellArg pkgRoot} \"$out\"/${lib.escapeShellArg name}"
      ) deps;
    in
    pkgs.runCommand "rowa-path" { } (
      lib.concatStringsSep "\n" ([ "mkdir -p \"$out\"" ] ++ copyCommands)
    );

  mkToolchain =
    {
      compilerWasm,
      stdDir,
    }:
    let
      compilerCwasm = compileCwasm "rowac" compilerWasm;
      depEnvFlag =
        deps:
        lib.optionalString (deps != { }) "--env ROWA_PATH=${mkRowaPath deps}";
      runCompilerWithDeps =
        deps: argsStr:
        "${wasmtimeBin} run --allow-precompiled -S p3=y ${wasmFlags} -S \"cwd=$PWD\" --dir=. --dir=/ --env ROWA_STD_DIR=${stdDir} ${depEnvFlag deps} ${compilerCwasm} ${argsStr}";
      runCompiler = runCompilerWithDeps { };
    in
    {
      inherit
        compilerWasm
        compilerCwasm
        stdDir
        mkRowaPath
        ;

      # Compile a `.rowa` entrypoint (Core Wasm 3.0 module or WASI 0.3 Component) and validate with `wasm-tools`.
      build =
        {
          name,
          src,
          entry,
          deps ? { },
        }:
        pkgs.runCommand "${name}.wasm" { } ''
          cd ${src}
          ${runCompilerWithDeps deps "build ${lib.escapeShellArg entry} -o \"$out\""} >/dev/null
          ${wasmToolsBin} validate --features all "$out"
        '';

      # Lower one or more `.rowa` entrypoints (sharing a single module DAG) to canonical Core IR JSON (`rowac dump-core`).
      dumpCore =
        {
          name,
          src,
          entry ? "",
          entries ? [ entry ],
          deps ? { },
        }:
        pkgs.runCommand "${name}.core.json" { } ''
          cd ${src}
          ${runCompilerWithDeps deps "dump-core ${lib.escapeShellArgs entries} -o \"$out\""} >/dev/null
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
          deps ? { },
        }:
        let
          filterArg = lib.optionalString (filter != "") "--filter ${lib.escapeShellArg filter}";
          targetArgs = lib.escapeShellArgs targets;
        in
        pkgs.runCommand "${name}.wasm" { } ''
          cd ${src}
          ${runCompilerWithDeps deps "compile-test -o \"$out\" ${filterArg} ${targetArgs}"}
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

      # Execute a WASI 0.3 component under explicit default-deny capabilities.
      # Single-shot test components run directly without redundant `.cwasm` AOT derivations unless `precompile = true`.
      runComponent =
        {
          name,
          wasm,
          src ? null,
          dirs ? [ ],
          args ? [ ],
          env ? { },
          http ? false,
          network ? false,
          writableWorkdir ? false,
          captureStdout ? false,
          expectFailure ? false,
          precompile ? false,
          extraDeps ? [ ],
        }:
        let
          targetBin = if precompile then compileCwasm name wasm else wasm;
          precompFlag = lib.optionalString precompile "--allow-precompiled";
          envFlags = lib.concatStringsSep " " (
            lib.mapAttrsToList (k: v: "--env ${lib.escapeShellArg "${k}=${v}"}") env
          );
          dirFlags =
            (lib.optionalString (src != null) "-S \"cwd=$PWD\" --dir=.")
            + lib.optionalString (dirs != [ ]) (
              " " + lib.concatMapStringsSep " " (d: "--dir=${lib.escapeShellArg (toString d)}") dirs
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
          invoc = "${wasmtimeBin} run ${precompFlag} -S p3=y ${httpFlag} ${netFlag} ${wasmFlags} ${dirFlags} ${envFlags} ${targetBin} ${lib.escapeShellArgs args} ${redirect}";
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
    mkRowaPath
    mkToolchain
    ;
}
