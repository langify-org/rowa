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
      verifyFlags =
        {
          trials,
          seed,
          std,
        }:
        lib.optionalString (std != null) "--std ${lib.escapeShellArg std} "
        + lib.optionalString (trials != null) "-t ${toString trials} "
        + lib.optionalString (seed != null) "-s ${toString seed} ";
      self = {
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
          std ? null,
        }:
        pkgs.runCommand "${name}.core.json" { } ''
          cd ${src}
          ${runCompilerWithDeps deps "dump-core ${lib.optionalString (std != null) "--std ${lib.escapeShellArg std} "}${lib.escapeShellArgs entries} -o \"$out\""} >/dev/null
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

      # Synthesize, compile and run the `*.spec.rowa` observational-refinement suite (`rowac verify`).
      # The verification component is validated by `wasm-tools` and executed with zero ambient authority
      # (no preopened dirs, no network, no env): every spec/impl pair is compiled into the binary itself.
      verify =
        {
          name,
          src,
          targets ? [ "." ],
          deps ? { },
          trials ? null,
          seed ? null,
          std ? null,
        }:
        let
          wasm = pkgs.runCommand "${name}.wasm" { } ''
            cd ${src}
            ${runCompilerWithDeps deps "verify ${verifyFlags { inherit trials seed std; }}${lib.escapeShellArgs targets} -o \"$out\""} >/dev/null
            ${wasmToolsBin} validate --features all "$out"
          '';
        in
        self.runComponent {
          inherit name wasm;
          captureStdout = true;
        };

      # Emit the pure (zero-WASI) verification core module `$out/<module>.rowa` (exporting
      # `verifyAllSpecs() -> String / {}`) plus its renamed spec copies, importing the contracts by absolute
      # `${src}/...` paths, so the suite itself can be certified (`rowa-certify --max-gap 0`) and conformed.
      verifyCoreSource =
        {
          name,
          src,
          module ? "verify_core",
          targets ? [ "." ],
          deps ? { },
          trials ? null,
          seed ? null,
          std ? null,
        }:
        pkgs.runCommand name { } ''
          mkdir -p "$out"
          cd ${src}
          ${runCompilerWithDeps deps "verify --core-source ${verifyFlags { inherit trials seed std; }}${lib.escapeShellArgs targets} -o \"$out/${module}.rowa\""} >/dev/null
        '';

    };
    in
    self;

  # Certify one or more `.rowa` entrypoints with the Lean 4 `rowa-certify` kernel (`C(gap) = 0`).
  mkCertify =
    {
      tc,
      proofPkg,
    }:
    {
      name ? "rowa-check-certify",
      src,
      entry ? "",
      entries ? [ entry ],
      deps ? { },
    }:
    let
      coreJson = tc.dumpCore {
        inherit
          name
          src
          entry
          entries
          deps
          ;
      };
    in
    pkgs.runCommand name { } ''
      ${proofPkg}/bin/rowa-certify check --max-gap 0 ${coreJson} > "$out"
    '';
in
{
  inherit
    wasmOpt
    wasmFlags
    coreFlags
    compileCwasm
    mkRowaPath
    mkToolchain
    mkCertify
    ;
}
