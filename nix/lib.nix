# nix/lib.nix — Nix-native build and packaging combinators for Rowa ("Nix as Cargo")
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

  # Assemble a single self-contained directory of named Rowa packages for `ROWA_PATH`.
  # Copies (rather than absolute `/nix/store` symlinks, which WASI `cap-std` `openAt` rejects) and
  # automatically mounts `<dep>/src` when a package uses the standard `src/mod.rowa` repository layout.
  mkRowaPath =
    deps:
    pkgs.runCommand "rowa-path" { } (
      ''
        mkdir -p "$out"
      ''
      + lib.concatStringsSep "\n" (
        lib.mapAttrsToList (
          name: dep:
          let
            d = lib.escapeShellArg (toString dep);
            n = lib.escapeShellArg name;
          in
          ''
            if [ ! -e ${d}/mod.rowa ] && [ -e ${d}/src/mod.rowa ]; then
              cp -rL ${d}/src "$out"/${n}
            else
              cp -rL ${d} "$out"/${n}
            fi
          ''
        ) deps
      )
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
    rec {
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

      # Lower a `.rowa` entrypoint to canonical Core IR JSON (`rowac dump-core`).
      dumpCore =
        {
          name,
          src,
          entry,
          deps ? { },
        }:
        pkgs.runCommand "${name}.core.json" { } ''
          cd ${src}
          ${runCompilerWithDeps deps "dump-core ${lib.escapeShellArg entry} -o \"$out\""} >/dev/null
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

      # Compile a `.rowa` entrypoint or zero-arg `pub fn` harness into a runnable WASI 0.3 CLI component.
      buildRun =
        {
          name,
          src,
          entry,
          fn ? null,
          deps ? { },
        }:
        let
          fnArg = lib.optionalString (fn != null) "--fn ${lib.escapeShellArg fn}";
        in
        pkgs.runCommand "${name}.wasm" { } ''
          cd ${src}
          ${runCompilerWithDeps deps "compile-run ${lib.escapeShellArg entry} -o \"$out\" ${fnArg}"}
          ${wasmToolsBin} validate --features all "$out"
        '';

      # Package a WASI 0.3 CLI component (`wasi:cli/command@0.3.0`) as a precompiled `.cwasm` executable
      # derivation (`$out/bin/${name}`) with explicit least-privilege WASI capabilities (default-deny).
      buildCliApp =
        {
          name,
          src ? null,
          entry ? null,
          wasm ? null,
          deps ? { },
          dirs ? [ ],
          env ? { },
          inheritCwd ? false,
          inheritEnv ? false,
          http ? false,
          network ? false,
          extraWasmtimeFlags ? [ ],
        }:
        let
          compWasm =
            if wasm != null then
              wasm
            else
              build {
                inherit
                  name
                  src
                  entry
                  deps
                  ;
              };
          cwasm = compileCwasm name compWasm;
          staticFlags =
            [
              "--allow-precompiled"
              "-C"
              "cache=n"
              "-S"
              "p3=y"
              "-W"
              wasmOpt
            ]
            ++ lib.optionals http [
              "-S"
              "http=y"
            ]
            ++ lib.optionals network [
              "-S"
              "inherit-network=y"
              "-S"
              "allow-ip-name-lookup=y"
            ]
            ++ lib.optionals inheritEnv [
              "-S"
              "inherit-env=y"
            ]
            ++ lib.concatMap (d: [
              "--dir"
              (toString d)
            ]) dirs
            ++ lib.concatLists (
              lib.mapAttrsToList (k: v: [
                "--env"
                "${k}=${toString v}"
              ]) env
            )
            ++ extraWasmtimeFlags;
        in
        pkgs.writeShellApplication {
          inherit name;
          runtimeInputs = [ pkgs.wasmtime ];
          text = ''
            FLAGS=(${lib.escapeShellArgs staticFlags})
            ${lib.optionalString inheritCwd ''FLAGS+=(-S "cwd=$PWD" --dir=.)''}
            exec wasmtime run "''${FLAGS[@]}" "${cwasm}" "$@"
          '';
        };

      # Package a WASI 0.3 HTTP service component (`wasi:http/service@0.3.0` or composed middleware chain)
      # as a precompiled `.cwasm` server executable (`$out/bin/${name}`) suitable for `nix run` or systemd.
      buildHttpService =
        {
          name,
          src ? null,
          entry ? null,
          wasm ? null,
          deps ? { },
          addr ? "127.0.0.1:8080",
          dirs ? [ ],
          env ? { },
          cli ? true,
          inheritEnv ? false,
          httpClient ? false,
          network ? false,
          extraWasmtimeFlags ? [ ],
        }:
        let
          compWasm =
            if wasm != null then
              wasm
            else
              build {
                inherit
                  name
                  src
                  entry
                  deps
                  ;
              };
          cwasm = compileCwasm name compWasm;
          staticFlags =
            [
              "--allow-precompiled"
              "-C"
              "cache=n"
              "-S"
              "p3=y"
              "-W"
              wasmOpt
            ]
            ++ lib.optionals cli [
              "-S"
              "cli=y"
            ]
            ++ lib.optionals httpClient [
              "-S"
              "http=y"
            ]
            ++ lib.optionals network [
              "-S"
              "inherit-network=y"
              "-S"
              "allow-ip-name-lookup=y"
            ]
            ++ lib.optionals inheritEnv [
              "-S"
              "inherit-env=y"
            ]
            ++ lib.concatMap (d: [
              "--dir"
              (toString d)
            ]) dirs
            ++ lib.concatLists (
              lib.mapAttrsToList (k: v: [
                "--env"
                "${k}=${toString v}"
              ]) env
            )
            ++ extraWasmtimeFlags;
        in
        pkgs.writeShellApplication {
          inherit name;
          runtimeInputs = [ pkgs.wasmtime ];
          text = ''
            LISTEN_ADDR="''${ROWA_LISTEN_ADDR:-${addr}}"
            EXTRA_ARGS=()
            while [[ $# -gt 0 ]]; do
              case "$1" in
                --addr)
                  LISTEN_ADDR="''${2:?missing address after --addr}"
                  shift 2
                  ;;
                *)
                  EXTRA_ARGS+=("$1")
                  shift
                  ;;
              esac
            done
            exec wasmtime serve ${lib.escapeShellArgs staticFlags} --addr "$LISTEN_ADDR" "''${EXTRA_ARGS[@]}" "${cwasm}"
          '';
        };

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
    mkRowaPath
    mkToolchain
    ;
}
