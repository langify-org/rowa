{
  description = "rowa — A WIT-native row-polymorphic WasmGC & WASI 0.3 Component language";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs =
    { nixpkgs, ... }:
    let
      lib = nixpkgs.lib;
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = f: lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});

      sources = import ./nix/sources.nix { inherit lib; };

      perSystem =
        pkgs:
        let
          rowaLib = import ./nix/lib.nix { inherit pkgs lib; };
          mkRowac = import ./nix/rowac.nix { inherit pkgs rowaLib; };
          mkRowa = import ./nix/rowa.nix { inherit pkgs rowaLib; };

          seedTc = rowaLib.mkToolchain {
            compilerWasm = ./bootstrap/rowac.wasm;
            stdDir = sources.stdOnlySrc;
          };

          rowac = mkRowac {
            inherit (seedTc) compilerCwasm;
            defaultStd = sources.stdOnlySrc;
          };
          rowaWasm = seedTc.build {
            name = "rowa";
            src = sources.rowaCliSrc;
            entry = "packages/rowa/main.rowa";
            deps = {
              rowac = sources.rowacPkgSrc;
            };
          };
          rowa = mkRowa {
            cliCwasm = rowaLib.compileCwasm "rowa" rowaWasm;
            defaultStd = sources.stdOnlySrc;
          };

          mkDevShell =
            {
              deps ? { },
              packages ? [ ],
              shellHook ? "",
            }:
            pkgs.mkShell (
              {
                packages = [
                  rowa
                  rowac
                  pkgs.wasmtime
                  pkgs.wasm-tools
                ] ++ packages;
                ROWA_STD_DIR = sources.stdOnlySrc;
                inherit shellHook;
              }
              // lib.optionalAttrs (deps != { }) {
                ROWA_PATH = rowaLib.mkRowaPath deps;
              }
            );

          stagesPkg = import ./nix/stages.nix {
            inherit
              pkgs
              sources
              rowaLib
              ;
          };

          stage2RowaWasm = stagesPkg.stage2Tc.build {
            name = "rowa-stage2";
            src = sources.rowaCliSrc;
            entry = "packages/rowa/main.rowa";
            deps = {
              rowac = sources.rowacPkgSrc;
            };
          };
          stage2Rowa = mkRowa {
            cliCwasm = rowaLib.compileCwasm "rowa-stage2" stage2RowaWasm;
            defaultStd = sources.stdOnlySrc;
          };

          checks = import ./nix/checks.nix {
            inherit
              pkgs
              lib
              sources
              rowaLib
              seedTc
              stage2Rowa
              ;
            inherit (stagesPkg) stage2Tc stages;
          };

          promoteApp = stagesPkg.mkPromote [
            checks.proof
            checks.certify
            checks.conformance
            checks.wit
            checks.fmt
            checks.unit
            checks.compiler
            checks.wasi
            checks.http
            checks.lsp
            checks.downstream
          ];

          preCommitHook = pkgs.writeShellScript "rowa-pre-commit" "exec nix flake check";
        in
        {
          lib = seedTc // {
            inherit (rowaLib)
              wasmOpt
              wasmFlags
              coreFlags
              compileCwasm
              mkRowaPath
              mkToolchain
              ;
            inherit mkDevShell;
          };

          packages = {
            default = rowa;
            inherit rowa rowac;
            inherit (stagesPkg) stages;
          };

          inherit checks;

          apps = {
            default = {
              type = "app";
              program = lib.getExe rowa;
              meta.description = "Rowa developer workflow CLI (effect-sandboxed WASI 0.3 runner: run, test, serve)";
            };
            rowa = {
              type = "app";
              program = lib.getExe rowa;
              meta.description = "Rowa developer workflow CLI (effect-sandboxed WASI 0.3 runner: run, test, serve)";
            };
            rowac = {
              type = "app";
              program = lib.getExe rowac;
              meta.description = "Pure Rowa WASI 0.3 compiler, component linker, formatter, and LSP server";
            };
            promote = {
              type = "app";
              program = lib.getExe promoteApp;
              meta.description = "Verify stage2 across all parallel checks and promote it to bootstrap/rowac.wasm";
            };
            sync-wit = {
              type = "app";
              program = lib.getExe stagesPkg.syncWit;
              meta.description = "Synchronize packages/std/wasi/wit/*.wit from the Nix-pinned Wasmtime P3 WIT definitions";
            };
          };

          devShells.default = pkgs.mkShell {
            packages = [
              rowa
              rowac
              pkgs.lean4
              pkgs.wasmtime
              pkgs.wasm-tools
            ];
            shellHook = "test -d .git/hooks && ln -sfn ${preCommitHook} .git/hooks/pre-commit || true";
          };
        };
    in
    {
      lib = forAllSystems (pkgs: (perSystem pkgs).lib);
      packages = forAllSystems (pkgs: (perSystem pkgs).packages);
      checks = forAllSystems (pkgs: (perSystem pkgs).checks);
      apps = forAllSystems (pkgs: (perSystem pkgs).apps);
      devShells = forAllSystems (pkgs: (perSystem pkgs).devShells);

      overlays.default = final: _prev: {
        inherit ((perSystem final).packages) rowa rowac;
        rowaLib = (perSystem final).lib;
      };

      templates = {
        default = {
          path = ./templates/default;
          description = "Rowa WASI 0.3 CLI component and unit test suite";
        };
        http-service = {
          path = ./templates/http-service;
          description = "Rowa WASI 0.3 HTTP service component and unit test suite";
        };
      };
    };
}
