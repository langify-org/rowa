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
          mkRowac = import ./nix/rowac.nix { inherit pkgs lib rowaLib; };
          mkRowa = import ./nix/rowa.nix { inherit pkgs rowaLib; };

          rowacDev = mkRowac {
            defaultWasm = ./bootstrap/rowac.wasm;
            defaultStd = sources.stdOnlySrc;
            allowWorktreeOverride = true;
          };
          rowaDev = mkRowa { rowac = rowacDev; };

          rowacExt = mkRowac {
            defaultWasm = ./bootstrap/rowac.wasm;
            defaultStd = sources.stdOnlySrc;
            allowWorktreeOverride = false;
          };
          rowaExt = mkRowa { rowac = rowacExt; };

          seedTc = rowaLib.mkToolchain {
            compilerWasm = ./bootstrap/rowac.wasm;
            stdDir = sources.stdOnlySrc;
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
                  rowaExt
                  rowacExt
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

          checks = import ./nix/checks.nix {
            inherit
              pkgs
              lib
              sources
              rowaLib
              seedTc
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
            inherit (rowaLib) compileCwasm mkRowaPath mkToolchain;
            inherit mkDevShell;
          };

          packages = {
            default = rowaExt;
            rowa = rowaExt;
            rowac = rowacExt;
            inherit (stagesPkg) stages;
          };

          inherit checks;

          apps = {
            default = {
              type = "app";
              program = lib.getExe rowaExt;
              meta.description = "Rowa developer workflow CLI (WASI 0.3 runner, test runner, HTTP server & compiler driver)";
            };
            rowa = {
              type = "app";
              program = lib.getExe rowaExt;
              meta.description = "Rowa developer workflow CLI (run, test, serve, check, build, compose, fmt, lsp)";
            };
            rowac = {
              type = "app";
              program = lib.getExe rowacExt;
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
              meta.description = "Synchronize std/wasi/wit/*.wit from the Nix-pinned Wasmtime P3 WIT definitions";
            };
          };

          devShells.default = pkgs.mkShell {
            packages = [
              rowaDev
              rowacDev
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
          description = "Rowa WASI 0.3 CLI application and unit test suite";
        };
        http-service = {
          path = ./templates/http-service;
          description = "Rowa WASI 0.3 HTTP service component and unit test suite";
        };
      };
    };
}
