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

          rowacDev = mkRowac {
            defaultWasm = ./bootstrap/rowac.wasm;
            defaultStd = sources.stdOnlySrc;
            allowWorktreeOverride = true;
          };
          rowacSeed = mkRowac {
            defaultWasm = ./bootstrap/rowac.wasm;
            defaultStd = sources.stdOnlySrc;
            allowWorktreeOverride = false;
          };
          seedTc = rowaLib.mkToolchain {
            compilerWasm = ./bootstrap/rowac.wasm;
            stdDir = sources.stdOnlySrc;
          };

          stagesPkg = import ./nix/stages.nix {
            inherit
              pkgs
              sources
              rowaLib
              rowacSeed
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
          ];

          preCommitHook = pkgs.writeShellScript "rowa-pre-commit" "exec nix flake check";
        in
        {
          lib = seedTc // {
            inherit (rowaLib) compileCwasm mkToolchain;
          };

          packages = {
            default = rowacDev;
            rowac = rowacDev;
            inherit (stagesPkg) stages;
          };

          inherit checks;

          apps = {
            default = {
              type = "app";
              program = lib.getExe rowacDev;
              meta.description = "Self-hosted Rowa WASI 0.3 compiler, linker, formatter, test runner, and LSP server";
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
    };
}
