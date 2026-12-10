{
  description = "Rowa WASI 0.3 CLI application";

  inputs = {
    rowa.url = "github:langify-org/rowa";
    nixpkgs.follows = "rowa/nixpkgs";
  };

  outputs =
    { rowa, nixpkgs, ... }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems f;
    in
    {
      packages = forAllSystems (
        system:
        let
          rowaLib = rowa.lib.${system};
          src = ./.;
          deps = { };
        in
        {
          default = rowaLib.buildCliApp {
            name = "app";
            inherit src deps;
            entry = "src/main.rowa";
          };
          wasm = rowaLib.build {
            name = "app";
            inherit src deps;
            entry = "src/main.rowa";
          };
        }
      );

      checks = forAllSystems (
        system:
        let
          rowaLib = rowa.lib.${system};
          src = ./.;
          deps = { };
          unitWasm = rowaLib.buildTestSuite {
            name = "unit-suite";
            inherit src deps;
          };
        in
        {
          fmt = rowaLib.checkFmt { inherit src; };
          unit = rowaLib.runComponent {
            name = "check-unit";
            wasm = unitWasm;
          };
        }
      );

      devShells = forAllSystems (
        system: {
          default = rowa.lib.${system}.mkDevShell { };
        }
      );
    };
}
