{
  description = "Rowa WASI 0.3 HTTP service";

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
          default = rowaLib.buildHttpService {
            name = "service";
            inherit src deps;
            entry = "src/server.rowa";
            addr = "127.0.0.1:8080";
          };
          wasm = rowaLib.build {
            name = "service";
            inherit src deps;
            entry = "src/server.rowa";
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
