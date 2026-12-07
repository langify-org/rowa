{
  description = "rowa — A WIT-native row-polymorphic WasmGC & WASI 0.3 Component language";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs =
    { nixpkgs, ... }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = nixpkgs.lib.genAttrs systems;
    in
    {
      devShells = forAllSystems (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in
        {
          default = pkgs.mkShell {
            WASM_TIME_SRC = "${pkgs.wasmtime.src}";
            packages = [
              pkgs.lean4
              pkgs.nodejs_26
              pkgs.wasmtime
              pkgs.wasm-tools
              pkgs.wkg
            ];
          };
        }
      );
    };
}
