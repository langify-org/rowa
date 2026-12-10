# rowa

> 日本語: [`README.ja.md`](./README.ja.md) | Philosophy: [`PHILOSOPHY.md`](./PHILOSOPHY.md) | Language: [`docs/language/model.md`](./docs/language/model.md) | Stdlib: [`docs/stdlib.md`](./docs/stdlib.md) | Verification: [`docs/verification.md`](./docs/verification.md) | Docs: [`docs/documentation.md`](./docs/documentation.md) | Contributing: [`CONTRIBUTING.md`](./CONTRIBUTING.md)

Programming language unifying data structures and direct-style algebraic effects under Scoped Row Polymorphism, compiling directly to Pure Core WebAssembly 3.0 (`WasmGC` + `Exception Handling` + `Tail Calls`) and WebAssembly Component Model / WASI 0.3 (`@0.3.0`) components.

## Model

| Axis | Construct | Row / WIT Form | Wasm 3.0 / Component Form |
|---|---|---|---|
| **Product (`AND`)** | Records `{ a, b }`, tuples `(a, b)`, nominal `type {...}` / `type (...)`, WIT `record` / `flags` | `{ a: Int, b: String \| r }` | Canonical WasmGC `struct` + Canonical ABI |
| **Sum (`OR`)** | Open variants `#ok(x)`, nominal `type [...]`, WIT `variant` / `enum` / `result` | `[ #err(String) \| #ok(a) \| r ]` | WasmGC `sub (struct i32)` + `sub final` |
| **Computation (`DO`)** | Algebraic effects, WIT `interface` / `resource` / `async func` / `stream` / `future` | `/ { Fail<String>, Async \| e }` | Tier 1 evidence structs / Tier 2 `try_table` / Tier 3 selective CPS + `waitable-set` |

## Usage

```bash
# Initialize a new project (CLI or WASI 0.3 HTTP service)
nix flake init -t github:langify-org/rowa
nix flake init -t github:langify-org/rowa#http-service

nix develop

# Developer workflow CLI (rowa: run, test & serve components on Wasmtime)
rowa run examples/showcase.rowa
rowa test tests/unit
rowa serve examples/http_service/server.rowa --addr 127.0.0.1:8080

# Pure compiler, linker & AST tooling (rowac: executes zero user Wasm)
rowac check examples/showcase.rowa
rowac build examples/showcase.rowa -o build/showcase.wasm
rowac build examples/http_service/middleware.rowa -o build/http_middleware.wasm
rowac build examples/http_service/server.rowa -o build/http_service.wasm
rowac compose build/http_middleware.wasm build/http_service.wasm -o build/http_app.wasm
rowac fmt --check
rowac lsp
```

## Flake Integration

Downstream repositories consume `rowa.lib.${system}` (`buildCliApp`, `buildHttpService`, `build`, `compose`, `buildTestSuite`, `mkDevShell`) directly from `flake.nix`. External packages in `deps` are assembled onto `ROWA_PATH` by Nix and shared across builds, `rowa`, and `rowac lsp` with zero custom manifest files.

```nix
{
  inputs.rowa.url = "github:langify-org/rowa";
  inputs.nixpkgs.follows = "rowa/nixpkgs";

  outputs = { rowa, nixpkgs, ... }:
    let
      system = "x86_64-linux";
      rowaLib = rowa.lib.${system};
      deps = { /* my-lib = inputs.my-lib; */ };
    in {
      packages.${system}.default = rowaLib.buildHttpService {
        name = "my-service";
        src = ./.;
        entry = "src/server.rowa";
        inherit deps;
        addr = "127.0.0.1:8080";
        dirs = [ ];
      };
      devShells.${system}.default = rowaLib.mkDevShell { inherit deps; };
    };
}
```

## License

Dual-licensed under [`LICENSE-MIT`](./LICENSE-MIT) or [`LICENSE-APACHE`](./LICENSE-APACHE) (`MIT OR Apache-2.0`). See [`NOTICE`](./NOTICE) for third-party attribution of vendored WASI 0.3 `.wit` definitions.
