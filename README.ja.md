# rowa

> English: [`README.md`](./README.md) | 基底思想: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md) | 言語思想: [`docs/language/model.ja.md`](./docs/language/model.ja.md) | 標準ライブラリ思想: [`docs/stdlib.ja.md`](./docs/stdlib.ja.md) | 検証と信頼境界: [`docs/verification.ja.md`](./docs/verification.ja.md) | 文書思想: [`docs/documentation.ja.md`](./docs/documentation.ja.md) | 開発案内: [`CONTRIBUTING.ja.md`](./CONTRIBUTING.ja.md)

Scoped Row Polymorphism によってデータ構造と代数的エフェクトを統一し、Pure Core WebAssembly 3.0（`WasmGC` + `Exception Handling` + `Tail Calls`）および WebAssembly Component Model / WASI 0.3（`@0.3.0`）へ直接コンパイルするプログラミング言語。

## モデル

| 軸 | 構文 | Row / WIT 表現 | Wasm 3.0 / Component 表現 |
|---|---|---|---|
| **直積（`AND`）** | レコード `{ a, b }`、タプル `(a, b)`、名目 `type {...}` / `type (...)`、WIT `record` / `flags` | `{ a: Int, b: String \| r }` | 正規化 WasmGC `struct` + Canonical ABI |
| **直和（`OR`）** | 開放バリアント `#ok(x)`、名目 `type [...]`、WIT `variant` / `enum` / `result` | `[ #err(String) \| #ok(a) \| r ]` | WasmGC `sub (struct i32)` + `sub final` |
| **計算（`DO`）** | 代数的エフェクト、WIT `interface` / `resource` / `async func` / `stream` / `future` | `/ { Fail<String>, Async \| e }` | Tier 1 証拠構造体 / Tier 2 `try_table` / Tier 3 選択的 CPS + `waitable-set` |

## 使い方

```bash
# 新規プロジェクト作成 (CLI / WASI 0.3 HTTP サービス)
nix flake init -t github:langify-org/rowa
nix flake init -t github:langify-org/rowa#http-service

nix develop

# 開発ワークフロー CLI (rowa: Wasmtime 上での実行・テスト・HTTP サーブ)
rowa run examples/showcase.rowa
rowa test tests/unit
rowa serve examples/http_service/server.rowa --addr 127.0.0.1:8080

# 純コンパイラ・リンカ・AST ツール (rowac: ユーザー Wasm を実行しない)
rowac check examples/showcase.rowa
rowac build examples/showcase.rowa -o build/showcase.wasm
rowac build examples/http_service/middleware.rowa -o build/http_middleware.wasm
rowac build examples/http_service/server.rowa -o build/http_service.wasm
rowac compose build/http_middleware.wasm build/http_service.wasm -o build/http_app.wasm
rowac fmt --check
rowac lsp
```

## Flake 連携

外部リポジトリの `flake.nix` から `rowa.lib.${system}`（`buildCliApp`・`buildHttpService`・`build`・`compose`・`buildTestSuite`・`mkDevShell`）を直接利用できる。`deps` に渡した外部パッケージは Nix によって `ROWA_PATH` 上へ束ねられ、独自マニフェスト無しでビルド・`rowa`・`rowac lsp` に共有される。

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

## ライセンス

[`LICENSE-MIT`](./LICENSE-MIT) または [`LICENSE-APACHE`](./LICENSE-APACHE) のデュアルライセンス（`MIT OR Apache-2.0`）。同梱 WASI 0.3 `.wit` 定義の帰属は [`NOTICE`](./NOTICE) を参照。
