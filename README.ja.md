# rowa

> English: [`README.md`](./README.md) | 基底思想: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md) | 言語思想: [`docs/language/model.ja.md`](./docs/language/model.ja.md) | 標準ライブラリ思想: [`docs/stdlib.ja.md`](./docs/stdlib.ja.md) | 検証と信頼境界: [`docs/verification.ja.md`](./docs/verification.ja.md) | 文書思想: [`docs/documentation.ja.md`](./docs/documentation.ja.md) | 開発案内: [`AGENTS.md`](./AGENTS.md)

Scoped Row Polymorphism によってデータ構造と代数的エフェクトを統一し、Pure Core WebAssembly 3.0（`WasmGC` + `Exception Handling` + `Tail Calls`）および WebAssembly Component Model / WASI 0.3（`@0.3.0`）へ直接コンパイルするプログラミング言語。

## モデル

| 軸 | 構文 | Row / WIT 表現 | Wasm 3.0 / Component 表現 |
|---|---|---|---|
| **直積（`AND`）** | レコード `{ a, b }`、タプル `(a, b)`、名目 `type {...}` / `type (...)`、WIT `record` / `flags` | `{ a: Int, b: String \| r }` | 正規化 WasmGC `struct` + Canonical ABI |
| **直和（`OR`）** | 開放バリアント `#ok(x)`、名目 `type [...]`、WIT `variant` / `enum` / `result` | `[ #err(String) \| #ok(a) \| r ]` | WasmGC `sub (struct i32)` + `sub final` |
| **計算（`DO`）** | 代数的エフェクト、WIT `interface` / `resource` / `async func` / `stream` / `future` | `/ { Fail<String>, Async \| e }` | Tier 1 証拠構造体 / Tier 2 `try_table` / Tier 3 選択的 CPS + `waitable-set` |

## 使い方

```bash
nix develop

# 型検査・ビルド・実行
rowac check examples/showcase.rowa
rowac build examples/showcase.rowa -o build/showcase.wasm
rowac run examples/showcase.rowa
rowac run tests/e2e/wasi_p3_cli.rowa alpha /tmp/p3_demo.txt

# WASI 0.3 コンポーネントのビルドと Pure Rowa 合成
rowac build examples/http_service/middleware.rowa -o build/http_middleware.wasm
rowac build examples/http_service/server.rowa -o build/http_service.wasm
rowac compose build/http_middleware.wasm build/http_service.wasm -o build/http_app.wasm

# 整形・単体テスト・Core IR 出力・LSP
rowac fmt --check
rowac test tests/unit
rowac dump-core examples/showcase.rowa -o build/showcase.core.json
rowac lsp

# 自己ホストシード昇格・並列全検証 (seed / proof / certify / conformance / wit / fmt / unit / compiler / wasi / http / lsp)
nix run .#promote
nix flake check
```

## 構造

```text
.
├── flake.nix                     # `lib` (Nix ビルド系), `packages` (`rowac`), `apps` (`promote`, `sync-wit`), 並列 `checks.*`, `devShells` の入口
├── nix/                          # 宣言的ビルド系と検証 DAG (`lib.nix`, `sources.nix`, `rowac.nix`, `stages.nix`, `checks.nix`)
├── docs/                         # 領域別の設計思想と信頼境界 (language/{model,data,typing}, stdlib, verification, documentation)
├── proof/                        # Lean 4 機械証明・型固定 TCB マニフェスト (`Boundary.lean`)・ゼロトラスト Core IR 検証器 (`0 sorry`)
├── bootstrap/                    # WASI 0.3 コンパイラシード (`rowac.wasm`, `SEED_SHA256`) と純 Rowa 判定・昇格器 (`seed.rowa`)
├── src/                          # セルフホストコンパイラ・リンカ・ツール群 (27 モジュール, Layer 0 -> Layer 7 単方向 DAG)
│   ├── diag.rowa                 # Layer 0: Span, Diag エフェクト, デマングラ
│   ├── frontend/                 # Layer 1: 表面 AST・字句走査プリミティブ・構文解析
│   │   ├── syntax.rowa
│   │   └── parser.rowa
│   ├── infer/                    # Layer 2: 行多相 型・エフェクト推論と健全性検査
│   │   ├── types.rowa            #   型・行表現, O(1) Union-Find 単一化, 汎用 AST 写像
│   │   ├── exhaustiveness.rowa   #   パターン推論, Maranget 網羅性検査
│   │   ├── spawn_check.rowa      #   2 層エフェクトフロー解析, 1-shot `spawn` 線形性検査
│   │   ├── expr.rowa             #   式・呼び出し・Rank-2 リージョン・ハンドラ推論
│   │   └── engine.rowa           #   トレイト制約解決・剛直性検査・モジュール SCC 推論エンジン
│   ├── wit/                      # Layer 3: WIT フロントエンドとモジュール DAG ローダ
│   │   ├── idl.rowa              #   `.wit` パーサ, world 解決, エフェクト合成
│   │   └── loader.rowa           #   パス正規化 (`<dir>/mod.rowa`), `pub import` 衛生, 非巡回 DAG 読み込み
│   ├── core/                     # Layer 4: 正規最小 Core IR (`CoreExpr`, `PrimOp`) と Lean ブリッジ出力
│   │   ├── ir.rowa               #   型付きプリミティブ・正規化型/行キー・Core AST
│   │   └── lower.rowa            #   具象・構造導出トレイト脱糖, Leijen スラック除去, 決定論的 Core JSON 出力 (`dump-core`)
│   ├── codegen/                  # Layer 5: Low IR・CPS・最適化・WasmGC・WASI 0.3・Component 生成と合成
│   │   ├── ir.rowa               #   バックエンド限定 `LowExpr` (`LTailLoop`/`LJump`) と型付き `LowRtOp`
│   │   ├── wasm.rowa             #   Core WebAssembly 3.0 バイナリエンコーダ
│   │   ├── component.rowa        #   Component Model Canonical ABI エンコーダ
│   │   ├── compose.rowa          #   `rowac compose` コンポーネントバイナリリンカ
│   │   ├── cps.rowa              #   3-Tier 選択的 CPS + プロンプト変換
│   │   ├── layout.rowa           #   無損失 32-bit `Int` ボックス化・Persistent Append-Owning Slice WasmGC レイアウト
│   │   ├── inline.rowa           #   汎用即時ラムダ β インライン化, 末尾再開ハンドラ特殊化, 既知 `match` 簡約, 自己末尾再帰ループ変換
│   │   ├── runtime.rowa          #   WasmGC ファイバ, `$StreamQueue`/`$TaskCell` チャネル, `waitable-set` スケジューラ
│   │   ├── abi.rowa              #   Canonical ABI 直列化と遅延ホスト境界ブリッジ
│   │   ├── wasi.rowa             #   多相チャネル・WIT ホスト操作ディスパッチと到達可能性解析
│   │   ├── emit.rowa             #   Pure Core Wasm 3.0 式エミッタとモジュールビルダ
│   │   └── world.rowa            #   WASI 0.3 Component Model トップレベルビルダ
│   ├── tools/                    # Layer 6: 開発ツール
│   │   ├── fmt.rowa              #   コメント保持・冪等フォーマッタ (`rowac fmt`)
│   │   └── lsp.rowa              #   LSP 3.17 サーバ (`rowac lsp`)
│   └── cli.rowa                  # Layer 7: `world "wasi:cli/command@0.3.0"` エントリポイント
├── std/                          # 単一利用 48 Wasm 命令上の純 Rowa 標準ライブラリ (単方向 DAG + オンデマンド読み込み)
│   ├── mod.rowa                  #   "std" 再エクスポート入口
│   ├── trait/                    #   Layer 1: 基本トレイト契約 (`cmp.rowa`, `fmt.rowa` — `Eq`, `Ord`, `Display`, `Debug`)
│   ├── prim/                     #   Layer 2: プリミティブ実装 (`unit.rowa`, `bool.rowa`, `bytes.rowa`, `string.rowa`, `int.rowa`, `float.rowa`, `char.rowa`)
│   ├── control/                  #   Layer 3: 制御・リージョン状態・後始末 (`fail.rowa`, `option.rowa`, `result.rowa`, `loop.rowa`, `st.rowa`, `state.rowa`, `reader.rowa`)
│   ├── collections/              #   Layer 4: 永続コレクション (`array.rowa`, `bytes.rowa`, `string.rowa`, `deque.rowa`, `map.rowa`, `set.rowa`)
│   ├── encoding/                 #   Layer 5a: RFC データ形式 (`hex.rowa`, `base64.rowa`, `json.rowa`)
│   ├── crypto/                   #   Layer 5b: 純 Rowa ARX 暗号・ハッシュ (`subtle.rowa`, `sha256.rowa`, `hmac.rowa`, `hkdf.rowa`, `chacha20poly1305.rowa`)
│   └── wasi/                     #   Layer 6: WASI 0.3 薄い境界と純粋仮想化キット (`async`, `cli`, `clocks`, `fs`, `http`, `sockets`, `random`, `mock`, `wit/*.wit`)
├── examples/                     # ショーケース, 代数的エフェクト応用・モデル検査パターン, WASI 0.3 HTTP サービス + ミドルウェア, Web アプリ例
└── tests/                        # 100% Pure Rowa 検証スイート (`nix/checks.nix` が並列実行)
    ├── unit/                     #   言語・標準ライブラリ・`std/wasi/mock` 単体テスト (`rowac test`)
    ├── compiler/                 #   否定健全性・モジュール境界・フォーマッタのインメモリエフェクトモック検証
    └── e2e/                      #   WASI 0.3 実機 CLI・ソケット・並行ファイバ・コンポーネント合成・HTTP・LSP stdio 検証
```
