# rowa

> English: [`README.md`](./README.md) | 基底思想: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md) | 言語思想: [`docs/language.ja.md`](./docs/language.ja.md) | 文書思想: [`docs/documentation.ja.md`](./docs/documentation.ja.md) | 開発案内: [`AGENTS.md`](./AGENTS.md)

Scoped Row Polymorphism によってデータ構造と代数的エフェクトを統一し、Pure Core WebAssembly 3.0（`WasmGC` + `Exception Handling` + `Tail Calls`）および WebAssembly Component Model / WASI 0.3（`@0.3.0`）へ直接コンパイルするセルフホスト言語。

## モデル

| 軸 | 構文 | Row / WIT 表現 | Wasm 3.0 / Component 表現 |
|---|---|---|---|
| **直積（`AND`）** | レコード `{ a, b }`、タプル `(a, b)`、WIT `record` / `flags` | `{ a: Int, b: String \| r }` | 正規化 WasmGC `struct` + Canonical ABI |
| **直和（`OR`）** | 開放バリアント `Ok(x)`、名目 `enum`、WIT `variant` / `enum` / `result` | `[ Err(String) \| Ok(a) \| r ]` | WasmGC `sub (struct i32)` + `sub final` |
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
├── docs/                         # 領域別の設計思想 (language, documentation)
├── proof/                        # Lean 4 機械検証証明 + Core IR 検証器 (`0 sorry` — 5 層意味論 DAG `Row -> Syntax -> Step -> Typing -> Soundness` と `rowa-certify` CLI `Bridge -> {Check, Eval} -> Certify`：`rowac` 自身の Core IR Translation Validation と Freer モナド参照評価器による Differential Conformance)
├── bootstrap/                    # WASI 0.3 コンパイラシード (`rowac.wasm`, `SEED_SHA256`) と純 Rowa 判定・昇格器 (`seed.rowa`, `sha256.rowa`)
├── src/                          # セルフホストコンパイラ・リンカ・ツール群 (23 モジュール, Layer 0 -> Layer 7 単方向 DAG)
│   ├── diag.rowa                 # Layer 0: Span, Diag エフェクト, デマングラ
│   ├── frontend/                 # Layer 1: 表面 AST・字句走査プリミティブ・構文解析
│   │   ├── syntax.rowa
│   │   └── parser.rowa
│   ├── infer/                    # Layer 2: 行多相 型・エフェクト推論と健全性検査
│   │   ├── types.rowa            #   型・行表現, O(1) Union-Find 単一化, 汎用 AST 写像
│   │   ├── exhaustiveness.rowa   #   パターン推論, Maranget 網羅性検査
│   │   ├── spawn_check.rowa      #   2 層エフェクトフロー解析, 1-shot `spawn` 線形性検査
│   │   └── engine.rowa           #   式・トレイト・操作多相ハンドラ剛直検査・Rank-2 リージョン・SCC 推論エンジン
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
│   │   ├── inline.rowa           #   汎用即時ラムダ β インライン化, 既知 `match` 簡約, 自己末尾再帰ループ変換
│   │   ├── wasi.rowa             #   WASI 0.3 `waitable-set` スケジューラ, 対称多相 `Stream<a>`, Canonical ABI lift/lower
│   │   └── emit.rowa             #   Core Wasm 3.0 式エミッタ, トップレベルコンパイルドライバ
│   ├── tools/                    # Layer 6: 開発ツール
│   │   ├── fmt.rowa              #   コメント保持・冪等フォーマッタ (`rowac fmt`)
│   │   └── lsp.rowa              #   LSP 3.17 サーバ (`rowac lsp`)
│   └── cli.rowa                  # Layer 7: `world "wasi:cli/command@0.3.0"` エントリポイント
├── std/                          # 自己完結した標準ライブラリ (6 層単方向 DAG; 公開入口: "std", "std/encoding/json", "std/wasi", "std/wasi/http", "std/wasi/mock"; 生組み込み関数は `std/` 内に限定しコアスコープは 5 つの Rank-2 プリミティブ `runSt`/`refNew`/`refGet`/`refSet`/`asyncScope` のみ)
│   ├── mod.rowa                  #   "std" 再エクスポート入口
│   ├── trait/                    #   Layer 1: 純粋契約 (`cmp.rowa`, `hash.rowa`, `fmt.rowa`: `==`/`!=`・`<`/`<=`/`>`/`>=` を解決する `Eq`・`Ord` [プリミティブ比較は単一 Wasm 命令], `Hash`, `Display`, `Debug`；閉じたレコード・タプル・空を含む構造的バリアントへの `Eq`/`Ord`/`Hash`/`Debug` 自動構造導出)
│   ├── prim/                     #   Layer 2: 1 型 1 ファイル実装 (`unit.rowa`, `bool.rowa`, `int.rowa`, `float.rowa`, `char.rowa`)
│   ├── control/                  #   Layer 3: 制御と余帰納反復 (`fail.rowa`, `option.rowa`, `result.rowa`, `loop.rowa`)
│   ├── collections/              #   Layer 4: メソッド中心コレクション (`array.rowa`, `bytes.rowa`, `string.rowa`, 統一 `map.rowa`, `set.rowa`)
│   ├── encoding/                 #   Layer 5: データ形式 (`json.rowa` — "std/encoding/json")
│   └── wasi/                     #   Layer 6: WASI 0.3 (`mod.rowa` — "std/wasi", `async.rowa`, `cli.rowa`, `clocks.rowa` [単調・システム時計, 非同期 `sleepMs`/`sleepNs`], `fs.rowa`, `http.rowa` — "std/wasi/http", `random.rowa` [CSPRNG `randomBytes`/`randomU64`], `mock.rowa` — "std/wasi/mock" [仮想時計・決定論的 PRNG・仮想 CLI/Stdio・インメモリ FS・モック HTTP とカオス障害注入], `wit/*.wit` [同梱 WASI 0.3 WIT 定義])
├── examples/                     # ショーケース, 代数的エフェクト応用・モデル検査パターン, WASI 0.3 HTTP サービス + ミドルウェア, Web アプリ例
└── tests/                        # 100% Pure Rowa 検証スイート (`nix/checks.nix` が並列実行)
    ├── unit/                     #   言語・標準ライブラリ・`std/wasi/mock` 単体テスト (`rowac test`)
    ├── compiler/                 #   否定健全性テスト 51 本・モジュール境界・フォーマッタのインメモリエフェクトモック検証
    └── e2e/                      #   WASI 0.3 実機 CLI・並行ファイバ・コンポーネント合成仮想化・ライブ HTTP クライアント・LSP stdio 検証
```
