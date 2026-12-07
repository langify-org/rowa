# rowa

> English edition: [`README.md`](./README.md)

**rowa**（**Row** + **Wa**sm）は、レコード・バリアント・直接スタイルの代数的エフェクトを **スコープ付き行多相（Scoped Row Polymorphism）** のもとで統一し、JS ランタイム依存ゼロ・`async`/`await` による関数の色分けゼロで **Pure Core WebAssembly 3.0**（`WasmGC` + `Exception Handling` + `Tail Calls`）および **WebAssembly Component Model / WASI 0.3（`@0.3.0`）** コンポーネントへ直接コンパイルされるセルフホスト言語です。

- **設計思想（Philosophy）**: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)（English: [`PHILOSOPHY.md`](./PHILOSOPHY.md)）
- **開発プレイブック**: [`AGENTS.md`](./AGENTS.md)

## 行（Row）の三位一体（`AND` / `OR` / `DO`）

| 軸 | 言語構文 | 基底となる Row / WIT 対応 | Wasm 3.0 & Component 表現 |
|---|---|---|---|
| **直積（`AND`）** | 構造的レコード `{ name: "Alice", age: 20 }`、タプル `(a, b)`、WIT `record` / `flags` | `{ name: String, age: Int \| r }` | 正規化 WasmGC `struct` + Canonical ABI lift/lower |
| **直和（`OR`）** | 開放構造的バリアント `Ok(x)` / `Err(msg)`、名目 `enum`、WIT `variant` / `enum` / `result<t, e>` | `[ Err(String) \| Ok(a) \| r ]` | WasmGC `sub (struct i32)` + `sub final` コンストラクタ |
| **計算作用（`DO`）** | 代数的エフェクト `Fail<e>` / `Yield<a>`、WIT `interface` / `resource` / `async func` / `stream<t>` / `future<t>` | `/ { Fail<String>, Environment, Async \| e }` | Tier 1 WasmGC 証拠構造体、Tier 2 `try_table` 例外、Tier 3 選択的 CPS & WASI 0.3 `waitable-set` |

## クイックスタート

```bash
nix develop

# Wasmtime 上でネイティブに型検査・ビルド・実行（JS ランタイム一切不要）
./bin/rowac check examples/showcase.rowa
./bin/rowac build examples/showcase.rowa -o build/showcase.wasm
./bin/rowac run examples/showcase.rowa
./bin/rowac run tests/wasi_p3_cli.rowa alpha /tmp/p3_demo.txt

# WASI 0.3 HTTP ミドルウェア + サービスコンポーネントのビルドと Pure Rowa 合成
./bin/rowac build examples/http_service/middleware.rowa -o build/http_middleware.wasm
./bin/rowac build examples/http_service/server.rowa -o build/http_service.wasm
./bin/rowac compose build/http_middleware.wasm build/http_service.wasm -o build/http_app.wasm

# フォーマッタ・単体テストランナー・LSP 3.17 サーバ
./bin/rowac fmt --check
./bin/rowac test tests
./bin/rowac lsp

# 3 ステージ自己ホスト不動点（stage2 == stage3）・Lean 4 健全性証明・全 E2E スイートの検証
./bootstrap/bump_seed.sh
lake build Rowa.Soundness
./tests/run_tests.sh
```

## リポジトリ地図（Code as Specification）

Rowa は別紙の自然言語仕様書を持たず、単方向レイヤー構造のコンパイラ（`src/`）・標準ライブラリ（`std/`）・Lean 4 形式証明（`Rowa/`）そのものを生きた仕様書として扱います。各モジュールの先頭コメントに主要な不変条件と定理対応が記されています。

```text
src/                              # セルフホストコンパイラ・リンカ・フォーマッタ・LSP (Layer 0 -> Layer 6 DAG)
├── std.rowa                      # Layer 0: Span, Diag エフェクト & 基底マップ操作
├── frontend/                     # Layer 1: 表面 AST・共通字句解析プリミティブ・代数的エフェクトパーサ
│   ├── syntax.rowa
│   └── parser.rowa
├── infer/                        # Layer 2: スコープ付き行多相 型・エフェクトシステム
│   ├── types.rowa                #   Ty / Row / TExpr, O(1) Union-Find 単一化 & 汎用 AST 写像
│   ├── exhaustiveness.rowa       #   パターン型推論 & Maranget パターン行列網羅性検査
│   ├── spawn_check.rowa          #   2 層エフェクトフロー解析 & 静的 1-shot `spawn` ファイバ線形性検査
│   └── infer.rowa                #   式・トレイト・Rank-2 リージョン (`runSt`/`asyncScope`)・SCC 推論器
├── wit/                          # Layer 3: WIT フロントエンド & 非巡回モジュール/WIT DAG ローダ
│   ├── wit.rowa                  #   マルチパッケージ `.wit` パーサ・world 解決・Rowa エフェクト合成
│   └── loader.rowa               #   パス正規化・非公開シンボル衛生・非巡回モジュール DAG ローダ
├── codegen/                      # Layer 4: CPS・WasmGC・WASI 0.3・Component バイナリ生成エンジン
│   ├── wasm.rowa                 #   Pure Core WebAssembly 3.0 バイナリエンコーダ
│   ├── component.rowa            #   Component Model Canonical ABI & Section 6/7/10/11 エンコーダ
│   ├── compose.rowa              #   Pure Rowa `rowac compose` コンポーネントバイナリスキャナ & リンカ
│   ├── cps.rowa                  #   Leijen スラック行変数除去 & 3-Tier 選択的 CPS + プロンプト変換
│   ├── layout.rowa               #   Persistent Append-Owning Slice WasmGC レイアウト & 文字列ランタイム
│   ├── wasi.rowa                 #   WASI 0.3 `waitable-set` 非同期スケジューラ & Canonical ABI lift/lower
│   └── codegen.rowa              #   Core Wasm 3.0 式コンパイラ & トップレベルドライバ
├── tools/                        # Layer 5: 開発ツール群
│   ├── fmt.rowa                  #   コメント保持・冪等・AST 再パース検証付きフォーマッタ (`rowac fmt`)
│   └── lsp.rowa                  #   LSP 3.17 エンジン (診断・hover・定義ジャンプ・シンボル・型駆動補完)
└── cli.rowa                      # Layer 6: `world "wasi:cli/command@0.3.0"` ルートエントリポイント

std/                              # 公式標準ライブラリ (100% Pure Rowa)
├── traits.rowa, cmp.rowa         # 基本トレイト (`Eq`, `Ord`, `Show`) & 比較ヘルパ
├── option.rowa, result.rowa      # `Opt<a>`, `Result<a, e>`, `Fail<e>` & `tryOpt` / `tryResult`
├── array.rowa, string.rowa, bytes.rowa
├── map.rowa, set.rowa            # 決定論的 O(log N) 永続 AVL 木 `Map<k, v>` & `Set<k>`
├── json.rowa                     # RFC 8259 JSON パーサ・シリアライザ・クエリ API
├── async.rowa                    # 構造化並行 (`AsyncScope<h>`, `Task<h, a>`, `parMap`, `race`, ...)
├── wasi.rowa                     # WASI 0.3 (`@0.3.0`) CLI・環境変数・ストリーム・ファイル I/O ラッパー
└── http.rowa                     # WASI 0.3 HTTP サーバ・`Client.send`・ゼロコピーストリーミングミドルウェア

Rowa/
└── Soundness.lean                # `0 sorry` Lean 4 形式証明 (型保存・進行・純粋エフェクト安全性・
                                  # Rank-2 `asyncScope` 非漏洩・静的 `SpawnSafe` ファイバ線形性)
```
