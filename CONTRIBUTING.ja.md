# 開発案内

> English: [`CONTRIBUTING.md`](./CONTRIBUTING.md) | 概要と利用法: [`README.ja.md`](./README.ja.md) | 基底思想: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)

`langify-org/rowa` 自身の構造、開発の進め方、および自己ホスト検証手順（人間・AI エージェント共通正本、`AGENTS.md` と同一）。コマンドは `nix develop --command ...` 内で実行する。

## 構造

```text
.
├── flake.nix                     # `lib` (Nix ビルド・配布系), `packages` (`rowa`, `rowac`), `overlays`, `templates`, `apps`, 並列 `checks.*`
├── nix/                          # 宣言的ビルド系と検証 DAG (`lib.nix`, `sources.nix`, `rowac.nix`, `rowa.nix`, `stages.nix`, `checks.nix`)
├── templates/                    # `nix flake init -t` 用スタータ (`default` CLI, `http-service` WASI 0.3 HTTP)
├── docs/                         # 領域別の設計と信頼境界 (language/{model,data,typing}, stdlib, tooling, verification, documentation)
├── proof/                        # Lean 4 機械証明・型固定 TCB マニフェスト (`Boundary.lean`)・ゼロトラスト Core IR 検証器 (`0 sorry`)
├── bootstrap/                    # WASI 0.3 コンパイラシード (`rowac.wasm`, `SEED_SHA256`) と純 Rowa 判定・昇格器 (`seed.rowa`)
├── src/                          # セルフホストコンパイラ・リンカ・ツール群 (29 モジュール, Layer 0 -> Layer 7 単方向 DAG)
│   ├── diag.rowa                 # Layer 0: Span, Diag エフェクト, デマングラ
│   ├── frontend/                 # Layer 1: 表面 AST・字句走査プリミティブ・構文解析
│   │   ├── syntax.rowa
│   │   └── parser.rowa
│   ├── infer/                    # Layer 2: 行多相 型・エフェクト推論と健全性検査
│   │   ├── types.rowa            #   型・行表現, O(1) Union-Find 単一化, 汎用 AST 写像
│   │   ├── exhaustiveness.rowa   #   パターン推論, Maranget 網羅性検査
│   │   ├── spawn_check.rowa      #   2 層エフェクトフロー解析, 1-shot `spawn` 線形性検査
│   │   ├── resource_check.rowa   #   厳格線形 WIT `resource` 所有権・multi-shot 境界検査
│   │   ├── expr.rowa             #   式・呼び出し・Rank-2 リージョン・ハンドラ推論
│   │   └── engine.rowa           #   トレイト制約解決・剛直性検査・モジュール SCC 推論エンジン
│   ├── wit/                      # Layer 3: WIT フロントエンドとモジュール DAG ローダ
│   │   ├── idl.rowa              #   `.wit` パーサ, world 解決, エフェクト合成
│   │   └── loader.rowa           #   `ROWA_PATH` / パス正規化 (`<dir>/mod.rowa`), `pub import` 衛生, 非巡回 DAG 読み込み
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
│   │   ├── lsp.rowa              #   LSP 3.17 サーバ (`rowac lsp`)
│   │   └── runner.rowa           #   `HostExec` エフェクトと未処理 WIT import 最小権限プランナ (`rowa`)
│   └── cli.rowa                  # Layer 7: `world "wasi:cli/command@0.3.0"` エントリポイント (`rowac` / `rowa`)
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
    ├── unit/                     #   言語・標準ライブラリ・`std/wasi/mock` 単体テスト (`rowa test`)
    ├── compiler/                 #   否定健全性・`ROWA_PATH`・モジュール境界・フォーマッタのインメモリ検証
    └── e2e/                      #   WASI 0.3 実機 CLI・ソケット・並行ファイバ・コンポーネント合成・HTTP・LSP stdio 検証
```

## 参照先

関心事ごとに単一の正本を参照・更新し、文書間で仕様を重複記載しない。

- **基底思想**: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)（English: [`PHILOSOPHY.md`](./PHILOSOPHY.md)）
- **言語**: [`docs/language/model.ja.md`](./docs/language/model.ja.md)・[`data.ja.md`](./docs/language/data.ja.md)・[`typing.ja.md`](./docs/language/typing.ja.md)（English: [`model.md`](./docs/language/model.md)・[`data.md`](./docs/language/data.md)・[`typing.md`](./docs/language/typing.md)）
- **標準ライブラリ**: [`docs/stdlib.ja.md`](./docs/stdlib.ja.md)（English: [`docs/stdlib.md`](./docs/stdlib.md)）
- **ツールと実行境界**: [`docs/tooling.ja.md`](./docs/tooling.ja.md)（English: [`docs/tooling.md`](./docs/tooling.md)）
- **検証と信頼境界**: [`docs/verification.ja.md`](./docs/verification.ja.md)（English: [`docs/verification.md`](./docs/verification.md)、型ロック: [`proof/Boundary.lean`](./proof/Boundary.lean)）
- **文書構造**: [`docs/documentation.ja.md`](./docs/documentation.ja.md)（English: [`docs/documentation.md`](./docs/documentation.md)）
- **仕様の正本**: `src/`・`std/`・`tests/`・`proof/` のコード自身および各モジュール先頭の設計コメント

## 進め方

- `docs/language/model.ja.md` の「進化させる表層」にある通り、表面構文・API・内部手法は固定されていない。実装中に冗長さや違和感があれば、現状を踏襲せずより単純な形を提案・更新してよい。
- ディレクトリ構成とレイヤー依存は上図（`src/` の Layer 0 -> 7 単方向 DAG、`std/` の自己完結 6 層 DAG、`proof/` の Lean 4 証明と Core IR 検証器）に従い、逆方向参照や循環依存を作らない。
- 生のコンパイラ組み込みは `std/` 内部のみに閉じ込め、バックエンド固有の制御構造・ランタイム操作は `src/codegen/` 内に隔離し、汎用最適化パスは標準ライブラリ固有の名前に依存させない。
- コードだけでは読み取りにくい設計理由（Why）・メモリ不変条件・Lean 定理との対応を変更した際は、該当モジュール先頭のコメントを同期更新する。Markdown 文書の編集時は `docs/documentation.ja.md` の木構造と役割分担に従う。
- コンパイラ・ツール・テスト・ビルドはすべて Rowa（Wasmtime WASI 0.3）と宣言的 Nix（`flake.nix` + `nix/`）のみで完結させ、シェルスクリプトや外部スクリプトランタイムを持ち込まない。

## 検証

### 日常の確認

`nix develop`（または `direnv`）内では純コンパイラ `rowac`（`nix/rowac.nix`）と開発ランナー `rowa`（`nix/rowa.nix`）が直接 `PATH` に入る。`rowac` はシード（`bootstrap/rowac.wasm`）で動くため、`src/`・`std/` の変更は昇格まで反映されない。

- `rowac check src/cli.rowa`: コンパイラ全体の型・エフェクト検査
- `rowac dump-core <entry.rowa> [-o <out.json>]`: 正規 Core IR の決定論的 JSON 出力
- `rowa test tests/unit`: 単体テストの実行（個別指定は `tests/unit/<file>.rowa`）
- `rowa run tests/compiler/soundness.rowa`: インメモリエフェクトモックによる否定健全性・`ROWA_PATH`・モジュール境界検査
- `rowac fmt`: リポジトリ内全 `.rowa` ソースの冪等整形

### 変更時の通し確認

シード判定の意味は `bootstrap/seed.rowa` の先頭コメント、宣言的ビルドと並列チェックの依存関係は `nix/` に定義されている。`nix develop` / `direnv` 入室時に `.git/hooks/pre-commit`（`nix flake check`）が自動リンクされ、上流 Wasmtime 更新時の WIT 同期は `nix run .#sync-wit` で行う。

1. `nix run .#promote`: `src/`・`std/` 変更時のシード昇格。stage2 による並列検証通過と 3 ステージ不動点（`stage2.wasm == stage3.wasm`）を確認したうえで `bootstrap/rowac.wasm` と `SEED_SHA256` を更新
2. `nix flake check`: `seed`・`proof`・`certify`・`conformance`・`wit`・`fmt`・`unit`・`compiler`・`wasi`・`http`・`lsp`・`downstream` の全 12 導出を並列検証（未変更入力は Nix ストアから即座に返る）
