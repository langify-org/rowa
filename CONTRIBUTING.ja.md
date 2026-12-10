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
├── bootstrap/                    # 純コンパイラシード (`rowac.wasm`, `SEED_SHA256`) と純 Rowa 判定・昇格器 (`seed.rowa`)
├── packages/                     # 純 Rowa ワークスペース (`ROWA_PATH=packages` 上の一直線 DAG: `std -> rowac -> rowa`)
│   ├── std/                      #   パッケージ 0: 単一利用 95 Wasm 命令上の標準ライブラリ (`"std"`, オンデマンド読み込み)
│   │   ├── mod.rowa              #     `"std"` 公開境界
│   │   ├── trait/                #     Layer 1: 基本・演算子トレイト契約 (`cmp.rowa`, `fmt.rowa`, `ops.rowa`)
│   │   ├── control/              #     Layer 2: 制御・リージョン状態・並行ファイバ (`fail`, `option`, `result`, `loop`, `st`, `state`, `reader`, `async`)
│   │   ├── prim/                 #     Layer 3: プリミティブ・単一利用スカラー演算実装 (`ops`, `unit`, `bool`, `bytes`, `string`, `int`, `float`, `char`)
│   │   ├── collections/          #     Layer 4: 永続コレクション (`array`, `bytes`, `string`, `deque`, `map`, `set`)
│   │   ├── encoding/             #     Layer 5: RFC データ形式 (`hex.rowa`, `base64.rowa`, `json.rowa`)
│   │   ├── crypto/               #     Layer 6: 純 Rowa ARX 暗号・ハッシュ (`subtle`, `sha256`, `hmac`, `hkdf`, `chacha20poly1305`)
│   │   └── wasi/                 #     Layer 7: WASI 0.3 薄い境界と純粋仮想化木 (`cli`, `clocks`, `random`, `fs`, `http`, `sockets`, `mock/*`, `wit/*.wit`)
│   ├── rowac/                    #   パッケージ 1: 純コンパイラ・リンカ・AST ツール (`HostExec` ゼロ・シード対象, Layer 0 -> 7 単方向 DAG)
│   │   ├── diag.rowa             #     Layer 0: Span, Diag エフェクト, デマングラ
│   │   ├── frontend/             #     Layer 1: 表面 AST (`syntax.rowa`) と構文解析 (`parser.rowa`)
│   │   ├── infer/                #     Layer 2: 行多相推論・網羅性・`spawn` 線形性・線形 WIT `resource` 検査 (`types`, `exhaustiveness`, `spawn_check`, `resource_check`, `expr`, `engine`)
│   │   ├── wit/                  #     Layer 3: `.wit` パーサ (`idl.rowa`) とオンデマンド `ROWA_PATH` モジュール DAG ローダ (`loader.rowa`)
│   │   ├── core/                 #     Layer 4: 正規最小 Core IR (`ir.rowa`) とトレイト脱糖・Lean JSON ブリッジ (`lower.rowa`)
│   │   ├── codegen/              #     Layer 5: Low IR・最適化・選択的 CPS・WasmGC・Canonical ABI・Component 合成 (`ir`, `wasm`, `component`, `compose`, `cps`, `layout`, `inline`, `runtime`, `abi`, `wasi`, `emit`, `world`)
│   │   ├── tools/                #     Layer 6: フォーマッタ (`fmt.rowa`), LSP 3.17 (`lsp.rowa`), テスト/実行ハーネス合成 (`harness.rowa`)
│   │   ├── mod.rowa              #     Layer 7a: `"rowac"` Compiler SDK 公開境界 (`std/wasi`・`HostExec` 非依存)
│   │   └── main.rowa             #     Layer 7b: `rowac` WASI 0.3 CLI (`check`, `build`, `compose`, `dump-core`, `compile-test`, `fmt`, `lsp`)
│   └── rowa/                     #   パッケージ 2: 最小権限コンポーネントランナー (`"rowac"` SDK に依存・`rowac` でビルド)
│       ├── mod.rowa              #     `"rowa"` Runner SDK 公開境界 (`HostExec` エフェクトと未処理 WIT import 権限プランナ)
│       └── main.rowa             #     `rowa` WASI 0.3 CLI (`run`, `test`, `serve` 専用)
├── examples/                     # ショーケース, 代数的エフェクト応用・モデル検査パターン, WASI 0.3 HTTP サービス + ミドルウェア, Web アプリ例
└── tests/                        # 100% Pure Rowa 検証スイート (`nix/checks.nix` が並列実行)
    ├── unit/                     #   言語・標準ライブラリ・`std/wasi/mock` 単体テスト (`rowa test`)
    ├── compiler/                 #   `"rowac"` / `"rowa"` SDK を介した構造規約 (`arch.rowa`)・否定型/エフェクト/線形性・フォーマッタ検証 (`rowa test`)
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
- **仕様の正本**: `packages/`・`tests/`・`proof/` のコード自身および各モジュール先頭の設計コメント

## 進め方

- `docs/language/model.ja.md` の「進化させる表層」にある通り、表面構文・API・内部手法は固定されていない。実装中に冗長さや違和感があれば、現状を踏襲せずより単純な形を提案・更新してよい。
- ディレクトリ構成とレイヤー依存は上図（`packages/` の `std -> rowac -> rowa` 一直線 DAG、`packages/rowac/` 内部の Layer 0 -> 7、`packages/std/` 内部の単方向 DAG、`proof/` の Lean 4 証明と Core IR 検証器）に従い、逆方向参照や循環依存を作らない。
- 生のコンパイラ組み込みは `packages/std/` 内部のみに閉じ込め、`HostExec` は `packages/rowa/` のみに隔離し、バックエンド固有の制御構造・ランタイム操作は `packages/rowac/codegen/` 内に閉じ込め、汎用最適化パスは標準ライブラリ固有の名前に依存させない。
- コードだけでは読み取りにくい設計理由（Why）・メモリ不変条件・Lean 定理との対応を変更した際は、該当モジュール先頭のコメントを同期更新する。Markdown 文書の編集時は `docs/documentation.ja.md` の木構造と役割分担に従う。
- コンパイラ・ツール・テスト・ビルドはすべて Rowa（Wasmtime WASI 0.3）と宣言的 Nix（`flake.nix` + `nix/`）のみで完結させ、シェルスクリプトや外部スクリプトランタイムを持ち込まない。

## 検証

### 日常の確認

`nix develop`（または `direnv`）内では純コンパイラ `rowac`（`nix/rowac.nix`）と開発ランナー `rowa`（`nix/rowa.nix`）が直接 `PATH` に入る。`rowac` はシード（`bootstrap/rowac.wasm`）で動くため、`packages/rowac/`・`packages/std/` の変更はシード昇格後に `rowac` へ反映される。

- `rowac check packages/rowac/main.rowa`: 純コンパイラ全体の型・エフェクト検査
- `rowac check packages/rowa/main.rowa`: ランナー CLI の型・エフェクト検査
- `rowac dump-core <entry.rowa> [...more.rowa] [-o <out.json>]`: 正規 Core IR の決定論的 JSON 出力（複数指定時は共有モジュール DAG を 1 回のみ展開）
- `rowa test tests/unit`: 言語・標準ライブラリ単体テストの実行（個別指定は `tests/unit/<file>.rowa`）
- `rowa test tests/compiler`: 構造・思想規約（`arch.rowa`）および否定型・エフェクト・線形性・境界・フォーマッタ検査の実行
- `rowac fmt`: リポジトリ内全 `.rowa` ソースの冪等整形

### 変更時の通し確認

シード判定の意味は `bootstrap/seed.rowa` の先頭コメント、宣言的ビルドと並列チェックの依存関係は `nix/` に定義されている。`nix develop` / `direnv` 入室時に `.git/hooks/pre-commit`（`nix flake check`）が自動リンクされ、上流 Wasmtime 更新時の WIT 同期は `nix run .#sync-wit` で行う。

1. `nix run .#promote`: `packages/rowac/`・`packages/std/` 変更時のシード昇格。stage2 による並列検証通過と 3 ステージ不動点（`stage2.wasm == stage3.wasm`）を確認したうえで `bootstrap/rowac.wasm` と `SEED_SHA256` を更新
2. `nix flake check`: `seed`・`arch`・`wit`・`fmt`・`proof`・`certify`・`conformance`・`unit`・`compiler`・`wasi`・`http`・`lsp`・`downstream` の全 13 導出を並列検証（未変更入力は Nix ストアから即座に返る）
