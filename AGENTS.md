# Agents

`langify-org/rowa` での開発の進め方と確認手順。コマンドは `nix develop --command ...` 内で実行する。

## 参照先

関心事ごとに単一の正本を参照・更新し、文書間で仕様を重複記載しない。

- **基底思想**: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)（English: [`PHILOSOPHY.md`](./PHILOSOPHY.md)）
- **言語の思想**: [`docs/language/model.ja.md`](./docs/language/model.ja.md)・[`data.ja.md`](./docs/language/data.ja.md)・[`typing.ja.md`](./docs/language/typing.ja.md)（English: [`model.md`](./docs/language/model.md)・[`data.md`](./docs/language/data.md)・[`typing.md`](./docs/language/typing.md)）
- **検証と信頼境界**: [`docs/verification.ja.md`](./docs/verification.ja.md)（English: [`docs/verification.md`](./docs/verification.md)、型ロック: [`proof/Boundary.lean`](./proof/Boundary.lean)）
- **文書の思想**: [`docs/documentation.ja.md`](./docs/documentation.ja.md)（English: [`docs/documentation.md`](./docs/documentation.md)）
- **全体構造とコマンド**: [`README.ja.md`](./README.ja.md)（English: [`README.md`](./README.md)）
- **仕様の正本**: `src/`・`std/`・`tests/`・`proof/` のコード自身および各モジュール先頭の設計コメント

## 進め方

- `docs/language/model.ja.md` の「進化させる表層」にある通り、表面構文・API・内部手法は固定されていない。実装中に冗長さや違和感があれば、現状を踏襲せずより単純な形を提案・更新してよい。
- ディレクトリ構成とレイヤー依存は `README.ja.md` の構造図（`src/` の Layer 0 $\to$ 7 単方向 DAG、`std/` の自己完結 6 層 DAG、`proof/` の Lean 4 証明と Core IR 検証器）に従い、逆方向参照や循環依存を作らない。
- 生のコンパイラ組み込みは `std/` 内部のみに閉じ込め、バックエンド固有の制御構造・ランタイム操作は `src/codegen/` 内に隔離し、汎用最適化パスは標準ライブラリ固有の名前に依存させない。
- コードだけでは読み取りにくい設計理由（Why）・メモリ不変条件・Lean 定理との対応を変更した際は、該当モジュール先頭のコメントを同期更新する。Markdown 文書の編集時は `docs/documentation.ja.md` の木構造と役割分担に従う。
- コンパイラ・ツール・テスト・ビルドはすべて Rowa（Wasmtime WASI 0.3）と宣言的 Nix（`flake.nix` + `nix/`）のみで完結させ、シェルスクリプトや外部スクリプトランタイムを持ち込まない。

## 検証

### 日常の確認

`nix develop`（または `direnv`）内ではパッケージ化された `rowac`（`nix/rowac.nix`）が直接 `PATH` に入る。`rowac` はシード（`bootstrap/rowac.wasm`）で動くため、`src/`・`std/` の変更は昇格まで反映されない。

- `rowac check src/cli.rowa`: コンパイラ全体の型・エフェクト検査
- `rowac dump-core <entry.rowa> [-o <out.json>]`: 正規 Core IR の決定論的 JSON 出力
- `rowac test tests/unit`: 単体テストの実行（個別指定は `tests/unit/<file>.rowa`）
- `rowac run tests/compiler/soundness.rowa`: インメモリエフェクトモックによる否定健全性・モジュール境界検査
- `rowac fmt`: リポジトリ内全 `.rowa` ソースの冪等整形

### 変更時の通し確認

シード判定の意味は `bootstrap/seed.rowa` の先頭コメント、宣言的ビルドと並列チェックの依存関係は `nix/` に定義されている。`nix develop` / `direnv` 入室時に `.git/hooks/pre-commit`（`nix flake check`）が自動リンクされ、上流 Wasmtime 更新時の WIT 同期は `nix run .#sync-wit` で行う。

1. `nix run .#promote`: `src/`・`std/` 変更時のシード昇格。stage2 による並列検証通過と 3 ステージ不動点（`stage2.wasm == stage3.wasm`）を確認したうえで `bootstrap/rowac.wasm` と `SEED_SHA256` を更新
2. `nix flake check`: `seed`・`proof`・`certify`・`conformance`・`wit`・`fmt`・`unit`・`compiler`・`wasi`・`http`・`lsp` の全 11 導出を並列検証（未変更入力は Nix ストアから即座に返る）
