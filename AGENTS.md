# Agents

`langify-org/rowa` における開発・検証ルール。すべてのコマンドは `nix develop --command ...` 内で実行する。

## 正本

関心事ごとに単一の正本を参照・更新し、ファイル間で内容を複製しない。

- **リポジトリ基底思想**: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)（English: [`PHILOSOPHY.md`](./PHILOSOPHY.md)）
- **言語の思想**: [`docs/language.ja.md`](./docs/language.ja.md)（English: [`docs/language.md`](./docs/language.md)）
- **文書の思想**: [`docs/documentation.ja.md`](./docs/documentation.ja.md)（English: [`docs/documentation.md`](./docs/documentation.md)）
- **言語・コンパイラ仕様**: `src/`・`std/`・`tests/` のコード自身および各モジュール先頭の不変条件コメント
- **形式意味論と健全性**: [`Rowa/Soundness.lean`](./Rowa/Soundness.lean)

## 作業規律

- 実装やリファクタリング中に表面構文・API・変換パスの冗長さや摩擦を検知した場合は、現状を踏襲せず改善案を提示する。
- 不変条件・メモリレイアウト・Lean 定理との対応を変更した場合は、該当モジュール先頭のコメントを同期更新する。
- Markdown 文書やディレクトリを追加・編集する場合は [`docs/documentation.ja.md`](./docs/documentation.ja.md) の木構造および文体規約に従う。
- `.rowa` ファイルの整形は `./bin/rowac fmt` に統一する。
- コンパイラおよびテストに Node.js / JS ランタイム依存を持ち込まない。

## レイヤー制約

`src/` は深さ 1 階層の単方向 DAG（`Layer 0 -> Layer 6`）を構成する。

`std.rowa` (0) $\to$ `frontend/` (1) $\to$ `infer/` (2) $\to$ `wit/` (3) $\to$ `codegen/` (4) & `tools/` (5) $\to$ `cli.rowa` (6)

- ディレクトリ間の `import` は上位から下位への単方向のみとし、逆方向参照および循環参照を禁止する。
- 新規モジュール追加時は親ディレクトリ名をファイル名で反復しない。

## 検証

### 高速ループ

- `./bin/rowac check src/cli.rowa`: コンパイラ全 DAG の型・エフェクト検査
- `./bin/rowac test tests`: 全単体テストの実行（個別指定は `tests/unit/<file>.rowa`）
- `./bin/rowac fmt src std examples tests`: 全 `.rowa` ソースの冪等整形

### コミットゲート

`src/`・`std/`・`Rowa/` の挙動変更時にすべて順番に通過させる。

1. `./bootstrap/bump_seed.sh`: 3 ステージ自己ホスト不動点（`stage2.wasm == stage3.wasm`）の検証と `bootstrap/rowac.wasm` 更新
2. `lake build Rowa.Soundness`: Lean 4 証明の `0 sorry` ビルド検証
3. `./tests/run_tests.sh`: 全 E2E・静的棄却・WASI 0.3・`compose`・LSP・`fmt --check` の一括検証
