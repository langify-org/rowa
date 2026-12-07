# Agents

`langify-org/rowa` における開発・検証ルール。すべてのコマンドは `nix develop --command ...` 内で実行する。

## 情報源

重複記載を避け、関心事ごとに単一の正本を参照・更新する。

- **思想の境界**: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)（English: [`PHILOSOPHY.md`](./PHILOSOPHY.md)）
- **言語・コンパイラ仕様**: `src/` および `std/` のコード自身と各ファイル先頭の不変条件コメント（別紙の自然言語 `SPEC` は作らない）
- **形式意味論と健全性**: [`Rowa/Soundness.lean`](./Rowa/Soundness.lean)

## 設計規律

### 維持する制約

- 単一目的の制御構文（`async`/`await`, `try`/`catch`, `yield`, `?`）を追加しない。
- WIT を介さない独自 FFI（`extern fn`, `extern effect`）を追加しない。
- コンパイラおよびテストに Node.js / JS ランタイム依存を持ち込まない。

### 改善する対象

- 表面構文（`import` 記法等）、モジュール構成、WIT 型対応の細部、標準 API、内部変換パスは凍結しない。
- 実装やリファクタリング中に冗長さ・摩擦を検知した場合は、現状を踏襲するだけでなく改善案を提示する。
- コードだけでは意図が読み取りにくい不変条件や Lean 定理との対応は、該当モジュール先頭のコメントに記録する。

## 依存構造

`src/` は深さ 1 階層の単方向 DAG（`Layer 0 -> Layer 6`）を構成する。

`std.rowa` (0) $\to$ `frontend/` (1) $\to$ `infer/` (2) $\to$ `wit/` (3) $\to$ `codegen/` (4) & `tools/` (5) $\to$ `cli.rowa` (6)

- ディレクトリ間の `import` は上位から下位への単方向のみとし、逆方向参照および循環参照を禁止する。
- `.rowa` ファイルの整形は `./bin/rowac fmt` に統一する。

## 検証

### 高速ループ

- `./bin/rowac check src/cli.rowa`: コンパイラ全 DAG の型・エフェクト検査
- `./bin/rowac test tests/<file>.rowa`: 個別単体テストの実行
- `./bin/rowac fmt src std examples tests`: 全 `.rowa` ソースの冪等整形

### コミットゲート

`src/`・`std/`・`Rowa/` の挙動変更時にすべて通過させる。

1. `./bootstrap/bump_seed.sh`: 3 ステージ自己ホスト不動点（`stage2.wasm == stage3.wasm`）の検証と `bootstrap/rowac.wasm` 更新
2. `lake build Rowa.Soundness`: Lean 4 証明の `0 sorry` ビルド検証
3. `./tests/run_tests.sh`: 全 E2E・静的棄却・WASI 0.3・`compose`・LSP・`fmt --check` の一括検証
