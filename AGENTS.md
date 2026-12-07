# AGENTS.md — `langify-org/rowa` 開発プレイブック

## 1. 情報源の単一化（Single Source of Truth）と Code-as-Spec

設計や実装に手を入れる前に、まず [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)（英語版: [`PHILOSOPHY.md`](./PHILOSOPHY.md)）を読んでください。本リポジトリの各ドキュメント・コードは明確に役割を分けており、同じルールを複数のファイルに重複記載しません。

- **思想の羅針盤（`PHILOSOPHY.ja.md` / `PHILOSOPHY.md`）**: Rowa の存在理由である 3 つの核（① Row によるデータと計算の統一・関数カラーの排除、② WIT ネイティブな外部境界、③ エフェクトによるゼロホスト純粋テスト可能性と形式的な健全性）。
- **言語・コンパイラ仕様（`src/` & `std/`）**: **コードそのものが仕様書（Code as Specification）** です。実装と乖離して腐敗する別紙の自然言語仕様書（`SPEC.md` 等）は作りません。「コードの行だけでは読み取りにくい不変条件・メモリレイアウト・Lean 4 定理との対応（Why）」は該当する `src/**/*.rowa` モジュール先頭のヘッダコメントに簡潔に記し、コード自体を DRY で読みやすく保ちます。
- **形式意味論と健全性証明（`Rowa/Soundness.lean`）**: 型・エフェクト保存、進行定理、純粋エフェクト安全性、Rank-2 リージョン隔離、`spawn` ファイバ線形性の機械検証済み Lean 4 証明（`0 sorry`）。

## 2. 守るべき核と、積極的に進化させる設計手法

- **守るもの（3 つの核）**: 関数を色分けする単一目的構文（`async`/`await`、`try`/`catch`、`yield`、`?`）、WIT を経由しない独自 FFI（`extern fn` / `extern effect`）、およびコンパイラやテストにおける Node.js / JS ランタイム依存は持ち込みません。
- **進化させるもの（具体的な構文・API・手法）**: `import` やモジュール公開の書き方、エントリポイント／パッケージの構成法、WIT 型マッピングの細部、標準ライブラリのコンビネータ、コンパイラ内部の変換パスなどは**凍結された教義ではありません**。コーディングやリファクタリングの中で冗長さ・摩擦・より良い表現に気づいたときは、現状を聖域視せず積極的にユーザーへ改善案を提案・議論してください。

## 3. 単方向レイヤード DAG（`tree src/`）

`src/` は深さ 1 階層の単方向 DAG（`Layer 0 -> Layer 6`）で構成されています：

`std.rowa` (0) $\to$ `frontend/` (1) $\to$ `infer/` (2) $\to$ `wit/` (3) $\to$ `codegen/` (4) & `tools/` (5) $\to$ `cli.rowa` (6)

- ディレクトリを跨ぐ `import` は常に上位レイヤーから下位レイヤーへの単方向のみとし、下位から上位への逆流や循環 `import` は一切導入しないでください。
- `.rowa` ファイルの整形には常に `./bin/rowac fmt` を使用します。

## 4. 開発ループとコミット前検証ゲート

ビルド・テスト・証明コマンドはすべて `nix develop --command ...` 環境内で実行します。

- **高速開発ループ（数秒）**:
  - `./bin/rowac check src/cli.rowa` — コンパイラ全 19 モジュール DAG の型・エフェクト検査
  - `./bin/rowac test tests/<file>.rowa` — 対象ファイルの単体テスト実行
  - `./bin/rowac fmt src std examples tests` — 全 `.rowa` ファイルの冪等フォーマット
- **コミット前検証ゲート**（`src/`・`std/`・`Rowa/` の挙動を変更した際に必須）:
  1. `./bootstrap/bump_seed.sh` — 3 ステージ自己ホスト不動点（`stage2.wasm == stage3.wasm` の SHA-256 ビット完全一致）を検証し、`bootstrap/rowac.wasm` を更新
  2. `lake build Rowa.Soundness` — Lean 4 健全性証明が `0 sorry` でビルドを通過することを確認
  3. `./tests/run_tests.sh` — 全 E2E・静的棄却・WASI 0.3 / `wasmtime`・`rowac compose`・LSP・`rowac fmt --check` スイートの通過を確認
