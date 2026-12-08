# Agents

`langify-org/rowa` での開発の進め方と確認手順。コマンドは `nix develop --command ...` 内で実行する。

## 参照先

- **リポジトリ基底思想**: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)（English: [`PHILOSOPHY.md`](./PHILOSOPHY.md)）
- **言語の思想**: [`docs/language.ja.md`](./docs/language.ja.md)（English: [`docs/language.md`](./docs/language.md)）
- **文書の思想**: [`docs/documentation.ja.md`](./docs/documentation.ja.md)（English: [`docs/documentation.md`](./docs/documentation.md)）
- **全体構造とコマンド**: [`README.ja.md`](./README.ja.md)（English: [`README.md`](./README.md)）
- **形式意味論**: [`Rowa/Soundness.lean`](./Rowa/Soundness.lean)

## 進め方

- `docs/language.ja.md` の「進化させる表層」にある通り、表面構文・API・内部手法は固定されていない。実装中に冗長さや違和感があれば、柔軟に改善案を相談・提案してよい。
- `src/`（20 モジュール）は `std` (0) $\to$ `frontend/` (1) $\to$ `infer/` (2) $\to$ `wit/` (3) $\to$ `codegen/` (4) & `tools/` (5) $\to$ `cli` (6) の単方向構成をとる。コードだけでは読み取りにくい背景や Lean 定理との対応は各モジュールの先頭コメントに残している。
- `std/` は `trait/` (1) $\to$ `prim/` (2) $\to$ `control/` (3) $\to$ `collections/` (4) $\to$ `encoding/` (5) $\to$ `wasi/` (6) の 6 層単方向 DAG をとり、外部には `"std"`・`"std/encoding/json"`・`"std/wasi"`・`"std/wasi/http"` のみを公開入口とする。生のコンパイラ組み込み関数は `std/` 内部のみに限定し、コアスコープには 5 つの Rank-2 リージョンスコーレムプリミティブ（`runSt`, `refNew`, `refGet`, `refSet`, `asyncScope`）のみを残す。`std/wasi/` は `async`・`cli`・`fs`・`http` に加え `clocks.rowa`（単調・システム時計、非同期 `sleepMs` / `sleepNs`）と `random.rowa`（CSPRNG `randomBytes` / `randomU64`）を備え、すべて `handle ... with` で純粋モック可能である。C 接頭辞ラッパのないメソッド中心 API（ドットメソッドと `Type.fn(...)`）、実装する全型で `==` / `!=` と `<` / `<=` / `>` / `>=` を `Eq` / `Ord` トレイト経由で解決しつつプリミティブ比較を単一 Wasm 命令へコンパイルする規約、閉じた構造的レコード・タプル・バリアントへの `Eq` / `Ord` / `Hash` / `Debug` 自動構造導出、明示シグネチャの型変数・行変数を剛直なパラメトリック契約として扱う検査、複数回再開（multi-shot）`handle` 内側（分岐局所復元）と外側（分岐横断永続）で分かれるレキシカル `let mut` 意味論、および `src/codegen/inline.rowa` の汎用性（標準ライブラリ名への依存禁止）を保つ。
- コンパイラとテストはすべて Wasmtime（WASI 0.3）上で完結しており、Node.js 等の外部ランタイムは前提としない。

## 検証

### 日常の確認

- `./bin/rowac check src/cli.rowa`: コンパイラ全体の型・エフェクト検査
- `./bin/rowac test tests`: 単体テストの実行（個別指定は `tests/unit/<file>.rowa`）
- `./bin/rowac fmt src std examples tests`: `.rowa` ソースの整形

### 変更時の通し確認

`src/`・`std/`・`Rowa/` の挙動を変えた際に順に確認する。

1. `./bootstrap/bump_seed.sh`: 3 ステージ自己ホスト不動点（`stage2.wasm == stage3.wasm`）の確認と `bootstrap/rowac.wasm` 更新
2. `lake build Rowa.Soundness`: Lean 4 証明（`0 sorry`）のビルド確認
3. `./tests/run_tests.sh`: 全テスト・WASI 0.3・`compose`・LSP・`fmt --check` の一括確認
