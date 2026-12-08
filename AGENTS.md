# Agents

`langify-org/rowa` での開発の進め方と確認手順。コマンドは `nix develop --command ...` 内で実行する。

## 参照先

- **リポジトリ基底思想**: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md)（English: [`PHILOSOPHY.md`](./PHILOSOPHY.md)）
- **言語の思想**: [`docs/language.ja.md`](./docs/language.ja.md)（English: [`docs/language.md`](./docs/language.md)）
- **文書の思想**: [`docs/documentation.ja.md`](./docs/documentation.ja.md)（English: [`docs/documentation.md`](./docs/documentation.md)）
- **全体構造とコマンド**: [`README.ja.md`](./README.ja.md)（English: [`README.md`](./README.md)）
- **形式意味論と機械検証ブリッジ**: [`proof/Soundness.lean`](./proof/Soundness.lean)（5 層意味論 DAG: `Row` $\to$ `Syntax` $\to$ `Step` $\to$ `Typing` $\to$ `Soundness`）、[`proof/Check.lean`](./proof/Check.lean)、[`proof/Eval.lean`](./proof/Eval.lean)

## 進め方

- `docs/language.ja.md` の「進化させる表層」にある通り、表面構文・API・内部手法は固定されていない。実装中に冗長さや違和感があれば、柔軟に改善案を相談・提案してよい。
- `src/`（23 モジュール）は `diag` (0) $\to$ `frontend/` (1) $\to$ `infer/` (2) $\to$ `wit/` (3) $\to$ `core/` (4) $\to$ `codegen/` (5) & `tools/` (6) $\to$ `cli` (7) の単方向構成をとる。`src/core/` が正規最小 Core IR（`CoreExpr`, `PrimOp`）・具象および構造導出トレイト脱糖・Leijen スラック行変数除去・決定論的 JSON 出力（`rowac dump-core`）を担い、バックエンド固有の `LTailLoop` / `LJump` およびランタイム操作 `LowRtOp` はすべて `src/codegen/ir.rowa` 内に隔離する。コードだけでは読み取りにくい背景や Lean 定理との対応は各モジュールの先頭コメントに残している。
- `std/` は `trait/` (1) $\to$ `prim/` (2) $\to$ `control/` (3) $\to$ `collections/` (4) $\to$ `encoding/` (5) $\to$ `wasi/` (6; 同梱 WASI 0.3 WIT 群 `std/wasi/wit/*.wit` を内包) の自己完結した 6 層単方向 DAG をとり、外部には `"std"`・`"std/encoding/json"`・`"std/wasi"`・`"std/wasi/http"`・`"std/wasi/mock"` のみを公開入口とする。生のコンパイラ組み込み関数は `std/` 内部のみに限定し、コアスコープには 5 つの Rank-2 リージョンスコーレムプリミティブ（`runSt`, `refNew`, `refGet`, `refSet`, `asyncScope`）のみを残す。`std/wasi/` は `async`・`cli`・`fs`・`http`・`clocks`・`random` に加え、標準仮想化・カオス障害注入ハンドラキット `mock.rowa`（`"std/wasi/mock"`: `withVirtualClock`, `withSeededRng`, `withVirtualCli`, `withVirtualStdio`, `withMemFs`, `withMockHttp`）を備える。C 接頭辞ラッパのないメソッド中心 API（ドットメソッドと `Type.fn(...)`）、実装する全型で `==` / `!=` と `<` / `<=` / `>` / `>=` を `Eq` / `Ord` トレイト経由で解決しつつプリミティブ比較を単一 Wasm 命令へコンパイルする規約、閉じた構造的レコード・タプル・空を含むバリアントへの `Eq` / `Ord` / `Hash` / `Debug` 自動構造導出、関数および操作多相 `effect` ハンドラ節の型変数・行変数を剛直なパラメトリック契約として扱う検査、複数回再開（multi-shot）`handle` 内側（分岐局所復元）と外側（分岐横断永続）で分かれるレキシカル `let mut` 意味論、および `src/codegen/inline.rowa` の汎用性（標準ライブラリ名への依存禁止）を保つ。
- コンパイラ・ツール・テストはすべて Rowa（Wasmtime WASI 0.3 上で動作）と Nix（`flake.nix` + `nix/`）のみで完結しており、リポジトリ内にシェルスクリプトや Node.js 等の外部ランタイムを持たない。

## 検証

### 日常の確認

`nix develop`（または `direnv`）内では Nix パッケージ化された `rowac`（`nix/rowac.nix`）が直接 `PATH` に入る。

- `rowac check src/cli.rowa`: コンパイラ全体の型・エフェクト検査
- `rowac dump-core <entry.rowa> [-o <out.json>]`: 正規 Core IR の決定論的 JSON 出力
- `rowac test tests/unit`: 単体テストの実行（個別指定は `tests/unit/<file>.rowa`）
- `rowac run tests/compiler/soundness.rowa`: インメモリエフェクトモックによる否定健全性（51 ケース）・モジュール境界検査
- `rowac fmt`: リポジトリ内全 `.rowa` ソース（`src`, `std`, `bootstrap`, `examples`, `tests`）の整形

`rowac` はシード（`bootstrap/rowac.wasm`）で動くため、`src/`・`std/` の変更は昇格まで反映されない。

### 変更時の通し確認

シードの存在理由と各判定の意味は `bootstrap/seed.rowa` の先頭コメント、宣言的ビルドコンビネータと並列チェックの依存関係は `nix/`（`lib.nix`, `sources.nix`, `stages.nix`, `checks.nix`）に残している。

1. `nix run .#promote`: `src/`・`std/` を変えた際のシード昇格。stage2 による並列検証スイート通過と 3 ステージ自己ホスト不動点（`stage2.wasm == stage3.wasm`）を確認したうえで `bootstrap/rowac.wasm` と `SEED_SHA256` を更新
2. `nix flake check`: `seed`（指紋・最新性・不動点）・`proof`（`proof/*.lean` 全 9 モジュール、`0 sorry`）・`certify`（`rowac` 自身を含む Core IR の Lean Translation Validation）・`conformance`（Lean Freer モナド参照評価器と Wasmtime の Differential Conformance）・`wit`（Wasmtime P3 WIT 一致）・`fmt`・`unit`・`compiler`・`wasi`・`http`・`lsp` の全 11 導出を並列検証。入力が変わらない検査は Nix ストアから即座に返る

`nix develop` / `direnv` 入室時に `.git/hooks/pre-commit`（`nix flake check`）が自動リンクされる。上流 Wasmtime 更新時の WIT 同期は `nix run .#sync-wit` で行う。
