# 言語の思想

> English: [`language.md`](./language.md) | 基底思想: [`../PHILOSOPHY.ja.md`](../PHILOSOPHY.ja.md)

プログラミング言語 Rowa（**Row** + **Wa**sm）に固有の不変条件と、実践を通じて更新する設計領域を定義する。

## 不変の核

### Row によるデータと計算の統一

直積（レコード・タプル）、直和（開放バリアント）、計算作用（代数的エフェクト）を単一の型プリミティブ **Scoped Row Polymorphism（`Row`）** で表現する。

- 単一目的の制御キーワード（`while`/`for`/`break`/`continue`, `async`/`await`, `try`/`catch`, `yield`, `?`）を持たず、関数の色分けを生じさせない。
- 反復は関数のみで表現し、余帰納コンビネータ（`Step<s, a> { Next(s), Done(a) }`, `loop`）や `Array` メソッド、利用者定義の高階コンビネータをゼロアロケーションの Wasm ループおよび末尾呼び出しへコンパイルする。
- エラー伝播・クロージャ越しの早期脱出（0-shot `Break<a>`）・依存性注入・ジェネレータ・非同期中断をすべて直接スタイルの関数呼び出しと `handle ... with` に統一する。レキシカルな `let mut` は多相・複数回再開（multi-shot）の `handle` 内側で宣言されると分岐ごとに復元され、`handle` 外側で宣言されると分岐を跨いで永続する。
- エフェクト行の多相推論と明示契約（`/ {}`, `/ { E }`, `/ { E | r }`）および呼び出し側の自動部分エフェクト化を両立し、明示シグネチャおよび操作多相 `effect` ハンドラ節中の型変数・行変数は剛直なパラメトリック契約として機能する（本体が多相引数を具象型へ単一化したり、剛直なエフェクト行変数を拡張したり、スコーレムを外部へ漏洩させたりすることはできない）。

### WIT による外部境界

ホスト・OS・他コンポーネントとの境界をすべて標準 **`.wit`（WebAssembly Interface Types）** の契約で表す。

- 独自 FFI（`extern fn`, `extern effect`）および暗黙のホスト権限を持たない。
- `world` を持たないモジュールは Pure Core WebAssembly 3.0 へ、`world` を持つルートは標準 WebAssembly Component へ直接コンパイルする。

### エフェクトによる純粋モック検証

外部世界の機能を特別なシステムコールではなく、通常の代数的エフェクトとして扱う。

- WIT の `import` を `effect` に、`export` を実装に対称対応させる。
- クロック・乱数・CLI・ファイルシステム・HTTP 等を扱うコードも、ホストランタイムを起動せず `handle ... with`（標準仮想化・カオス障害注入キット `"std/wasi/mock"`）または `rowac compose` によるコンポーネント合成のみで決定論的に検証できるようにする。

### 形式証明と機械接続による健全性

型とエフェクトの安全性を形式証明、Core IR Translation Validation、参照評価器との Differential Conformance、および決定論的セルフホストによって保証する。

- コアのスコープ付き行多相計算（レコード・バリアント・開放/剛直エフェクト行・パラメトリック代入）、外側区切り深層エフェクトハンドラ（0/1/複数回再開）、および並行ファイバインタリーブを伴う Rank-2 `St<h>`・`AsyncScope<h>` リージョン隔離の健全性（型保存・進行・純粋エフェクト安全性・`SpawnSafe`）を Lean 4 の 5 層単方向 DAG（`proof/{Row,Syntax,Step,Typing,Soundness}.lean`, `0 sorry`）で機械証明する。
- `rowac dump-core` が出力する正規最小 Core IR（`src/core/`）を Lean 4 側の検証器・Freer モナド参照評価器（`proof/{Bridge,Check,Eval,Certify}.lean`, `rowa-certify`）へ直接接続し、`rowac` 自身の全関数に対する Translation Validation（`checks.certify`）および Wasmtime 実行結果との Differential Conformance（`checks.conformance`）を常時検証する。
- コンパイラ自身を Rowa で記述し、WasmGC バイナリ出力と WIT Canonical ABI の下降・上昇を含む全体系の正しさを 3 ステージ自己ホスト不動点（`stage2.wasm == stage3.wasm`）および Wasmtime E2E テストスイートで検証する。

## 進化させる表層

- **表面構文とモジュール記法**: モジュール全体のワイルドカード（`..`）を禁じた列挙型スコープ導入・明示的再エクスポート（`import` / `pub import { Symbol, Enum(..) } from "..."`）、ディレクトリエントリ解決 `<dir>/mod.rowa`（`"std"`, `"std/wasi"`, `"./pkg"`）、ドットメソッドと静的関連関数 `Type.fn(...)`、`==` / `!=` と `<` / `<=` / `>` / `>=` の `Eq` / `Ord` トレイト解決（実装する全型で解決し、プリミティブ比較は単一 Wasm 命令へコンパイル）、`Display` で統一解決するバッククォート文字列補間（`` `...${expr}...` ``）
- **WIT 型対応と標準 API**: プリミティブ・リソース表現の細部、公開エントリ（`"std"`, `"std/encoding/json"`, `"std/wasi"`, `"std/wasi/http"`, `"std/wasi/mock"`）を支える 6 層単方向 DAG、生のコンパイラ組み込み関数を `std/` 内部のみに閉じ込めてコアスコープには 5 つの Rank-2 リージョンスコーレムプリミティブ（`runSt`, `refNew`, `refGet`, `refSet`, `asyncScope`）のみを残す境界設計、`std/wasi/` の `async`・`cli`・`fs`・`http`・`clocks`・`random` と標準仮想化・障害注入キット `mock`（`withVirtualClock`, `withSeededRng`, `withVirtualCli`, `withVirtualStdio`, `withMemFs`, `withMockHttp`）、C 接頭辞ラッパを排したメソッド中心の統一 `Map<k, v>`・`Set<k>`・反復コンビネータ（`Step<s, a>`, `Break<a>`, `Array`）、および閉じた構造的レコード・タプル・空を含む構造的バリアント（各フィールド／ペイロードが該当トレイトを実装する場合）への `Eq` / `Ord` / `Hash` / `Debug` 自動構造導出を含む `Display` / `Debug`（クォート付き構造検査 `${x.debug()}`）の標準トレイト設計
- **コンパイルとランタイム表現**: 正規最小 Core IR（`src/core/`）とバックエンド限定 Low IR（`src/codegen/ir.rowa`）の分離、CPS・例外（`try_table`）・無損失 32-bit `Int` ボックス化・既定のインメモリ WasmGC チャネル（`Stream<a>` / `Future<a>`）と未ハンドル WIT 境界限定での `canon stream.*` / `canon future.*` 遅延ブリッジを含む WasmGC メモリレイアウト、および標準ライブラリ名に依存しない一般的な即時ラムダ β インライン化・既知コンストラクタ `match` 簡約・自己末尾再帰ループ変換
