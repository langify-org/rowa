# 言語の思想

> English: [`language.md`](./language.md) | 基底思想: [`../PHILOSOPHY.ja.md`](../PHILOSOPHY.ja.md)

プログラミング言語 Rowa（**Row** + **Wa**sm）に固有の不変条件と、実践を通じて更新する設計領域を定義する。

## 不変の核

### Row によるデータと計算の統一

直積（レコード・タプル）、直和（開放バリアント）、計算作用（代数的エフェクト）を単一の型プリミティブ **Scoped Row Polymorphism（`Row`）** で表現する。

- 単一目的の制御キーワード（`while`/`for`/`break`/`continue`, `async`/`await`, `try`/`catch`, `yield`, `?`）を持たず、関数の色分けを生じさせない。
- 反復は関数のみで表現し、余帰納コンビネータ（`Step<s, a> { Next(s), Done(a) }`, `loop`）や `Array` メソッド、利用者定義の高階コンビネータをゼロアロケーションの Wasm ループおよび末尾呼び出しへコンパイルする。
- エラー伝播・クロージャ越しの早期脱出（0-shot `Break<a>`）・依存性注入・ジェネレータ・非同期中断をすべて直接スタイルの関数呼び出しと `handle ... with` に統一する。
- エフェクト行の多相推論と明示契約（`/ {}`, `/ { E }`, `/ { E | r }`）を両立し、狭い契約の関数を広い文脈から透過的に呼び出せるようにする。

### WIT による外部境界

ホスト・OS・他コンポーネントとの境界をすべて標準 **`.wit`（WebAssembly Interface Types）** の契約で表す。

- 独自 FFI（`extern fn`, `extern effect`）および暗黙のホスト権限を持たない。
- `world` を持たないモジュールは Pure Core WebAssembly 3.0 へ、`world` を持つルートは標準 WebAssembly Component へ直接コンパイルする。

### エフェクトによる純粋モック検証

外部世界の機能を特別なシステムコールではなく、通常の代数的エフェクトとして扱う。

- WIT の `import` を `effect` に、`export` を実装に対称対応させる。
- クロック・乱数・ファイルシステム・HTTP 等を扱うコードも、ホストランタイムを起動せず `handle ... with` のみでインメモリ単体検証できるようにする。

### 形式証明による健全性

型とエフェクトの安全性を形式証明と決定論的セルフホストによって保証する。

- 型保存・進行・純粋エフェクト安全性・Rank-2 リージョン隔離・並行ファイバ線形性を Lean 4（`Rowa/Soundness.lean`）で機械証明する。
- コンパイラ自身を Rowa で記述し、3 ステージ自己ホスト不動点（`stage2.wasm == stage3.wasm`）を維持する。

## 進化させる表層

- **表面構文とモジュール記法**: モジュール全体のワイルドカード（`..`）を禁じた列挙型スコープ導入・明示的再エクスポート（`import` / `pub import { Symbol, Enum(..) } from "..."`）、ディレクトリエントリ解決 `<dir>/mod.rowa`（`"std"`, `"std/wasi"`, `"./pkg"`）、ドットメソッドと静的関連関数 `Type.fn(...)`、`==` / `!=` と `<` / `<=` / `>` / `>=` の `Eq` / `Ord` トレイト解決（実装する全型で解決し、プリミティブ比較は単一 Wasm 命令へコンパイル）、`Display` で統一解決するバッククォート文字列補間（`` `...${expr}...` ``）
- **WIT 型対応と標準 API**: プリミティブ・リソース表現の細部、公開エントリ（`"std"`, `"std/encoding/json"`, `"std/wasi"`, `"std/wasi/http"`）を支える 6 層単方向 DAG、`std/wasi/` の `async`・`cli`・`fs`・`http` に加えた `clocks`（単調・システム時計、非同期 `sleepMs` / `sleepNs`）・`random`（CSPRNG `randomBytes` / `randomU64`；すべて `handle ... with` で純粋モック可能）、C 接頭辞ラッパを排したメソッド中心の統一 `Map<k, v>`・`Set<k>`・反復コンビネータ（`Step<s, a>`, `Break<a>`, `Array`）、および `Display` / `Debug`（クォート付き構造検査 `${x.debug()}`）の標準トレイト設計
- **コンパイルとランタイム表現**: CPS・例外（`try_table`）・WasmGC メモリレイアウト、および標準ライブラリ名に依存しない一般的な即時ラムダ β インライン化・既知コンストラクタ `match` 簡約・自己末尾再帰ループ変換
