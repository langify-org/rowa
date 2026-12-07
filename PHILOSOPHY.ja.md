# Rowa 言語・WIT アーキテクチャ憲法（7 つの不可侵原則）

> English edition: [`PHILOSOPHY.md`](./PHILOSOPHY.md) | 詳細な型理論・コンパイラ仕様書: [`SPEC.ja.md`](./SPEC.ja.md) / [`SPEC.md`](./SPEC.md)

**rowa**（**Row** + **Wa**sm）は、**100% WIT ネイティブな WebAssembly Component 言語**として設計された、行多相（Row Polymorphism）と代数的エフェクト（Algebraic Effects）を核とするセルフホストプログラミング言語です。

本リポジトリのすべての設計判断は以下の **7 つの不可侵原則（7 Unbreakable Laws）** に従います。これらの原則に反する構文・機能・コンパイラ変更は一切導入しません。

---

## 第 1 原則 — 直交する「行（Row）」の三位一体（`AND` / `OR` / `DO`）

Rowa は、データ構造と計算作用（エフェクト）をたった 1 つの型理論プリミティブ **スコープ付き行多相（Scoped Row Polymorphism: `Row` + `unifyRow`）** で統一します。

| 軸 | 言語構文 | 基底となる Row 型表現 |
|---|---|---|
| **直積（`AND`）** | 構造的レコード `{ a: Int, b: String }`・タプル `(Int, String)` | `{ a: Int, b: String \| r }` |
| **直和（`OR`）** | 開放構造的バリアント `[ Ok(a) \| Err(e) \| r ]`・名目 `enum` ADT | `[ Ok(a) \| Err(e) \| r ]` |
| **計算作用（`DO`）** | 直接スタイルの代数的エフェクト `Store.get(k)`・`handle ... with` | `/ { Store, Fail<e> \| r }` |

- **単一目的の制御構文を作らない**: `?`、`try`/`catch`、`async`/`await`、`yield` といった専用キーワードは決して導入しません。
  - 早期エラー伝播はパラメータ付きエフェクト `Fail<e>` と境界ハンドラ（`tryOpt`、`tryResult`、`.orFail()`）で表します。
  - ジェネレータ・バックトラック探索・コルーチンは、一般的な非末尾再開および multi-shot の `handle ... with`（`resume`）で表します。
- **明示的エフェクト契約と自動サブエフェクト（Sub-effecting）**:
  - 関数はエフェクト行を多相推論に任せることも、閉じた契約（`/ {}`、`/ { Log, Db }`）または開いた契約（`/ { Log | r }`）として明示することもできます。
  - 閉じた契約（例：純粋関数 `/ {}`）の内部で宣言外のエフェクトを発火させるとコンパイルエラー（`unexpected effect '...'`）になります。一方、呼び出し側ではより狭いエフェクト契約（`/ {}` や `/ { Log }`）の関数をより広い文脈（`/ { Log, Db | r }`）からボイラープレートなしで自然に呼び出せます。

---

## 第 2 原則 — 100% WIT のみの外部境界と Pure Rowa コンポーネント合成

Rowa には **`extern fn` も `extern effect` も、コンパイラ組み込みのハードコードされたホスト I/O エフェクトも存在しません**。

- Rowa と外部世界（OS、CLI、ファイルシステム、クロック、ソケット、HTTP、ホストプラグイン、他コンポーネント）とのあらゆる境界は、`wit/deps/` に同梱された標準 WASI 0.3（`wasi:*@0.3.0`）を含む **標準 `.wit`（WebAssembly Interface Types）ファイル**で宣言されなければなりません。
- コンパイラは `world` 宣言がある場合は標準準拠の WebAssembly Component（`\0asm\x0d\0\x01\0`）を、ない場合は独立した Pure Core Wasm 3.0 モジュールを直接出力します。さらに `./bin/rowac compose` により、外部の Rust 製ツール（`wac` 等）や JS グルーに一切依存せず、WIT `resource` の名目同一性（`(type (eq ...))`）を保ったまま複数のコンポーネント（例：`middleware.wasm` + `server.wasm`）を Pure Rowa で合成します。

---

## 第 3 原則 — WIT ⇄ Rowa の完全な対称双対性

WIT の構成要素と Rowa の言語要素は、コード生成ラッパーを一切挟まず **1 対 1 の双対** として対応します。

- **WIT `import interface foo-bar`** $\iff$ **Rowa `effect FooBar`**
  - 操作は直接スタイル（`FooBar.doWork(x)`）で呼び出され、呼び出し元のエフェクト行（`/ { FooBar | e }`）で追跡されます。そのため **ホストランタイムが一切ない純粋単体テストで、通常の `handle { ... } with { FooBar.doWork(x) => resume(...) }` によって 100% モック差し替え可能**です。
- **WIT `export interface run`** $\iff$ **Rowa `pub impl Run { fn run() -> ... }`**
  - エクスポートする WIT インターフェースの実装は `pub impl <InterfaceName> { ... }` で書きます。`wasi:http/middleware@0.3.0` のように、同じ `Handler` インターフェースを同時に `import`（下流呼び出し `Handler.handle_(req)`）しつつ `export`（`pub impl Handler`）することも自然に可能です。
- **WIT トップレベル `export foo: func(...)`** $\iff$ **Rowa `pub fn foo(...)`**。
- **値・型の 1 対 1 対応**:
  - `bool` $\iff$ `Bool`、`s8..u32` / `char` $\iff$ `Int`、`s64` / `u64` $\iff$ `Int64`、`f32` / `f64` $\iff$ `Float`、`string` $\iff$ `String`。
  - `list<u8>` $\iff$ `Bytes`、`list<t>`（$t \neq \text{u8}$）$\iff$ `Array<t>`。
  - `record { ... }` $\iff$ 構造的レコード `{ ... }`、`tuple<a, b>` $\iff$ `(a, b)`、`flags { a, b }` $\iff$ `{ a: Bool, b: Bool }`。
  - `variant` / `enum` $\iff$ `enum`（Maranget アルゴリズムによる網羅性検査付き）。
  - `option<t>` $\iff$ `Opt<t>`、`result<t, e>` $\iff$ `Result<t, e>`（異なるエラー型の合成や `future<result<...>>` のネストを壊さないよう常に値型 `Result` に 1 対 1 対応し、`.orFail()` で `Fail<e>` エフェクトへ自在に橋渡し可能）。
  - `resource r` / `borrow<r>` $\iff$ リソースメソッドを備えた名目ハンドル型 `R`（ゼロホストテスト用の `MockR(Int)` コンストラクタを自動併設）。

---

## 第 4 原則 — 特別な `main` 関数も `main.rowa` ファイルも作らない

Rowa は `main` という関数名も `main.rowa` というファイル名も特別扱いしません。すべての `.rowa` ファイルは次の 2 種類のいずれかです：

1. **純粋モジュール（`world` ヘッダなし）**: 再利用可能な型・トレイト・エフェクト・エフェクト多相関数を定義し、どこからでも `import` でき、インメモリで純粋テストできます。
2. **コンポーネントルート（先頭に `world "<wit-world>"` を宣言）**: そのファイルがビルドされる WIT `world` 契約（`cli.rowa`、`server.rowa`、`middleware.rowa` など）を宣言します。
   - `world` が要求するすべての `export` を実装しなければなりません（`pub impl <Interface>` / `pub fn`）。
   - コンポーネント境界に残る未処理エフェクトは、`world` が `import` しているインターフェース（または `Async`）に属していなければなりません。内部エフェクトやリージョン状態 `St`、並行スコープ `AsyncScope` の漏洩はすべてコンパイルエラーとなります。
   - `world "..."` はコンポーネント境界の契約のみを定め、暗黙に識別子をスコープへ流し込むことは決してありません。

---

## 第 5 原則 — 単一の明示的 `import` 構文（`import { A, B as C } from "..."`）

`.rowa` モジュールからのインポートも `.wit` パッケージ／インターフェースからのインポートも、**完全に同一の 1 つの構文**だけを使います：

```rowa
import { Environment, Stdout, Run } from "wasi:cli@0.3.0"
import { Descriptor, ErrorCode as FsError } from "wasi:filesystem/types@0.3.0"
import { Result, OkVal, ErrVal, tryResult } from "std/result"
import { Show, Eq } from "std/traits"
```

- **禁止**: ワイルドカードインポート（`import "..."`、`import * from "..."`）や名前空間一括インポート（`import X from "..."`）。
- **ドットメソッド（`x.foo()`）の可視性ルール**:
  1. 組み込みプリミティブ型（`Int`, `Int64`, `Float`, `String`, `Array`, `Bytes`, `Stream`, `Future`, `AsyncScope`, `Task`）の標準固有メソッドは常に利用可能です。
  2. 名目型／型エイリアスに対する固有 `impl` メソッドはその型とともに移動します。
  3. トレイトメソッド（`.show()`, `.eq()`, `.cmp()`）は、対象トレイトを明示的にインポート（`import { Show } from "std/traits"`）したファイルでのみ有効になります。
- 名前の衝突を黙ってシャドーイングすることは禁止されており、`as` で改名しない重複インポートは常にコンパイルエラーです。

---

## 第 6 原則 — 関数の色（Function Coloring）のない WASI 0.3 構造化並行と 1-Shot ファイバ線形性

Rowa は（廃止予定の `wasi:io/poll` を持つ WASI 0.2 を飛び越え）**WASI 0.3（`@0.3.0`）** を直接ターゲットとします。

- **WIT `async func`**: `async`/`await` 構文なしで **直接スタイル**（`Handler.handle_(req)`）で呼び出します。中断可能性はエフェクト行で型追跡され、選択的 CPS 変換エンジンによって WASI 0.3 のスタックレス非同期 Canonical ABI（`callback` + `waitable-set` + `task.return`）へコンパイルされます。
- **Rank-2 構造化並行（`asyncScope`, `AsyncScope<h>`, `Task<h, a>`）**:
  - `asyncScope(fn(s) => ...)` は Rank-2 の幽霊リージョン型変数 `h`（`(∀ h. AsyncScope<h> -> a) -> a`）を導入します。`AsyncScope<h>` や `Task<h, a>` ハンドルがスコープ外へ脱出することは型レベルで不可能であり、スコープ終了時に未待機のタスクは自動的にキャンセル（`subtask.cancel async`）されます。
  - `std/async` の並行コンビネータ（`both`, `both3`, `all`, `parMap`, `race`, `raceEither`）は、WASI 0.3 実機上では `waitable-set` で多重化並行実行され、純粋 Core Wasm や `handle` モックテスト内ではホスト不要の決定論的実行へ自動的に縮退します。
- **静的 1-Shot ファイバ線形性（`SpawnSafe`、`Rowa/Soundness.lean` で形式証明済み）**:
  - `s.spawn(...)` や `asyncSpawnBg(...)` は子ファイバの完了継続を親の継続から切り離します。
  - したがって、**`spawn` 境界を跨いで外側のハンドラが捕捉できるのは「厳密な 1-shot 末尾再開ハンドラ（かつハンドラ節自身が発火する委譲エフェクトもすべて 1-shot）」のみ**です。0-shot 中断（`Fail` / `tryResult`）、非末尾ラップ、multi-shot（`Amb`）ハンドラを `spawn` の外側から跨いで捕捉しようとするとコンパイル時に静的に棄却され、各タスク内部で健全にハンドリングすることが強制されます。
- **`Future<t>` & `Stream<t>`**: WASI 0.3 の第一級型付き非同期ハンドルであり、コンポーネント境界を跨ぐゼロコピーのハンドル転送（ストリーミング HTTP ミドルウェア等）を直接サポートします。

---

## 第 7 原則 — 決定論的セルフホスティング不動点と機械検証された健全性

- Rowa のコンパイラ・コンポーネントリンカ（`rowac compose`）・フォーマッタ（`rowac fmt`）・Language Server（`rowac lsp`）はすべて `src/**/*.rowa` にて 100% Rowa 自身で記述され、WASI 0.3 ネイティブコンポーネントとして動作します。
- すべての変更は以下の 3 条件を常に満たさなければなりません：
  1. **3-Stage 決定論的不動点**: `stage2.wasm == stage3.wasm`（SHA-256 ビット完全一致）。
  2. **Lean 4 形式証明の無欠性**: `Rowa/Soundness.lean` が `sorry` ゼロで `lake build Rowa.Soundness` を通過すること。
  3. **コード品質と全 E2E 検証**: `./bin/rowac fmt --check` および全単体・静的棄却・Wasmtime P3・`compose`・LSP テストをすべて通過すること。
