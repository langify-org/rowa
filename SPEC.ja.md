# Rowa 型システム・エフェクトエンジン・WASI 0.3 コンパイラ仕様書

> English edition: [`SPEC.md`](./SPEC.md) | 言語設計憲法（7 原則）: [`PHILOSOPHY.ja.md`](./PHILOSOPHY.ja.md) / [`PHILOSOPHY.md`](./PHILOSOPHY.md)

本書は、100% Rowa 自身で書かれたセルフホストコンパイラ（`src/**/*.rowa`）と、Lean 4 による機械検証証明（`Rowa/Soundness.lean`）の内部仕様・理論的仕組みを、具体例とともに体系的に解説した技術仕様書です。

---

## 1. スコープ付き行多相（Scoped Row Polymorphism）と明示的エフェクト契約

Rowa では「レコードのフィールド集合」「開放バリアントのタグ集合」「関数が発火しうるエフェクト集合」の 3 つすべてを、同一のデータ構造 `Row` で表現します。

```text
Row ::= REmpty                      // 空の行 `{}`
      | RVar(r)                     // 未確定の行変数 `r`（多相・拡張可能な末尾）
      | RExtend(label, Payload, Row) // ラベル 1 個の拡張 `{ label: Payload | tail }`
```

Rémy 流の行単一化（`rewriteRow`）により、異なるラベル同士は順序無関係に交換でき（`{ Log, Db | r } ≡ { Db, Log | r }`）、同じラベルが重なった場合は内側のスコープが外側を安全にシャドーイングします。

### 1.1 関数のエフェクト契約（`/ {}`, `/ { E }`, `/ { E | r }`）と自動 Sub-effecting

関数宣言 `fn name(...) -> RetTy` のエフェクト行には 3 つの書き方があります：

1. **省略（多相推論）**: `fn map(xs, f)` のように `/ ...` を省略すると、コンパイラが本体から最小の開放行 `/ { ... | r }` を自動推論します。
2. **閉じたエフェクト契約（`/ {}` または `/ { Log, Db }`）**: 行の末尾を `REmpty` に固定します。
   - たとえば `fn calc(x: Int) -> Int / {}` の中でうっかり `Log.info("hi")` を呼ぶと、`RExtend("Log", ...)` と `REmpty` の単一化が失敗し、**`unexpected effect 'Log'`** としてコンパイル時に即座に弾かれます。
3. **開いたエフェクト契約（`/ { Async | r }`）**: 自身が使う `Async` を明示しつつ、高階関数として受け取ったクロージャのエフェクト `r` をそのまま呼び出し元へ透過させます。
4. **呼び出し側の自動 Sub-effecting**: `/ {}`（純粋）や `/ { Log }` の狭い契約を持つ関数は、`/ { Log, Db, Async }` のような広い文脈の関数から変換コードなしでそのまま呼び出せます。

### 1.2 Leijen のスラック行変数除去（Slack Elimination）

Hindley-Milner（HM）行推論の素朴な一般化では、注釈なしの純粋関数 `fn add(x: Int, y: Int) { x + y }` にも一旦 `∀ r. (Int, Int) -> Int / r` という「使われていない行変数 `r`（スラック）」が付きます。
Rowa はコード生成の前段（`src/codegen/cps.rowa`）で **Leijen のスラック除去**を実行します：
- 引数型にも戻り値型にも相互再帰 SCC にも現れない行変数 `r` は数学的に `REmpty` と同型（`(∀ r. A -> B / { E | r }) ≅ (A -> B / { E })`）であるため、すべて `REmpty` に閉じます。
- これにより、呼び出し元が `Async` や multi-shot エフェクトを持っていても、呼び出される純粋関数には一切伝染せず、オーバーヘッドゼロの通常 Wasm 関数になります。

---

## 2. 2 層のエフェクト意味論：「May-Accept 上界」と「Actually-Performs 下界」

今回の並行・multi-shot 研究で明らかになった最も重要なコンパイラ設計原理が、**「エフェクト情報には役割の異なる 2 つの層がある」** という事実です。

| 層 | コンパイラ内部表現 | 数学的な意味 | 用途 |
|---|---|---|---|
| **第 1 層：HM エフェクト行（`effRow: Row`）** | `TArrow(params, ret, effRow)` | **受け入れ可能な文脈の上界（May-Accept）**（周囲の文脈から単一化されたスラックを含む） | 型安全性、未処理エフェクトの漏洩防止、Evidence 渡し、Sub-effecting |
| **第 2 層：実効エフェクトフロー（`CallableSummary`）** | `{ effs, paramIdxs }` + `Scheme.{ spawnEffs, spawnParamIdxs, forbidSpawnArgs }` | **実際に発火するエフェクトの下界（Actually-Performs）**（HM スラック汚染を一切受けない実発火集合） | `spawn` ファイバ境界を越える非線形ハンドラの静的検査（モジュール・高階関数横断） |

### なぜ 2 層に分けないと破綻するのか？（具体例）

次のプログラムは **100% 健全** です（`Amb.flip()` は `parMap` に突入する**前**に完了しており、`parMap` が並列実行する各タスクの中身はただの四則演算だからです）：

```rowa
handle {
  let flag = Amb.flip()
  parMap([1, 2, 3], fn(x) => if flag { x * 10 } else { x })
} with {
  Amb.flip() => resume(true).concat(resume(false))
}
```

ところが第 1 層（HM 単一化後の型）だけを見ると、`handle` ブロック内の現在のエフェクト行に `Amb` が入っているため、双方向単一化によって `fn(x) => ...` の開放スラック末尾にも `Amb` が流し込まれ、見かけ上の型が `(Int) -> Int / { Amb, ... }` になってしまいます。第 1 層だけで `spawn` 検査を行うと、この健全なコードを誤ってエラーにしてしまいます。

そこで Rowa の第 2 層（`src/infer/spawn_check.rowa`）は、型付き AST から **実際に `perform` される操作と高階引数呼び出しの要約** を関数 `Scheme` ごとに計算します：
- `parMap(xs, f)` の要約：`spawnParamIdxs = [1]`（「第 1 引数 `f` を別ファイバに `spawn` して実行する関数である」）
- `tryResult(f)` の要約：`forbidSpawnArgs = [{ paramIdx: 0, effs: ["Fail"] }]`（「第 0 引数 `f` を非線形な `Fail` ハンドラで囲んで実行する関数である」）

これにより、別モジュールに定義された高階関数を組み合わせても、以下の判定が **誤爆ゼロ・見逃しゼロ** で静的に決まります：
- `let flag = Amb.flip(); parMap([1, 2], fn(x) => x + 1)` $\implies$ **OK**（`fn(x) => x + 1` の実効エフェクトは空 `{}`）
- `parMap([1, 2], fn(x) => tryResult(fn() => Fail.fail("ok")))` $\implies$ **OK**（`Fail` は各 `spawn` タスクの**内側**で `Result` に閉じている）
- `tryResult(fn() => parMap([1, 2], fn(x) => Fail.fail("boom")))` $\implies$ **コンパイルエラー！**（`Fail` が `parMap` の `spawn` 境界を外側へ跨いでいる）

---

## 3. Rank-2 構造化並行と 1-Shot ファイバ線形性（`SpawnSafe`）

### 3.1 Rank-2 リージョン隔離（`asyncScope`）

Haskell の `runST` と同じ Rank-2 多相型により、並行スコープとタスクの寿命をコンパイル時に完全管理します：

```text
asyncScope : ∀ a, r. (∀ h. (AsyncScope<h>) -> a / { AsyncScope<h> | r }) -> a / r
```

- スコープに入るたびに新鮮な幽霊リージョン型 `TRegion(h)` が生成されます。
- `Task<h, a>` や `AsyncScope<h>`（および `AsyncScope<h>` エフェクトを要求するクロージャ）が戻り値 `a` や外部変数に紛れ込むと、コンパイル時に **`region-scoped 'Task' or 'AsyncScope' cannot escape 'asyncScope'`** として弾かれます（`Rowa/Soundness.lean` の定理 `asyncScope_region_non_escape`）。
- スコープを抜ける瞬間、未完了の子タスクには自動的に WASI 0.3 の `subtask.cancel async` が発行され、孤児ファイバ（Orphan Fiber）が絶対に残りません。

### 3.2 なぜ Multi-Shot や中断ハンドラは `spawn` を跨げないのか？

`let t = s.spawn(thunk)` を実行した瞬間、プログラムの継続（これから先の計算）は **2 つに分裂** します：
1. **親の継続 `k_parent : Task<h, a> -> R`**: `Task` ハンドルを受け取ってすぐ次の行へ進む継続。
2. **子ファイバの完了継続 `k_task_done : a -> EventCode`**: 子ファイバが終わったときに 1 回だけ `Task` セルへ結果を書き込み、`waitable-set` で待っている親を起こす継続。

もし `s.spawn` の**外側**に置かれた `handle { ... } with { E.op(x) => clause }` が、子ファイバ内の `E.op` を捕捉すると、ハンドラに渡される `resume` は `k_parent` ではなく **`k_task_done`** です：
- **厳密な 1-Shot 末尾再開ハンドラ**（すべての分岐の末尾が `resume(v)` で終わる DI・ログ・WASI クロックモック等）：`k_task_done` をその場でちょうど 1 回だけ再開するため、直接実行モードでも WASI 0.3 非同期 CPS モードでも **100% 健全** に動作します。
- **0-Shot 中断（`Fail`）・非末尾ラップ（`resume(v) + 1`）・Multi-Shot（`resume(true).concat(resume(false))`）**：子ファイバを放置して親継続を乗っ取ったり、1 回しか書き込めない `Task` セルに 2 回書き込んで `EventCode` 整数を配列にキャストしようとして破綻するため、**コンパイル時に静的棄却**します。
- **第 2 階ハンドラ委譲の罠（Lean 4 証明で発見）**：
  内側のハンドラ `Clock.tick() => { let b = Amb.flip(); resume(...) }` 自体は 1-shot 末尾再開であっても、`Clock.tick()` が子ファイバ内で呼ばれた場合、**このハンドラ節自体が子ファイバの継続上で走る**ため、節の中で呼んだ `Amb.flip()` もまた `spawn` 境界を跨ぐことになります。Rowa のチェッカはこの第 2 階委譲も追跡して静的に弾きます（`Rowa/Soundness.lean` の `SpawnSafe.append` および `control_effect_never_crosses_spawn`）。

---

## 4. 3 段階のエフェクト・コンパイル戦略

Rowa は、たった 1 つの構文 `handle { body } with { ... }` を、ハンドラの性質に応じて **3 段階の最速な Wasm 3.0 表現** に自動でコンパイルし分けます：

| ティア | ハンドラの形 | 生成される Wasm 3.0 コード | 実行コスト |
|---|---|---|---|
| **Tier 1: 末尾再開（Tail-Resumptive）** | 全節が末尾 `resume(val)` で終わる（DI、`Reader`、WASI モック等） | WasmGC の証拠構造体（`$EvStruct`）を隠し引数で渡し、`resume(val)` は単なる関数からの `return` になる | ほぼゼロ（関数ポインタ呼び出し `call_ref` のみ、スタック巻き戻し・CPS 確保ゼロ） |
| **Tier 2: 0-Shot 中断（Aborting）** | `resume` を呼ばず脱出する（`Fail<e>`, `tryOpt`, `tryResult`） | Core Wasm 3.0 ネイティブ例外命令（`tag` + `throw` + `try_table (catch ...)`） | 正常系コストゼロ、異常系も Wasm VM ネイティブの高速アンワインド |
| **Tier 3: Deep / Multi-Shot & WASI 0.3 Async** | 非末尾 `resume`、複数回 `resume`、または WASI 0.3 非同期 I/O 中断を含む箇所 | **選択的 CPS 変換**（`exprCanPerformDeep` が真の部分式のみ）+ Danvy-Filinski 可変プロンプトセル | Deep / Async エフェクトを実際に起こしうる式だけが継続クロージャを確保 |

---

## 5. Persistent Append-Owning Slice（WasmGC 配列の $O(1)$ 永続スライス表現）

WasmGC の生配列 `(array (mut T))` は固定長でスライス機能を持ちません。Rowa は **100% 純粋な不変配列セマンティクス（エイリアス分岐および multi-shot 継続での複数回再開に対する安全性）** を一切妥協せず `arrPush` を $O(1)$ 償却にするため、`Array<T>` を次の 3 構造体で表現します（`src/codegen/layout.rowa`）：

```wasm
(type $RawArr<T>  (array (mut <elemVt>)))
(type $BackBuf<T> (struct (field $used (mut i32)) (field $raw (ref null $RawArr<T>))))
(type $ArrView<T> (struct (field $len i32)        (field $buf (ref null $BackBuf<T>))))
```

- **Write-Once プレフィックス不変条件**: `$BackBuf.$raw` の `0 ..< $used` の範囲は **一度書き込まれたら二度と上書きされません**。
- **フロンティア唯一所有権（`v.$len == v.$buf.$used`）**:
  `arrPush(v, x)` 時点で `v.$len == v.$buf.$used` かつ容量に空きがあれば、`v` が追記フロンティアの唯一所有者です。`$raw[v.$len] := x` と `$used := v.$len + 1` をその場で更新し、新しい `$ArrView(v.$len + 1, v.$buf)` を **$O(1)$（コピーなし）** で返します。古いエイリアス `v_old` は `0 ..< v_old.$len` しか読まないため一切影響を受けません。
- **自動フォーク**: 古いエイリアス `v_old`（または multi-shot `resume` の 2 周目！）から再度 `arrPush` された場合は `v_old.$len < $buf.$used` となるため、自動的に `max(8, 2 * len)` 容量の新バッファへ `array.copy` して安全に分岐します。参照カウントは一切不要です。

---

## 6. Pure Rowa コンポーネントリンカ（`rowac compose`）とゼロコピー HTTP ミドルウェア

### 6.1 WIT `resource` の名目同一性（`(type (eq ...))`）の解決

WebAssembly Component Model（`\0asm\x0d\0\x01\0`）では、`request` や `response` といった WIT `resource` は名目型（生成元が同じでないと別型扱い）です。`middleware.wasm`（上流）と `server.wasm`（下流）を合成するとき：
1. Rowa がビルドする全コンポーネントは、エクスポートするインターフェースインスタンス（Section 5）に、関数（`sort = 0x01`）だけでなく `use` している WIT リソース・型（`sort = 0x03`）も再エクスポートします。
2. `rowac compose`（`src/codegen/compose.rowa`）は両バイナリの Section 6/7/10/11 を直接走査し、**両コンポーネントが実際に使っている WIT 関数名の最小合併（union）** だけを持つ共有ホストインポートを生成します。その単一のホスト `wasi:http/types@0.3.0` インスタンスを下流・上流の双方に注入してから、下流の `wasi:http/handler@0.3.0` を上流のインポートへ結線します。
3. これにより、`server` と `middleware` の間で `request` / `response` リソースの同一性 `(type (eq ...))` が完全に証明され、`wasm-tools validate --features all` と `wasmtime serve -S p3=y` をそのまま通過します。

### 6.2 ゼロコピー・ストリーミング HTTP ミドルウェア

WASI 0.3 の `Response` はヘッダ（`Fields`）とボディストリーム（`Stream<u8>`）・トレーラ（`Future`）が分離されています。`std/http.withResponseHeaders` はヘッダだけをクローンして書き換えたあと、下流レスポンスから `Response.consumeBody` で取り出した `Stream<u8>` と `Future` ハンドルを **1 バイトも読み出さずにそのまま新しい `Response.new` に引き渡す** ため、巨大レスポンスでもメモリコピーゼロでストリーミング中継されます。

---

## 7. 代数的エフェクトによる LSP 型駆動補完アーキテクチャ

Rowa コンパイラ自身が「ファイル読み込み＝`Fs` エフェクト」「型・構文エラー報告＝`Diag` エフェクト」「推論状態・Span 型記録＝`St` エフェクト」として設計されているため、LSP サーバ（`src/tools/lsp.rowa`）は専用パーサや別系統の IDE 用型推論器を持ちません：
1. エディタ上の未保存バッファを `Fs.tryReadFile` ハンドラでインメモリ差し替え。
2. 入力途中の `u.` や `Emit.` の末尾ドットを一時的に空白 / `()` でパッチして構文を通す。
3. 関数の戻り値型がまだ合っていなくても、`u` の推論完了直後に飛ぶ `Diag.raise` をハンドラで捕捉し、その時点までに `st.spanTypes` に蓄積された全式の推論型を `zonk` して回収することで、壊れたバッファ上でも正確なドット補完を実現します。

---

## 8. Lean 4 形式証明との対応表（`Rowa/Soundness.lean`）

| コンパイラの保証 | 実装モジュール | Lean 4 機械検証定理（1,509 行・`0 sorry`） |
|---|---|---|
| 1-shot / 0-shot / 2-shot ハンドラと `asyncScope`/`spawn`/`await` の型・エフェクト保存 | `src/infer/types.rowa`, `src/infer/infer.rowa` | `preservation`, `steps_preservation` |
| 未処理エフェクト行の厳密追跡つき進行定理 | `src/infer/infer.rowa` | `progress_with_effects`, `pure_effect_safety` |
| 純粋プログラム（`/ {}`）の多ステップ無停止・エフェクト安全性 | `src/infer/infer.rowa` | `effect_soundness` |
| 非線形エフェクト（`Fail`, `Amb`, 第 2 階委譲）が `spawn` 境界を絶対に跨がないこと | `src/infer/spawn_check.rowa` | `control_effect_never_crosses_spawn` |
| Rank-2 `AsyncScope<h>` / `Task<h, τ>` ハンドルが `asyncScope` 外へ絶対に漏洩しないこと | `src/infer/infer.rowa` | `asyncScope_region_non_escape` |
