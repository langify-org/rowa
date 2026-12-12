# 標準ライブラリ

> English: [`stdlib.md`](./stdlib.md) | 基底思想: [`../PHILOSOPHY.ja.md`](../PHILOSOPHY.ja.md) | ツールと実行境界: [`tooling.ja.md`](./tooling.ja.md)

標準ライブラリ `packages/std/`（`"std"`）の採択境界（厳格ミニマル原則）、層構造、および不変条件を定義する。

## 不変の核

### 単一利用の最小組み込みと特権ゼロ

`std/` をコンパイラの特権領域ではなく、最小限の Wasm 命令ラッパの上に構築された通常の純 Rowa コードとして構成する。

- `std/` 外のユーザー空間にはコンパイラ組み込みを一切露出せず、すべての標準機能を明示モジュール境界から提供する。
- コンパイラ組み込みは WebAssembly 3.0 / WasmGC 命令（`__wasm_*`）、Component Model Canonical ABI（`__cm_*`）、および Rank-2 リージョン・ファイバ境界（`__rt_*`）との最小 1 対 1 プリミティブに限定し、`std/` 全体で各命令を厳密に 1 回のみ呼び出すことを機械検査する。
- 高水準操作や償却計算量（永続配列の追記・連結など）のために専用組み込みを増やさず、純 Rowa の参照実装と関数名非依存のバックエンド最適化によって仕様の単純さと実行速度を両立する。

### 決定論的全体順序への一本化

値比較・整形の基本トレイトと連想コレクションを単一の決定論的モデルに統一する。

- 基本比較・整形トレイト（`Eq`・`PartialOrd`・`Ord`・`Display`・`Debug`）と純粋（`/ {}`）演算子トレイト（`Add`・`Sub`・`Mul`・`Div`・`Rem`・`Neg`・`Not`・`BitAnd`・`BitOr`・`BitXor`・`Shl`・`Shr`・`UShr`・`Semigroup`）を備え、`Hash` トレイトおよびシード管理や衝突劣化を伴うハッシュコンテナを `std/` に持たない。
- 辞書・集合（`Map`・`Set`）を構造的 `Ord` 自動導出と直交する永続平衡木に一本化し、純粋性（`/ {}`）・挿入順非依存の完全決定論・最悪 `O(log N)` 計算量（HashDoS 耐性）を同時に保証する。バッチ構築・部分更新には専用組み込みを増やさず、`runSt` と `<h>(...) -> ...` 上の Copy-on-Write 一時ビルダ（`Map.build` / `edit`, `Set.build` / `edit`）を純 Rowa で提供する。
- IEEE 754 `NaN` により推移律を満たさない `Float` には `Ord` を実装せず（比較演算子 `<`, `<=`, `>`, `>=` は `PartialOrd` で提供）、平衡木の不変条件破壊を型で防いだ上でビット表現上の全順序 `Float.totalCmp` を別メソッドとして提供する。

### 凍結標準と WIT 1 対 1 境界

「迷うものは `std/` に入れない」という厳格ミニマル基準に基づき、採択対象を仕様が凍結された基礎層と同梱 WIT の薄い露出のみに限定する。

- 純粋符号化・暗号層（`encoding/`・`crypto/`）は、RFC / FIPS / IEEE 等でテストベクタまでビット単位に固定された普遍仕様（UTF-8・JSON・Base16・Base64・ARX 対称暗号とハッシュ）のみを採択し、用途別のポリシーが絡む仕様（WHATWG URL・TOML・テンプレート・フレームワーク等）を含めない。
- 信頼境界を跨ぐ入力変換（数値 `tryParse`・RFC 3629 `Bytes.tryToStr`・正規 Base64 デコード・上限付き HTTP ボディ読取）は暗黙の切り詰めや既定値フォールバックを行わず、失敗を `Opt` / `Result` として型に露出する。
- 外部境界層（`wasi/`）は同梱 `.wit`（WASI 0.3 標準パッケージ）の能力を過不足なく薄く露出する層に徹し、外部リソースの確実な解放も専用構文（`try/finally`）を増やさず `control/` のエフェクトコンビネータ（`bracket` / `ensuring`）で担う。
- `crypto/` は秘密依存の分岐やテーブル参照を持たない ARX アルゴリズムとブランチレス比較（`ctEq`）で構成する一方、Wasm JIT 後の機械語レベルの定数時間性および WasmGC ヒープ上の完全消去（zeroize）は主張しない。

### 単方向階層とオンデマンド読み込み

`std/` 内部を非巡回の層に分割し、標準ライブラリの充実が未使用コードのコストにならない構造を保つ。

- `trait -> control -> prim -> collections -> {encoding, verify} -> crypto -> wasi` の単方向 DAG を維持し、逆方向参照を持たない。Layer 5 の `verify.rowa` は組み込みと WASI に依存しない純 Rowa の選択列エンジンであり、`encoding/` と同じく Layer 1–4 のみを参照する。
- 各モジュールの振る舞い契約は同階層の `*.spec.rowa`（`collections/{byteseq,deque,map,set}.spec.rowa`・`encoding/{hex,base64,json}.spec.rowa`・`crypto/{subtle,sha256,hmac,hkdf,chacha20poly1305}.spec.rowa`）に素朴参照定義と `law_*` 法則として置き、本番ビルドの import 木には含めない。spec は同じ層規則に従うため、Layer 4 の spec は `verify.rowa` を import せず、生成器と縮小は `rowac verify` が合成する検証ハーネス側が担う。
- `"std"` 入口は普遍的な基本型・制御・並行ファイバ・不透明コレクション（`ByteSeq`・`Deque`・`Map`・`Set` の内部表現は非公開）のみを再エクスポートし、`verify`・`encoding/*`・`crypto/*`・`wasi/*` は明示 `import` 時にのみ読み込まれるオンデマンド構成とする。

## 公開モジュール一覧

| import パス | 提供する公開境界 |
|---|---|
| `"std"` | 基本・演算子トレイト（`Eq`, `PartialOrd`, `Ord`, `Display`, `Debug`, `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Neg`, `Not`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr`, `UShr`, `Semigroup`）、文字判定、制御・局所状態（`Opt`, `Result`, `Fail`, `Step`, `loop`, `Break`, `runSt`, `State`, `Reader`, `bracket`, `ensuring`）、不透明コレクション（`ByteSeq`, `Deque`, `Map`, `MapBuilder`, `Set`, `SetBuilder`）、構造化並行コンビネータ（`asyncScope`, `parMap`, `race` 等） |
| `"std/verify"` | 選択列（Choice-Stream）検証エンジン。`Gen` エフェクト（`choose`, `size`, `reject`）と `assume`・`withSize`・`withSeed`（64 ビット SplitMix64）、全 0 テープが最小値へ写る生成器（`genBool`, `genRange`, `genIntRange`, `genSmallKey`, `genInt`, `genInt64`, `genFloat`, `genAsciiString`, `genBytes`, `genOpt`, `genResult`, `genArray`）、小規模網羅 -> 乱択 -> shortlex 縮小の判定器（`checkGenEquiv`, `checkProp`, `checkDiff`） |
| `"std/encoding/hex"` | RFC 4648 Base16 符号化・復号（`hexEncode`, `hexEncodeUpper`, `hexDecode`） |
| `"std/encoding/base64"` | RFC 4648 標準 / URL-safe Base64 符号化と正規パディング検査付き復号 |
| `"std/encoding/json"` | RFC 8259 厳格 JSON AST（`Json`, `JsonEntry`）・解析・直列化 |
| `"std/crypto/subtle"` | 長さ以外の秘密依存分岐を持たないバイト列比較（`ctEq`） |
| `"std/crypto/sha256"` | FIPS 180-4 SHA-256（`sha256`, `sha256Hex`） |
| `"std/crypto/hmac"` | RFC 2104 HMAC-SHA256（`hmacSha256`, `verifyHmacSha256`） |
| `"std/crypto/hkdf"` | RFC 5869 HKDF-SHA256（`hkdfExtractSha256`, `hkdfExpandSha256`, `hkdfSha256`） |
| `"std/crypto/chacha20poly1305"` | RFC 8439 ChaCha20-Poly1305 および XChaCha20-Poly1305 AEAD |
| `"std/wasi"` | WASI 0.3 基本ホスト境界（`cli`, `clocks`, `random`, `fs`）の一括入口 |
| `"std/wasi/http"` | WASI 0.3 HTTP クライアント・サーバ・ストリーミングボディ補助 |
| `"std/wasi/sockets"` | WASI 0.3 IPv4/IPv6 アドレス・DNS 解決・TCP/UDP ストリーム補助 |
| `"std/wasi/mock"` | ホスト権限ゼロで WASI 0.3 エフェクトを純粋解釈する決定論的仮想化・故障注入ハンドラ（個別サブモジュール `"std/wasi/mock/{clocks_random,cli_fs,http,sockets}"` も公開） |

## 進化させる表層

不変の核を損なわない範囲で、実践の摩擦に応じて整理・更新する領域。

- **メソッド語彙とサブモジュール粒度**: 各型が提供する補助メソッド名、引数順、および `std/` 配下のファイル分割
- **純粋データ構造の内部表現**: 永続平衡木・両端キュー（`Deque`）・バイトロープ（`ByteSeq`）・数値／文字変換のアルゴリズム細部
- **WASI 0.3 追従と仮想化補助**: WASI 標準の更新に伴う薄いラッパ API および `std/wasi/mock` の決定論的テスト補助
