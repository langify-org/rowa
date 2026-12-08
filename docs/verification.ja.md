# 検証と信頼境界

> English: [`verification.md`](./verification.md) | 基底思想: [`../PHILOSOPHY.ja.md`](../PHILOSOPHY.ja.md) | 型固定マニフェスト: [`../proof/Boundary.lean`](../proof/Boundary.lean)

Rowa において Lean 4 で機械証明される定理、コンパイルごとに Core IR で再検証される性質、および信頼基底（TCB: Trusted Computing Base）に残る境界を [`proof/Boundary.lean`](../proof/Boundary.lean) の型定義と 1 対 1 で対応づけて定義する。

## 証明される体系

### 計算体系と並行実行

Scoped Row Polymorphism・深層ハンドラ・Rank-2 リージョン（`St<h>`, `AsyncScope<h>`）を備える核計算 `CoreExpr` に対し、以下を `0 sorry` で証明している。

- `Boundary.theorem_preservation` / `Boundary.theorem_progress`: 単一ステップ評価における型保存と、閉じた式が「値・簡約遷移・宣言済みエフェクト送出・活性リージョン簡約」のいずれかに必ず進行することの保証
- `Boundary.theorem_pure_effect_safety` / `Boundary.theorem_spawn_isolation`: 純粋エフェクト行 `/ {}` の下での未処理エフェクト不在と、非携帯 `.control` エフェクト（0-shot 中断・multi-shot 継続捕捉）が `spawn` ファイバ境界を決して越えないことの保証
- `Boundary.theorem_region_isolation`: `RegionFreeTy` を満たす閉じた値および返却クロージャに、`St<h>` や `AsyncScope<h>` の内部ハンドルが一切漏洩しないことの保証
- `Boundary.theorem_config_preservation` / `Boundary.theorem_config_progress` / `Boundary.theorem_effect_soundness`: 非決定論的な並行ファイバ実行（`ConfigSteps`）全体における構成の型保存、`awaitTask` / ナーサリ合流のデッドロック不在、および退役済みリージョンへの Use-After-Scope 障害不在

### 実行可能カーネル検査器

メタ理論上の導出規則 `HasType` を、実際のコンパイラ出力に適用可能な全停止・決定可能検査器へ接続している。

- `Boundary.theorem_row_equiv_sound` / `Boundary.theorem_row_sub_sound`: Leijen スコープ付き行置換同値判定（`checkTyEquiv`）および部分エフェクト行包含判定（`checkRowSub`）がそれぞれ `TyEquiv` と `RowSub` を導くことの健全性定理
- `Boundary.theorem_kernel_checker_sound` / `Boundary.theorem_certified_effect_soundness`: 実行可能検査器 `checkCalculusExpr` が `.ok τ` を返すすべての `AnnotatedExpr` が `HasType` を満たし、並行実行全体の健全性定理へ直結することの保証

## ゼロトラスト翻訳検証

### コンパイラ注釈の非信頼化

検証器 `Boundary.translationValidator`（`rowa-certify`）は、`rowac dump-core` が出力した全関数（セルフホストコンパイラ自身の全関数を含む）について、式ノードに付与されたコンパイラの型注釈を信頼せずゼロから再検証する。

- `Boundary.pureCoercion`: `CoreExpr` への降下時に用いる型整合関数 `coerceAnn` が状態モナドを持たない純粋な `Except` 型であることを型レベルで固定する。厳密一致・証明済み行置換（`.conv`）・カーネル検査される高階関数/直積の η 展開のみで成功し、未検証の外部仮定を捏造する経路を持たない。
- `Boundary.tamper_forged_coercion_rejected` / `Boundary.tamper_forged_perform_rejected` / `Boundary.tamper_forged_recUpdate_rejected` / `Boundary.tamper_forged_traitCall_rejected` / `Boundary.tamper_negative_tvar_rejected`: 不正な型強制、`perform` の戻り値偽装、`recUpdate` の非更新フィールド型改ざん、`traitCall` の宣言不整合、および負の型変数（操作多相スコーレム `TVar(-1)`）をワイルドカードとして悪用する改ざん Core IR を検証器が確実に拒否することのカーネル計算証明

### 閉じた外部仮定代数

関数本体の `checkCalculusExpr` 検証において外部文脈 `Γ_ext` に入る仮定は、`Boundary.TrustClass` と網羅分類関数 `Boundary.classifyAssumption` によって次の 3 類（全 9 コンストラクタ）のみに制限される。

- **相互検証される宣言参照**（`mutuallyCertifiedDecl`: `topFnRef`, `nominalIntro`, `effectOp`, `traitMethod`）: `CoreProgram` の `fns`・`enums`・`effects`・`traits` 宣言表に対して型引数・行引数・トレイト制約を単一化照合した参照であり、参照先関数の本体自身も同一パスでカーネル検証される。
- **分解検証される除去・局所規則**（`coreEliminatorRule`: `matchElim`, `handleElim`, `resumeCont`, `lexicalMutCap`）: パターン束縛・全分岐腕・エフェクト引数（`$args`）・操作多相スコーレム・`resume` 継続・`let mut` セルの読み書きが、すべて個別に検証されたうえで合成される構造規則
- **組み込みバックエンド契約**（`trustedBackendPrimitive`: `primIntrinsic`）: ワイルドカード抜け穴を持たない 75 個の閉じた `PrimOp` 型規則（Rank-2 `runSt`/`asyncScope` 非漏洩境界および `Stream`/`Future` チャネル操作を含む）

## 信頼境界

### TCB から除外されたパス

`Boundary.UntrustedVerifiedPass` に列挙されるコンパイラパスは、推論や変換のバグによって誤った型・エフェクトを出力しても `Boundary.translationValidator` が Core IR 段階で拒否するため、型・エフェクト安全性の TCB に含まれない。

- **行多相 型・エフェクト推論器**（`rowTypeAndEffectInferencer`: `src/infer/`）: Union-Find 単一化、トレイト制約解決、Rank-2 リージョン一般化、パターン推論
- **Core IR 降下とスラック除去**（`coreLoweringAndSlackStripper`: `src/core/lower.rowa`）: 具象・構造導出トレイトの脱糖および暗黙行スラック変数の除去

### TCB に残る構成要素

`Boundary.TrustedComponent` に列挙される 4 要素が TCB に残る境界であり、それぞれ独立した検査で補完する。

- **表面意図と宣言表の構築**（`surfaceIntentAndDecls`: `src/frontend/`・宣言表・`PrimOp` 規則）: 構文解析結果と `fns`・`enums`・`effects`・`traits` 宣言表および組み込み `PrimOp` 型規則が言語仕様の意図を正しく反映していること
- **Core JSON ブリッジ**（`coreJsonBridge`: `src/core/lower.rowa` の `coreProgramToJson` と `proof/Bridge.lean`）: `CoreProgram` と Lean `DumpProgram` の 1 対 1 直列化・逆直列化
- **Core から Wasm へのコード生成**（`coreToWasmBackend`: `src/codegen/`）: 選択的 CPS・WasmGC レイアウト・Component ABI 生成。独立した Lean 参照評価器 `Boundary.differentialOracle`（`proof/Eval.lean`）と Wasmtime P3 実機実行の出力を照合する Differential Conformance（`checks.conformance`）によって継続検証する。
- **基盤実行エンジン**（`foundationalEngines`）: Lean 4 カーネル（Nix 評価時の `sorry` / `axiom` / `admit` ゼロ検査付き）、Wasmtime WASI 0.3 ランタイム、および 3 ステージ自己ホスト不動点（`stage2.wasm == stage3.wasm`）を検証する Nix サンドボックス

### 文書との双方向ロック

本書（[`verification.ja.md`](./verification.ja.md)）と英語版（[`verification.md`](./verification.md)）の記述が実装や証明と乖離することを以下の 2 段階で機械的に防止する。

1. **Lean 型ロック**（`lake build Boundary`）: [`proof/Boundary.lean`](../proof/Boundary.lean) が全定理の型シグネチャ、`VerifiedAssumption` の網羅分類、`pureCoercion` の純粋型、および改ざん拒否定理のカーネル簡約証明（`rfl`）をコンパイル時に強制する。
2. **Nix 評価時双方向ロック**（`nix/checks.nix` の `docBoundarySyncHolds`）: [`proof/Boundary.lean`](../proof/Boundary.lean) の全公開宣言集合と、日英両文書内の `` `Boundary.<識別子>` `` 参照集合の完全一致を `nix flake check` 評価時に検査し、片方のみの変更や存在しない識別子の記載を即座に失敗させる。
