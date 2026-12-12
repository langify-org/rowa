# 検証と信頼境界

> English: [`verification.md`](./verification.md) | 基底思想: [`../PHILOSOPHY.ja.md`](../PHILOSOPHY.ja.md) | 型固定マニフェスト: [`../proof/Boundary.lean`](../proof/Boundary.lean)

Lean 4 で機械証明される定理、コンパイルごとに Core IR で再検査される性質、および信頼基底（TCB）と未証明の境界を [`proof/Boundary.lean`](../proof/Boundary.lean) の公開宣言と 1 対 1 で定義する。

## 検証の分担

### 3 層の役割分担

コンパイラ全体を定理証明に固定する方式（CompCert 型）は言語進化と Rowa 自身による WebAssembly 自己ホストを凍結させるため、不変の核と進化する表層の境界に沿って保証手段を分離する。

- **核計算の機械証明**: `Row`・`handle`・`mask`・Rank-2 リージョン・並行ファイバからなる最小核計算 `CoreExpr` の型安全性を Lean 4（`0 sorry`）で証明する。
- **Core IR の翻訳検証**: 推論器と脱糖パス自体は証明せず、出力された Core IR を `Boundary.translationValidator`（`rowa-certify`）で関数単位に再検査する。
- **差分適合検査と自己ホスト不動点**: バックエンド最適化・選択的 CPS・WasmGC 生成は形式仕様で縛らず、独立した Lean 参照評価器 `Boundary.differentialOracle`（`proof/Eval.lean`）と Wasmtime 実行の照合および 3 ステージ不動点（`stage2.wasm == stage3.wasm`）で検証する。

### 文書との双方向ロック

日英両文書と Lean 証明の乖離を以下の 2 段階で機械的に遮断する。

1. **Lean 型ロック**（`lake build Boundary`）: [`proof/Boundary.lean`](../proof/Boundary.lean) が全定理の型シグネチャ、仮定の網羅分類、および改ざん拒否定理のカーネル簡約証明（`rfl`）をコンパイル時に固定する。
2. **構造検査ロック**（`checks.arch`）: [`proof/Boundary.lean`](../proof/Boundary.lean) の公開宣言集合と日英両文書内の `` `Boundary.<識別子>` `` 参照集合の完全一致および見出し木構造の対称性を機械検査する。

### 自作テストの非保持と外部審判

同じ作成者（人間または AI）が実装とテストを同じ層内に二重記述する方式は、実装時の思い込みを複製するだけで独立した裏付けにならず管理負債を増やすため原則として持たない。

- **境界照合への限定**: 継続実行する検証は、よく動く実装層を上位の固定層および外部の実行可能実装（Lean 4 カーネル・`wasm-tools validate`・Wasmtime・外部標準ツール）へ通す境界検査と、リポジトリ構造規約の機械ロックのみに限定する。
- **観測的詳細化と選択列双模倣**: 振る舞い仕様（`*.spec.rowa ⊒ *.rowa`）、コンパイラの差分適合（`Eval.lean == Wasmtime`）、外部標準審判（`sha256sum` / `curl`）を、境界を挟んだ上位層の観測を下位層が詳細化するかという単一の判定に統一する。`*.spec.rowa` は次の 2 形式を持ち、作成者は入力列挙・モック・反例を一切書かない。
  - **同型参照実装**: 同名の素朴な定義を並べる形式。不透明な `pub type` ADT は初期化・遷移・観測関数から合成した多スロット状態機械の双模倣で比較し（分岐した版への CoW 別名破壊を検出）、`/ { E }` を持つ関数は自由モナド的な操作トレースと故障注入ハンドラを自動合成して返り値とトレースを照合する。キャッシュやバッチ化でトレースが変わる場合は、ハンドラを法とした状態等価で比較する。
  - **関係的代数法則**: 参照実装を持たない性質を `pub fn law_*` の `Bool` 関数として記述する形式。すべての `pub fn law_*` は少なくとも 1 つの生成入力パラメータに対して全称量化されていなければならず（0 引数の例示アサーションは `checks.arch` が機械的に拒否する）、手書きのシナリオテンプレートや具体ベクタ列挙は `*.spec.rowa` において禁止される。凍結された外部標準（RFC/FIPS ダイジェスト・暗号・コーデック）に対するバイト単位の適合性は、自作ベクタリテラルではなく Nix 内で外部参照ツール（`sha256sum`・`base64`・`openssl`・`curl`）を直接審判として判定する。
  - 両形式は `"std/verify"` の単一の選択列（Choice-Stream）エンジンが駆動し、小規模 DFS 網羅列挙・64 ビット SplitMix64 乱択探索・選択列の shortlex 自動縮小を 1 本のテープ表現上で連続させる。仕様と実装は同一の入力後選択列を受け取るため、注入応答の一致が構成的に保証される。
- **不具合の還元先**: 不具合が見つかった際も単発の回帰テストファイルを積み増さず、該当モジュールの責務分離と可読化・型境界の厳密化・または翻訳検証器の検査規則へと直接還元する。

## 核計算の機械証明

### 評価と並行実行

核計算 `CoreExpr` の単一ステップ簡約および非決定論的ファイバ実行 `ConfigSteps` に対し、以下を `0 sorry` で証明している。

- `Boundary.theorem_preservation` / `Boundary.theorem_progress`: 単一ステップ評価の型保存と、閉じた式が「値・簡約遷移・宣言済みエフェクト送出・活性リージョン簡約」のいずれかへ進行することの保証
- `Boundary.theorem_pure_effect_safety` / `Boundary.theorem_spawn_isolation`: 純粋行 `/ {}` における未処理エフェクト不在と、核計算の `.spawn` 境界を非携帯 `.control` エフェクトが越えないことの保証
- `Boundary.theorem_region_isolation`: `RegionFreeTy` を満たす閉じた値および返却クロージャに `St<h>` や `AsyncScope<h>` の内部ハンドルが漏洩しないことの保証
- `Boundary.theorem_config_preservation` / `Boundary.theorem_config_progress` / `Boundary.theorem_effect_soundness`: 並行ファイバ構成全体の型保存、ナーサリ合流のデッドロック不在、および退役リージョンへの Use-After-Scope 不在

### 実行可能カーネル検査器

宣言的導出 `HasType` を全停止・決定可能な実行可能検査器 `checkCalculusExpr` へ接続する。

- `Boundary.theorem_row_equiv_sound` / `Boundary.theorem_row_sub_sound`: スコープ付き行置換同値判定（`checkTyEquiv`）と部分エフェクト行包含判定（`checkRowSub`）がそれぞれ `TyEquiv` と `RowSub` を導くことの健全性定理
- `Boundary.theorem_kernel_checker_sound` / `Boundary.theorem_certified_effect_soundness`: `checkCalculusExpr` が受理した項が `HasType` を満たすこと、および閉じた純粋項（`Γ = []`, `ε = {}`）が並行実行の健全性定理を継承することの保証
- `Boundary.theorem_certified_fn_sound`: 関数認証器 `certifyDumpFn` が受理した関数について、前段の未証明パスが何を生成しても、降下後の項が「引数 + 報告された仮定リスト `Γ_ext`」の下で `HasType` を満たすことの定理

## Core IR の翻訳検証

### 検査パイプライン

`rowac dump-core` が出力した全関数（セルフホストコンパイラ自身を含む）を、コンパイラの型注釈を信頼せず以下の 3 段で関数単位に検査する。

1. **注釈再合成**（`proof/Check/Validate.lean`、未証明）: `checkDumpExpr` が宣言表と閉じた `PrimOp` 規則のみから各ノードの `DumpTy` を合成して注釈と照合し、ハンドラ節の剛体変数スコープを検査する。
2. **カーネル降下**（`proof/Check/Lower/`、未証明）: 検証済み関数を外部仮定 `Γ_ext` の下の `AnnotatedExpr` へ翻訳する。型整合 `Boundary.pureCoercion`（`coerceAnn`）は状態を持たない純粋な `Except` 関数であり、厳密一致・行置換・η 展開のみで成功し仮定を捏造できない。
3. **カーネル受理**（`proof/Check/Pipeline.lean`、証明済み）: 証明済み検査器 `checkCalculusExpr` が降下後の項を判定する。

### 外部仮定と認証段階

`Γ_ext` に入る仮定を閉じた 5 コンストラクタの `VerifiedAssumption` に限定し、`Boundary.TrustClass`・`Boundary.classifyAssumption`・`Boundary.certificationTier` によって各関数を 3 段階に分類する。

- **A（`closed`）**: `Γ_ext` が空の関数。引数を持たない純粋関数には閉じた健全性定理が直接適用できる。
- **B（`declOnly`）**: 宣言表と照合済みのインターフェース参照（`declaredInterface`: `topFnRef`, `nominalIntro`, `nominalElim`, `traitMethod`）および組み込み契約（`trustedBackendPrimitive`: `primIntrinsic`）のみを仮定する関数。
- **C（`hasGap`）**: 未降下ギャップ（`undischargedGap`）を含む段階。`Boundary.tier_hasGap_iff` と `Boundary.gap_classification_agrees` が判定条件を固定し、`Boundary.theorem_zero_gap_assumptions` により常に `0`（到達不能）となる。

### 構文の降下と改ざん拒否

各 Core IR 構文は未検証ギャップを作らずカーネル構文へ降下され、不正な注釈改ざんが拒否されることをカーネル簡約定理で固定している。

- **注釈と剛体 ID の改ざん拒否**: 不正な型強制、`perform` 戻り値偽装、`recUpdate` の非更新フィールド改ざん、`traitCall` の宣言不整合、および束縛節外での負の型変数 ID 悪用を拒否する（`Boundary.tamper_forged_coercion_rejected` / `Boundary.tamper_forged_perform_rejected` / `Boundary.tamper_forged_recUpdate_rejected` / `Boundary.tamper_forged_traitCall_rejected` / `Boundary.tamper_negative_tvar_rejected`）。
- **単相エフェクトと `mask`**: 操作単位ラベル `E<args>::op` の `perform` と入れ子 `handle`（カリー化継続 `resume`）へ降下する。多重集合エフェクト行における明示 `mask<E>` と開放行呼び出しの暗黙マスクはいずれもカーネルの `mask` へ降下する（`Boundary.tamper_resume_wrong_type_rejected`）。
- **操作多相ハンドラ**: Core IR の節が明示する負の剛体変数（`tyVars` / `rowVars`）のスコープと非シャドウイングを検査したうえで、`tyLam` / `rowLam` と局所 CPS へ降下してスコーレム漏洩を防ぐ（`Boundary.tamper_op_poly_skolem_escape_rejected` / `Boundary.tamper_clause_skolem_shadow_rejected`）。
- **可変束縛（`let mut`）**: セル専用ラベル `Local(x)$id` の状態渡し `handle`（`get` / `set`）と、セル非捕捉呼び出しを包む `mask` へ降下する（`Boundary.tamper_let_mut_wrong_write_rejected`）。
- **パターン分岐（`match`）**: 名目 `type` の 1 段展開 `nominalElim` と `matchVar` / `absurdVar` / `ifElse` の決定木へ降下し、網羅されない分岐にはカーネル項が存在しない構成とする（`Boundary.tamper_missing_ctor_match_rejected` / `Boundary.tamper_guard_only_match_rejected`）。
- **Rank-2 リージョンと `spawn` ファイバ線形性**: `__rt_run_st*` と `__rt_async_scope`（`std` の `runSt`・`asyncScope`）はリージョン `h` を量化する System F の `tyLam` と能力ラベル `Region(St)$r<h>` / `Region(AsyncScope)$r<h>` のスコープ付き `handle` へ降下し、`Ref<h, T>`・`Task<h, T>`・`WasmArray<h, T>` や `{ St<h> }` クロージャの脱出を遮断する（`Boundary.tamper_runSt_region_escape_rejected` / `Boundary.tamper_asyncScope_region_escape_rejected`）。さらに `proof/Check/Spawn.lean` が関数間不動点と `mask` 深さ付きフレームスタックを独立に再検査し、非末尾再開・multi-shot ハンドラおよび `mask` 経由の非携帯ハンドラ捕捉が `__rt_task_spawn` / `__rt_fiber_spawn_bg` を跨ぐことを拒否する（`Boundary.tamper_spawn_control_escape_rejected` / `Boundary.tamper_spawn_masked_escape_rejected`）。
- **第一級ファントム Rank-2 関数型（`<h>(...) -> ...`）**: Core IR が明示する `forall` / `ty_lam` / `ty_app` の負の剛体束縛子について、ファントムまたはリージョン位置のみへの出現を宣言表から再検査したうえで System F の `forallTy` / `tyLam` / `tyApp` へ直接降下し、ハンドル値の脱出・エフェクト行のみを介したサンク脱出・非ファントム値量化を拒否する（`Boundary.tamper_rank2_handle_escape_rejected` / `Boundary.tamper_rank2_effect_thunk_escape_rejected` / `Boundary.tamper_rank2_non_phantom_rejected`）。

## 信頼境界と未証明の範囲

### 検査対象の未信頼パス

`Boundary.UntrustedVerifiedPass` に属するパスは、出力された Core IR の式型付け・分岐網羅性・スコーレム非漏洩・局所セル捕捉・Rank-2 リージョン隔離・`spawn` 境界線形性が毎回再検査されるため、これらに関するバグがそのまま受理されることはない。

- **行多相 型・エフェクト推論器**（`rowTypeAndEffectInferencer`: `packages/rowac/infer/`）: 単一化、トレイト解決、パターン網羅性検査
- **Core IR 降下とスラック除去**（`coreLoweringAndSlackStripper`: `packages/rowac/core/lower.rowa`）: トレイト脱糖、暗黙行スラック除去、`CMask` 挿入

### TCB に残る構成要素

`Boundary.TrustedComponent` に列挙される 5 要素は信頼基底に残り、型証明以外の手段と組み合わせて補完する。

- **表面意図と宣言表**（`surfaceIntentAndDecls`）: 構文解析、`fns`・`enums`・`effects`・`traits` 宣言表の構築、および `PrimOp` 型規則が言語仕様を正しく表すこと
- **Core JSON ブリッジ**（`coreJsonBridge`）: `packages/rowac/core/lower.rowa` と `proof/Bridge.lean` 間の 1 対 1 直列化・逆直列化
- **カーネル構文への降下**（`kernelLowering`）: `proof/Check/Lower/` による `DumpExpr` から `AnnotatedExpr` への翻訳が元の関数を忠実に表すこと
- **Wasm コード生成バックエンド**（`coreToWasmBackend`）: `packages/rowac/codegen/` によるインライン特殊化・選択的 CPS・WasmGC / Component ABI 生成（Differential Conformance で継続照合）
- **基盤実行エンジン**（`foundationalEngines`）: Lean 4 カーネル（禁止トークンゼロ検査付き）、Wasmtime WASI 0.3 ランタイム、および Nix サンドボックス

### 証明が主張しない範囲

過大な主張を避けるため、現在の機械証明と翻訳検証が対象外としている境界を明記する。

- **降下の意味保存**: `lowerExpr` が元の関数と操作的意味を保存することは証明していない。特に `let mut` は、実機と `Eval.lean` では multi-shot ハンドラ内側のセルが `resume` ごとに捕捉時の値へ巻き戻り、外側のセルが分岐間で引き継がれるが、状態渡しハンドラへの降下がこの挙動を再現することは証明していない（証明は型健全性のみ）。
- **`PrimOp` 仮定と `spawn` 線形性再検査の位置づけ**: `__rt_run_st*` / `__rt_async_scope` のリージョン境界自体は `tyLam` と能力ラベル `handle` でカーネル検査される一方、`__wasm_*`・`__cm_*`・`__rt_task_*` 等の個別組み込み命令は核計算の専用構文ではなく `primIntrinsic` 仮定（段階 B）として表現される。また核計算の `.spawn` 規則（`SpawnSafe`）は開放エフェクト行を許さないため、開放行を含む実プログラムの `spawn` ハンドラ線形性再検査は `checkCalculusExpr` 外の `proof/Check/Spawn.lean`（未証明チェッカ）が担う。
- **全関数結合と停止性**: 翻訳検証は関数単位であり、`topFnRef` / `traitMethod` 仮定をプログラム全体でリンク消去する定理や、一般再帰・ループの停止性証明は持たない。
- **Wasm 生成コードの形式等価**: Core IR から WebAssembly バイナリへの変換正当性は定理証明ではなく、参照評価器との Differential Conformance と 3 ステージ自己ホスト不動点による経験的検証で担保している。
