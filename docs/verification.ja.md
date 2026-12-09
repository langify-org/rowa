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
- `Boundary.theorem_certified_fn_sound`: 関数単位の認証器 `certifyDumpFn` が受理したすべての関数について、降下された項が「引数 + 報告された仮定リスト `Γ_ext`」の文脈で `HasType` を満たすことの定理。未証明の検証器と降下が何を生成しても成り立つ。降下された項が元の関数と同じ意味であることは述べない。

## ゼロトラスト翻訳検証

### コンパイラ注釈の非信頼化

検証器 `Boundary.translationValidator`（`rowa-certify`）は、`rowac dump-core` が出力した全関数（セルフホストコンパイラ自身の全関数を含む）について、式ノードに付与されたコンパイラの型注釈を信頼せず再検査する。再検査は 2 段で行う。未証明の検査器 `checkDumpExpr`（`proof/Check/Validate.lean`）が `DumpTy` 水準の検査を単独で担い、各ノードの型を子と宣言表から合成して注釈と照合する。これを通過した関数のみが降下（`proof/Check/Lower/`）の入力となり、降下は注釈を読むだけで再照合しない。降下結果は証明済み検査器 `checkCalculusExpr` が判定する。両段は宣言表の解決（`proof/Check/Decl.lean`）を共有する。

- `Boundary.pureCoercion`: `CoreExpr` への降下時に用いる型整合関数 `coerceAnn` が状態モナドを持たない純粋な `Except` 型であることを型レベルで固定する。厳密一致・証明済み行置換（`.conv`）・カーネル検査される高階関数/直積の η 展開のみで成功し、未検証の外部仮定を捏造する経路を持たない。
- `Boundary.tamper_forged_coercion_rejected` / `Boundary.tamper_forged_perform_rejected` / `Boundary.tamper_forged_recUpdate_rejected` / `Boundary.tamper_forged_traitCall_rejected` / `Boundary.tamper_negative_tvar_rejected`: 不正な型強制、`perform` の戻り値偽装、`recUpdate` の非更新フィールド型改ざん、`traitCall` の宣言不整合、および束縛するハンドラ節の外に負の型変数 ID を置いてワイルドカードとして悪用する改ざん Core IR を検証器が確実に拒否することのカーネル計算証明

### 外部仮定と検証段階

関数本体は `AnnotatedExpr` へ降下され、外部文脈 `Γ_ext` の下で `checkCalculusExpr` に受理される。得られる `HasType` は `Γ_ext` に相対的であり、`Γ_ext` に入る仮定は閉じた 5 コンストラクタの `VerifiedAssumption` に限られる。`Boundary.TrustClass` と `Boundary.classifyAssumption` がこれを分類し、`Boundary.theorem_zero_gap_assumptions` により未降下ギャップ（`undischargedGap`）に属するコンストラクタが 0 個であることを型レベルで証明している。

- **宣言インターフェース**（`declaredInterface`: `topFnRef`, `nominalIntro`, `nominalElim`, `traitMethod`）: `CoreProgram` の `fns`・`enums`・`traits` 宣言表に対して型引数・行引数・トレイト制約を照合した参照。名目 `enum` は構築子 `nominalIntro` と、宣言表のみから型が決まる 1 段展開 `nominalElim`（`Enum<args> -> [C1(..) | ... | Cn(..)]`）を備えた抽象データ型として扱う。関数単位の検査において本質的に残る前提であり、参照先関数の本体も同一パスで検査される。
- **組み込みバックエンド契約**（`trustedBackendPrimitive`: `primIntrinsic`）: ワイルドカード抜け穴を持たない閉じた `PrimOp` 型規則

`Boundary.certificationTier` は各関数を `Γ_ext` のみから次の段階に分類し、`rowa-certify check` が段階別の関数数を報告する。

- **A**（`closed`）: 仮定なし。`Boundary.theorem_certified_effect_soundness` が直接適用できる。
- **B**（`declOnly`）: 宣言インターフェースと組み込み契約のみを仮定した `HasType`
- **C**（`hasGap`）: 未降下ギャップを含む段階。`Boundary.tier_hasGap_iff` と `Boundary.gap_classification_agrees` が判定条件の一致を固定し、`Boundary.theorem_zero_gap_assumptions` によって到達不能（常に `0`）であることが保証される。

`nix/checks.nix` の `certifyMaxGap = 0` が CI・ローカル検証でも `C = 0` を固定する。

### エフェクトの降下

核計算はエフェクトラベル 1 個に `(paramTy, retTy)` を 1 組だけ与えるため、単相操作のエフェクト行は操作単位のラベル `E<args>::op` へ符号化し、各ラベルのシグネチャを宣言表から構築する。

- `perform` はカーネル構文 `perform` へ降下する。引数に現れない型変数のみを返す `op<a>(..) -> a` 形の操作は空バリアントを返す操作として扱い、送出箇所を `absurdVar` で包む。
- 単相操作の `handle` は操作ごとのカーネル構文 `handle` の入れ子へ降下する。操作節はカーネル規則が要求するカリー化ラムダ `paramTy -> (retTy -> τ / ε) -> τ / ε` であり、`resume` はラムダ束縛された継続となる。
- 操作自体が型多相・行多相である `handle`（`op<a, r>(..) -> ..`）は、各操作節を System F・行多相の `tyLam` / `rowLam` で量化された継続渡しハンドラ関数として `letIn` 束縛し、被処理本体を局所選択的 CPS で降下して各 `perform` 箇所で `tyApp` / `rowApp` により具体化する。これによりスコーレム変数がハンドラ結果型・外側エフェクト行・外部仮定へ漏洩しないことをカーネル検査器が強制する。
- 操作多相の節が束縛する剛体変数は Core IR の節自身（`tyVars` / `rowVars`）に明示され、負の ID を持つ。Core IR に現れる負の型変数・行変数 ID はこれに限られ、宣言表と関数が宣言する ID は非負である。`checkDumpExpr` はレキシカルスコープを検査する: 束縛数は操作の宣言と一致し、1 つの節の束縛は相異なり、外側の節の剛体変数を再束縛せず、負の ID は束縛する節の引数型・戻り値型・本体にのみ現れる。
- 核計算のエフェクト行はユーザラベルについて多重集合であり、同じラベルの重複は吸収されない（領域ラベルの重複のみ吸収される）。行変数を尾に持つ行の弱化規則も持たない。表面構文の明示 `mask<E>`、および開放行を持つ呼び出しにおいて周囲の活性エフェクト行が余剰のユーザエフェクトラベルを持つ場合に `src/core/lower.rowa`（`insertScopedMasksCore`）が自動挿入する暗黙マスクはいずれも同一の `CMask` へ降下し、核計算の `mask<L>`・WasmGC 3 層ランタイム（`LMask` によるエビデンススタック先頭のポップおよびマスク対象中断ハンドラのフレーム単位プロンプト確保）・参照評価器 `Eval.lean`（`Outcome.underMask`）の三者すべてが同一のレキシカルスコープ付きトンネリング意味論（最内の `L` ハンドラを 1 段飛ばして外側のハンドラへ解決）を実行する。
- `Boundary.tamper_resume_wrong_type_rejected` / `Boundary.tamper_op_poly_skolem_escape_rejected` / `Boundary.tamper_clause_skolem_shadow_rejected`: 宣言と異なる型の値による `resume`、操作多相スコーレム変数をハンドラ節の結果型へ漏洩させる改ざん、および内側の節が外側の節の剛体変数を再束縛する改ざんが拒否されることのカーネル計算証明

### `let mut` の降下

`let mut x = v; body` は可変セル専用のラベル `Local(x)$id` に対する状態渡しハンドラへ降下する。

- スコープはカーネル構文 `handle` で包まれ、答えの型は `cellTy -> τ / ε`、操作の引数型は `[get(()) | set(cellTy)]` となる。ハンドラ全体を初期値に適用する。
- 読み出しは `perform (get ())`、書き込みは `perform (set v)` であり、可変セルに関する仮定を導入しない。
- クロージャが捕捉したセルは、そのクロージャのエフェクト行にラベルとして現れる。クロージャ境界を作らないインライン `runSt` / `asyncScope` リージョンサンクおよび `handle` は外側の活性セルラベルを引き継ぎ、ラベルを含まない文脈からの呼び出しはカーネル検査器が拒否する。
- セルのラベルを行に持たない関数をスコープ内で呼び出す箇所は `mask` で包む。可変セルは実行時にも呼び出し先から触れられない実セルであるため、この挿入は実行時の意味と一致する。
- 意味論上の差分: 実行時および参照評価器では、multi-shot ハンドラの外側にある可変セルは `resume` ごとに捕捉時点の値へ復元される。状態渡しハンドラでは、分岐間で状態が引き継がれる。セルの型は両者で同じであり型とエフェクトの健全性には影響しないが、降下は意味を保存しない。
- `Boundary.tamper_let_mut_wrong_write_rejected`: セルの型と異なる型の値の書き込みが拒否されることのカーネル計算証明

### `match` の決定木降下

`match` は分岐ごとの仮定を置かず、カーネル構文 `matchVar` / `absurdVar` / `ifElse` の決定木へ降下する。

- 名目 `enum` は `nominalElim` で 1 段展開したうえで、宣言順の全構築子を `matchVar` で検査し、空バリアントへの `absurdVar` で終端する。網羅されない構築子にはカーネル項が存在しないため、網羅性は構成によって強制される。
- 各分岐本体は合流点のラムダとして 1 度だけ降下され、決定木の葉がこれを適用する。ガード不成立は後続の行へ継続する。
- `Boundary.tamper_missing_ctor_match_rejected` / `Boundary.tamper_guard_only_match_rejected`: 構築子を欠く `match`、およびガード付き分岐のみで構築子を覆う `match` が拒否されることのカーネル計算証明

## 信頼境界

### 検証手法の分担

コンパイラ全体を Lean で記述・証明する方式（CompCert 型）は採らない。最適化や表面構文を含む全パスを定理証明に固定すると、言語とバックエンドの進化が凍結し、Rowa 自身による WebAssembly セルフホスティングも成立しなくなるためである。代わりに「不変の核」と「進化する表層」の境界に沿って保証手段を 3 層に分離する。

- **不変の核の機械証明**: 最小の核計算（`Row`・`handle`・`mask`・Rank-2 リージョン・並行ファイバ）の健全性のみを Lean 4（`0 sorry`）で恒久的な定理として証明する。
- **コンパイルごとの翻訳検証**: 推論器や脱糖パス自体は証明せず、コンパイル出力の Core IR を毎回ゼロトラスト検査器で再検証することで、フロントエンドの実装自由度を保ったまま型・エフェクト安全性の TCB から除外する。
- **差分適合検査と自己ホスト不動点**: 高階関数・末尾再開ハンドラのインライン特殊化、選択的 CPS、WasmGC / Component ABI 生成などのバックエンド最適化は形式仕様で縛らず、独立した Lean 参照評価器と Wasmtime 実機実行の Differential Conformance および 3 ステージ自己ホスト不動点（`stage2.wasm == stage3.wasm`）によって意味保存を継続検証する。

### TCB から除外されたパス

`Boundary.UntrustedVerifiedPass` に列挙されるコンパイラパスは、推論や変換のバグによって誤った型・エフェクトを出力しても `Boundary.translationValidator` が Core IR 段階で拒否するため、型・エフェクト安全性の TCB に含まれない。

- **行多相 型・エフェクト推論器**（`rowTypeAndEffectInferencer`: `src/infer/`）: Union-Find 単一化、トレイト制約解決、Rank-2 リージョン一般化、パターン推論
- **Core IR 降下とスラック除去**（`coreLoweringAndSlackStripper`: `src/core/lower.rowa`）: 具象・構造導出トレイトの脱糖および暗黙行スラック変数の除去

### TCB に残る構成要素

`Boundary.TrustedComponent` に列挙される 5 要素が TCB に残る境界であり、それぞれ独立した検査で補完する。

- **表面意図と宣言表の構築**（`surfaceIntentAndDecls`: `src/frontend/`・宣言表・`PrimOp` 規則）: 構文解析結果と `fns`・`enums`・`effects`・`traits` 宣言表および組み込み `PrimOp` 型規則が言語仕様の意図を正しく反映していること
- **Core JSON ブリッジ**（`coreJsonBridge`: `src/core/lower.rowa` の `coreProgramToJson` と `proof/Bridge.lean`）: `CoreProgram` と Lean `DumpProgram` の 1 対 1 直列化・逆直列化
- **カーネル構文への降下**（`kernelLowering`: `proof/Check/Lower/` の `lowerExpr`）: `DumpExpr` から `AnnotatedExpr` への降下が元の関数を忠実に表すこと。証明済み検査器が保証するのは降下後の項の型付けであり、降下の意味保存は証明していない。
- **Core から Wasm へのコード生成**（`coreToWasmBackend`: `src/codegen/`）: 選択的 CPS・WasmGC レイアウト・Component ABI 生成。独立した Lean 参照評価器 `Boundary.differentialOracle`（`proof/Eval.lean`）と Wasmtime P3 実機実行の出力を照合する Differential Conformance（`checks.conformance`）によって継続検証する。
- **基盤実行エンジン**（`foundationalEngines`）: Lean 4 カーネル（Nix 評価時の `sorry` / `axiom` / `admit` ゼロ検査付き）、Wasmtime WASI 0.3 ランタイム、および 3 ステージ自己ホスト不動点（`stage2.wasm == stage3.wasm`）を検証する Nix サンドボックス

### 文書との双方向ロック

本書（[`verification.ja.md`](./verification.ja.md)）と英語版（[`verification.md`](./verification.md)）の記述が実装や証明と乖離することを以下の 2 段階で機械的に防止する。

1. **Lean 型ロック**（`lake build Boundary`）: [`proof/Boundary.lean`](../proof/Boundary.lean) が全定理の型シグネチャ、`VerifiedAssumption` の網羅分類、`pureCoercion` の純粋型、および改ざん拒否定理のカーネル簡約証明（`rfl`）をコンパイル時に強制する。
2. **Nix 評価時双方向ロック**（`nix/checks.nix` の `docBoundarySyncHolds`）: [`proof/Boundary.lean`](../proof/Boundary.lean) の全公開宣言集合と、日英両文書内の `` `Boundary.<識別子>` `` 参照集合の完全一致を `nix flake check` 評価時に検査し、片方のみの変更や存在しない識別子の記載を即座に失敗させる。
