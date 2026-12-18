# 1. 依存型の Core

[研究ノート](README.md) · 次章 [スコープ付き行](rows.md)

**関数に渡す引数を一歩計算しただけで、返り値の型が変わったらどうするか。** 依存型では、引数が返り値の型にも現れる。計算を進めても元の型を使い続けるには、どの型を同じと見なすかを決める必要がある。

## 型引数を簡約してみる

多相恒等関数 `id = λ A : Type₁. λ x : A. x` と、次の二つの型を考える。

```text
Y = Type₀
X = (λ A : Type₁. A) Y
```

`X` は β 簡約で `Y` になる。これを `id` の引数の位置で実行すると、適用の規則から直接得られる型も変わる。

```text
  id X  ──→  id Y
    ∶          ∶
  X → X      Y → Y
```

二つの型は構文として異なる。変換規則がなかった時点では、右の項に左の型を付けられないことまで証明できた。当初は関数の先頭だけを計算していたため、引数の中まで簡約を許したときに初めてこの問題が表に出た。

一方、`X → X` の両方の `X` を簡約すれば `Y → Y` になる。この**共通の簡約先**を手がかりに、元の型を回復する。

## どこに変数が現れるか

[構文と束縛](../Rowa/Core/Syntax.lean) では型と項を同じ `Term n` で表す。`n` は参照できる変数の数。変数の添字は `Fin n` で、`0` が一番近い束縛を指す。Π 型の余域とラムダの本体だけが、新しい変数を参照できる。

[型付け](../Rowa/Core/Typing.lean) は各変数の型を文脈 `Γ` から引く。`Type u` は `Type (u+1)` に属し、定義域と余域の宇宙レベルが `u, v` のとき Π 型は `Type (max u v)` に属する。`identity_typed` はすべてのレベルで次を与える。

$$
\vdash (\lambda A : \mathrm{Type}_u.\,\lambda x : A.\,x)
  : \Pi (A : \mathrm{Type}_u).\, A \to A
$$

## 代入は型にも作用する

同時代入 `σ : Fin n → Term m` は、各自由変数の置き換え先を一度に指定する。束縛の下に入るとき、`Subst.lift` は新しい変数 `0` をそのまま残し、代入する項の自由変数を一つずらす。こうすると外から来た変数が新しい束縛に捕まらない。

[`subst_id` と `subst_comp`](../Rowa/Core/Substitution.lean) は開いた項でも成り立つ。

$$
t[\mathrm{var}] = t \qquad
t[\sigma][\tau] = t[i \mapsto (\sigma(i))[\tau]]
$$

[`HasType.subst`](../Rowa/Core/Transport.lean) は、代入先の文脈が妥当で、各変数の型を代入が保つなら、項と型を一緒に置き換えられることを示す。一つの束縛に適用した `HasType.instantiate` が、関数を呼び出すときの規則になる。

$$
\frac{\Gamma,x:A \vdash t:B \qquad \Gamma \vdash s:A}
     {\Gamma \vdash t[s/x]:B[s/x]}
$$

結論の `B[s/x]` が冒頭の例の要点。引数を簡約した後には、型の中にある引数も変わりうる。

## 共通の簡約先から型保存へ

1. [`Step` と `Beta`](../Rowa/Core/Reduction.lean) を分ける。`Step` は関数側をたどる弱頭簡約。`Beta` は引数、型注釈、束縛の下を含む任意の位置での一歩を許す。
2. [`Parallel.triangle`](../Rowa/Core/Parallel.lean) は、どの並列簡約の一歩を選んでも、もう一度の並列簡約で同じ `Term.develop` に進めることを示す。これは元の項にあった簡約箇所を一斉に縮めた項で、新たに現れた簡約箇所は残っていてよい。二つの並列簡約の行き先をここで合流させられる（`Parallel.diamond`）。
3. [`Beta.confluent` と `Conv.church_rosser`](../Rowa/Core/Conversion.lean) により、同じ項から分岐した有限の簡約列は再び合流でき、β 変換で等しい二項はちょうど共通の簡約先を持つ。ここでは型付けも停止性も仮定しない。
4. [`HasType.conv`](../Rowa/Core/Typing.lean) は β 変換で等しく、かつ宇宙に属する型へ移ることを許す。Π 型の等しさを定義域と余域に分解できる `Conv.pi_inj` と、宇宙レベルを区別する `Conv.univ_inj` を使うと、型は β 変換を除いて一意になる（`HasType.unique`）。
5. [`HasType.regular`](../Rowa/Core/Transport.lean) が元の型の妥当性を保証する。これで簡約後の項に元の型を付け直せる。[`HasType.subject_reduction` と `HasType.preservation_star`](../Rowa/Core/Preservation.lean) は、開いた項でも一歩、さらに任意の有限回の β 簡約で型が保存されることを示す。

## 反例をもう一度試す

旧体系の証明は `git show 4bf6689:Rowa/Core/Preservation.lean` の `argument_counterexample` に残っている。現在の体系では、同じ例で `id Y : X → X` を導ける。`.pi X X.weaken` は、束縛を一つ増やした余域でも同じ `X` を使う関数型である。

```lean
import Rowa.Core.Preservation
open Rowa.Core

def Y : Term 0 := .univ 0
def X : Term 0 := .app (.lam (.univ 1) (.var 0)) Y
def polyId : Term 0 := .lam (.univ 1) (.lam (.var 0) (.var 0))

example : HasType .empty (.app polyId Y) (.pi X X.weaken) := by
  have hu := HasType.univ 1 .empty
  have hx : HasType .empty X (.univ 1) :=
    .app (.lam hu (.var 0 (.extend hu))) (.univ 0 .empty)
  have before : HasType .empty (.app polyId X) (.pi X X.weaken) :=
    .app (identity_typed 1) hx
  have step : Beta X Y := .beta
  exact before.subject_reduction (.arg step)
```

## 最小 Core の仮説

| 候補 | 担う役割 | 現在の範囲 |
|---|---|---|
| 宇宙の階層 | 型自身の型を定める | 導入済み。累積性は含めない |
| 依存関数型 Π | 束縛と適用を表す。通常の関数、多相性、高階型の抽象化に使う | 導入済み。η 変換は含めない |
| 添字付き帰納型と依存消去 | データの形に沿った計算を表す。依存対、等式型、`Fin`、計算木を構成したい | Core には未導入。許す定義の条件も検討中 |

純粋で停止する部分を目指している。合流性だけから停止性は従わず、型付き項の正規化も型検査の決定可能性も未証明。上の候補の最小性や、Lean で証明に使う関数外延性 `funext` などを Rowa 自身にも必要とするかは未決定である。

次の [行](rows.md) と [エフェクト](effects.md) は、この Core から独立に Lean のデータ型で構成する。代入の法則を先に追う場合は [第 4 章](algebra.md) へ。
