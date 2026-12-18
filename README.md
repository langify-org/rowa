# Rowa · genesis

[設計原則](PHILOSOPHY.md) · [開発ガイド](AGENTS.md)

**拡張可能なエフェクトを自然に書ける表層と、小さな Core、高速な実行を両立できるか。**

高階型（HKT）で計算の表現 `M` を抽象化し、スコープ付き行で操作がどの層に属するかを表す。この二つを組み合わせて、通常の関数やデータ型を使うライブラリとして操作とハンドラを定義できるかを調べる。依存型は、要求の値に応じて応答の型を変えるために使う。

設計案は同じプログラムを三つの観点から評価する。

- **表層**では、利用者が新しい操作を定義し、`let i = choose(n)`、`let j = choose(i)` と書けるか。計算木や所属の証拠を手で組み立てずに済むか。
- **Core** では、操作を追加しても型検査と簡約の規則を変えずに済むか。表層からの変換で補う型や証拠を明示する。
- **実行時**には、同じ結果を直接計算するコードと比較して、操作の抽象化にどれだけのコストが残るか。計算木は意味を定める参照モデルとして使い、実行時の表現は別に選べるようにする。

## 最小 Core の仮説

純粋で停止する部分から始める。型を作る仕組みの候補を、役割の異なる三つに絞る。

| 概念 | 役割 | 構成したいもの |
|---|---|---|
| 宇宙の階層 `Type u` | 型自身の型を定める | 型を引数や結果として扱うための階層 |
| 依存関数型 `Π (x : A), B x` | 束縛と適用を表す | 通常の関数、多相性、高階型を使う抽象化 |
| 添字付き帰納型と依存消去 | データの構成と、その形に沿った計算を表す | 依存対、等式型、`Fin`、計算木 |

この候補には、文脈・代入・定義的等しさの規則と、許す帰納的定義の条件も必要になる。最小性は未証明。現在は Lean を使っており、例えば関数の等しさの証明に `funext` を使う。証明で使う原理のうち、どれを Rowa 自身の型検査に必要とするかは未決定。

## 現在の Core

[構文](Rowa/Core/Syntax.lean) では型と項を同じ `Term n` で表す。変数は `Fin n` で、0 が最も近い束縛を指す。Π 型の余域とラムダの本体だけが新しい変数を参照できる。変数の付け替えと項の代入は、この規則を共有する。

[型付け](Rowa/Core/Typing.lean) は宇宙、変数、Π 型、ラムダ、適用を扱う。任意の宇宙レベルで多相恒等関数に型が付くことを `identity_typed` で示した。

$$
\vdash (\lambda A : \mathrm{Type}_u.\,\lambda x : A.\,x)
  : \Pi (A : \mathrm{Type}_u).\, A \to A
$$

### 代入から型保存へ

[同時代入](Rowa/Core/Substitution.lean) は、文脈の各変数に別の文脈の項を割り当てる。束縛の下では、新しい変数はそのまま残し、代入する項の自由変数の添字を一つずらす。開いた項についても恒等律と合成則が成り立つ。

$$
t[\mathrm{var}] = t \qquad
t[\sigma][\tau] = t[i \mapsto (\sigma(i))[\tau]]
$$

[型付き代入](Rowa/Core/Transport.lean) では、代入先の文脈が妥当で、各変数の型を代入が保つとき、項とその型に同じ代入を施せる。これを一つの束縛に適用すると、β 簡約の型保存が従う。

$$
\frac{\Gamma,x:A \vdash t:B \qquad \Gamma \vdash s:A}
     {\Gamma \vdash t[s/x]:B[s/x]}
$$

### 型が計算を含むときの等しさ

`Y = Type₀`、`X = (λ A : Type₁. A) Y` と置く。多相恒等関数の型引数を `X` から `Y` に簡約すると、直接導かれる型が `X → X` から `Y → Y` に変わる。構文だけで型を比較すると、この一歩で元の型が付かなくなる。両方の型に共通の簡約先があることが、変換規則を導入する動機になる。

1. [簡約](Rowa/Core/Reduction.lean) の `Step` は関数側をたどる弱頭簡約、`Beta` は引数、型注釈、束縛の下も含む任意の位置での β 簡約を表す。
2. [並列簡約](Rowa/Core/Parallel.lean) では、元の項にある簡約箇所を一斉に縮めた項へ、どの並列一歩の後からも到達できる。これがダイヤモンド性を与える。
3. [合流性と変換](Rowa/Core/Conversion.lean) は型付けを仮定しない。`Beta.confluent` は任意の二つの有限な簡約列が再び合流できることを示す。`Conv.church_rosser` により、β 変換で等しいことと共通の簡約先を持つことは同値になる。等しい Π 型の定義域と余域はそれぞれ等しく、異なる宇宙レベルは混同されない。
4. `HasType.conv` は変換先の型が宇宙に属することも要求する。型は β 変換を除いて一意に決まる。[型保存](Rowa/Core/Preservation.lean) は、開いた項でも任意の有限回の β 簡約で元の型を保てることを示す。

合流性の証明に停止性は使っていない。型付き項の正規化と型検査の決定可能性は未証明。η 変換や宇宙の累積性は導入していない。以下の Row と Effect は Lean 上の独立した参照モデルであり、Core 上での再構成は今後の課題。

## 要求が応答の型を決める

[Signature](Rowa/Effect.lean) は要求の型と、要求ごとの応答型からなる。複数の操作を持つ場合は、操作名と引数を依存対 `Σ op, Param op` にまとめて一つの要求にする。

例えば `choose n` の継続は `Fin n` を受け取る。次の例では最初に選んだ数が、二度目の応答の型を決める。`collect` は可能な応答をすべて試すので、最初に 0 を選んだ枝では一度も継続を再開しない。

```lean
import Rowa.Effect.Free
open Rowa Computation

abbrev choice : Signature := ⟨Nat, Fin⟩

def choose {E : Row String Signature} (n : Nat) :
    Computation (E.extend "choose" choice) (Fin n) :=
  request (.here "choose" choice) n

def pairs {E : Row String Signature} (n : Nat) :
    Computation (E.extend "choose" choice) (Σ i : Fin n, Fin i.val) := do
  let i ← choose n
  let j ← choose i.val
  return ⟨i, j⟩

def collect (c : Computation (Row.empty.extend "choose" choice) A) : List A :=
  run (handle "choose" choice (fun a => .pure [a])
    (fun n k => .pure ((List.finRange n).flatMap fun i => run (k i))) c)

example (n : Nat) : collect (pairs n) =
    (List.finRange n).flatMap (fun i =>
      (List.finRange i.val).flatMap (fun j => [⟨i, j⟩])) := rfl

#eval (collect (pairs 3)).map fun ⟨i, j⟩ => (i.val, j.val)
-- [(1, 0), (2, 0), (2, 1)]
```

`rfl` が示すのは、任意の人数 `n` について、ハンドラを使う式と直接列挙する式が同じリストに簡約されること。生成コードの速度やメモリ使用量は未測定。

最初の性能実験では、両方を同じ条件で Wasm にコンパイルし、入力サイズを変えて実行時間とメモリの割り当て量を比べる。生成コードで要求ごとに計算木のノードや継続のクロージャを作っているかも調べる。全探索では結果が `n(n−1)/2` 件に増えるので、`choose (n+1)` に毎回一度だけ応答するループも直接呼び出しと比較する。

## 個々の要求から計算全体の解釈へ

[自由モナドの証明](Rowa/Effect/Free.lean) では行 `E` を固定し、操作間に追加の等式を課さない。`bind` は計算木の各葉を次の計算に置き換える `fold` として定義できる。`LawfulMonad` の証明により、左単位律・右単位律・結合律が成り立つ。

各スコープの要求を、モナド則を満たす `M` の計算にどう写すかを決める。`interpret` はこれを計算木全体に拡張し、`pure` と `bind` を保つ。`interpret_unique` は、この条件を満たす拡張が一意であることを示す。継続を直接受け取る一般のハンドラには、この条件を仮定していない。

`fold_bind` は `bind` の結果をすぐに `fold` する式を、元の木を直接たどる式に書き換える根拠になる。

## 代入と bind は何を共有するか

[相対モナド](Rowa/Algebra/RelativeMonad.lean) の拡張演算は、葉を木へ写す関数 `J i → T j` を、木全体に作用する関数 `T i → T j` に延ばす。ここでは添字間の射を `J i → J j` とする場合を扱う。定式化の背景は Altenkirch・Chapman・Uustalu の [Relative Monads Formalised](https://jfr.unibo.it/article/view/4389) を参照。

| [構成](Rowa/Algebra/Instances.lean) | 葉 | 木 | 拡張 | 導出される `map` |
|---|---|---|---|---|
| 構文 | `Fin n` | `Term n` | 自由変数への同時代入 | `rename` |
| 計算 | `A` | `Computation E A` | 返り値への `bind` | 返り値の変換 |

例えば変数を別の変数に置き換えるだけなら、代入は変数の付け替えになる。計算の結果に純粋な関数を適用して `pure` で包めば、同じ構成から計算の `map` が得られる。両者について恒等律と合成則が共通の三法則から従う。Core と Effect は互いを import せず、両者の対応は Algebra 側に置いている。

## スコープが要求の届け先を決める

[Row](Rowa/Row.lean) はラベルごとにスタックを持つ。[Slot](Rowa/Row/Slot.lean) はラベルと深さに加えて、その位置に必要なシグネチャがあるという証拠を持つ。同名の層を一つ越えると深さが一つ増え、別の名前の層を越えても深さは変わらない。

- [`exchange_iff` と `denote_surjective`](Rowa/Row/Syntax.lean) により、閉じた行の構文を異なるラベルの隣接交換で割ると、有限台のスタック表現と一対一に対応する。
- [`handle_here` と `handle_shift`](Rowa/Effect.lean) は、最内層で処理する場合と外側に転送する場合の継続を記述する。
- [`handle_mask`](Rowa/Effect.lean) は、任意の外側の行と操作節について、`handle l S pure op (mask l S c) = c` を示す。ここで `pure` は返り値をそのまま返す節。

現段階では Lean の型を使って、整礎的な計算木を扱う。外側の行 `E` は任意の閉じた行を取れる。次の問いは、未知の行変数を含む構文から、スコープを保つ `Slot` をどう導出するか。

## 検証

Lean のバージョンは [lean-toolchain](lean-toolchain) に固定している。[検証手順](AGENTS.md#境界と確認) に沿って、モジュール間の依存方向、警告のないビルド、カーネルでの再検査を確認する。
