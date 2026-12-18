# 3. 要求とハンドラ

[研究ノート](README.md) · 前章 [スコープ付き行](rows.md) · 次章 [代入と bind の共通構造](algebra.md)

**候補の範囲をプログラムが決め、どの候補を試すかを呼び出し側が決められるか。** ここでは Lean の型と帰納型を使って、そのための参照モデルを作る。

## 総当たり戦を列挙する

選手に `0` から `n−1` までの番号を付ける。最初に `i` を選び、次に `i` より小さい `j` を選べば、各試合を一度ずつ表せる。`pairs` の返り値の型 `Σ i : Fin n, Fin i.val` に、この条件がそのまま現れる。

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

最初の応答 `i` が、二度目に許される応答の**型**を決める。`collect` は候補ごとに継続 `k` を再開し、それぞれのリストを連結する。

| 最初の応答 | 次の応答型 | `collect` が再開する枝 | 結果 |
|---|---|---|---|
| `0` | `Fin 0` | なし | `[]` |
| `1` | `Fin 1` | `0` | `[(1, 0)]` |
| `2` | `Fin 2` | `0, 1` | `[(2, 0), (2, 1)]` |

`Fin 0` には値がないので、その枝では応答を渡して続きを実行できない。`Fin 2` では二つの応答が許される。その両方を使うのは `collect` が選んだ方針である。

`#eval` は 3 人の場合を実行する。`example` の `rfl` は任意の `n` について、ハンドラを使った式と直接列挙する式が Lean の定義を展開すれば一致することを示す。リストの順番と重複もこの等しさに含まれる。

## 要求を一つの型にまとめる

[`Signature`](../Rowa/Effect.lean) に必要なのは要求の型 `Request` と、各要求に対する応答型 `Response : Request → Type`。`choice` なら要求は自然数 `n`、応答型は `Fin n` になる。

操作が複数あるときも同じ形を使える。`Signature.ofOperations` は操作名 `op` とその引数 `p` を依存対 `Σ op, Param op` にまとめる。これで `Response ⟨op, p⟩ = Result op p` と書けて、操作名と引数の両方で応答型を決められる。

[`Computation E A`](../Rowa/Effect.lean) は次の二通りでできた整礎的な木である。

- `pure a` は `A` の値を返す葉。
- `call i p k` は [`Slot`](rows.md#同じ値でも位置で区別できる) `i` が指す層に要求 `p` を送り、合法な応答 `x` ごとに次の木 `k x` を持つ節。

`fold` は葉と節の処理を指定して木をたどる。行が空なら `Slot` を作れないので、`run` で値を取り出せる。

## 同名のハンドラを重ねる

[`handle`](../Rowa/Effect.lean) は一つの層を取り除く。自分宛てなら操作節を呼び（`handle_here`）、外側宛てなら元の位置に転送する（`handle_shift`）。どちらも再開後の続きに同じハンドラを適用する。これが深いハンドラの意味である。

外側に `collect`、内側に「最大の候補を一つ選ぶ」ハンドラを置く。内側は値をそのまま返し、候補が空の要求は外側へ転送するとする。`mask` で内側の層を飛び越す範囲だけを変えてみる。

| `pairs 3` で `mask` する範囲 | 最初の選択 | 二度目の選択 | 最終結果 |
|---|---|---|---|
| なし | 最大 | 最大 | `[(2, 1)]` |
| 二度目の `choose` だけ | 最大 | 全候補 | `[(2, 0), (2, 1)]` |
| 計算全体 | 全候補 | 全候補 | `[(1, 0), (2, 0), (2, 1)]` |

<details>
<summary>上の Lean 例に続けて、三つの結果を確かめる</summary>

```lean
abbrev outer := (Row.empty (Label := String)).extend "choose" choice

def largest (c : Computation (outer.extend "choose" choice) A) :
    Computation outer A :=
  handle "choose" choice Computation.pure (fun n k =>
    match n with
    | 0 => choose (E := Row.empty) 0 >>= k
    | m + 1 => k ⟨m, Nat.lt_succ_self m⟩) c

def secondMasked (n : Nat) :
    Computation (outer.extend "choose" choice) (Σ i : Fin n, Fin i.val) := do
  let i ← choose n
  let j ← mask "choose" choice (choose i.val)
  return ⟨i, j⟩

def results (c : Computation (outer.extend "choose" choice) (Σ i : Fin 3, Fin i.val)) :=
  (collect (largest c)).map fun ⟨i, j⟩ => (i.val, j.val)

#guard results (pairs 3) == [(2, 1)]
#guard results (secondMasked 3) == [(2, 0), (2, 1)]
#guard results (mask "choose" choice (pairs 3)) == [(1, 0), (2, 0), (2, 1)]
```

</details>

最後の行は一般的な法則 [`handle_mask`](../Rowa/Effect.lean) の一例である。

```text
handle l S pure op (mask l S c) = c
```

`mask` は木の各要求の届け先を `shift` でずらす。すべての要求が転送されるので、操作節 `op` は任意でよい。**返り値の節が `pure` であること**は重要で、葉で返り値を加工するハンドラなら、その加工は残る。

## モナドを使えば何が決まるか

`pure` と `bind` で逐次合成の仕方が決まっても、`choose` の候補をいくつ試すかは決まらない。例えば `pure 42` と「`choose 1` を一度呼んで `42` を返す計算」は、`collect` では両方とも `[42]` になる。要求の回数を数えるハンドラなら区別できる。

そこで行 `E` を固定し、操作間に追加の等式を課さず、個々の要求を木に残す。[自由モナドの構成](../Rowa/Effect/Free.lean)は次の順で読める。

1. `fold_unique` により、葉と節の式を決めると木全体の `fold` が一意に定まる。葉を次の計算で置き換え、要求を残す `fold` が `bind` になる。`LawfulMonad` は左右の単位律と結合律を保証する。
2. 単独の要求 `request i p` は応答をそのまま返す。`request_bind` により、`request i p >>= k` はちょうど `call i p k` になる。
3. モナド則を満たす `M` について、各位置の各要求を `M` でどう実行するかを `send` で指定する。`interpret send` はその指定に従い、`pure` と `bind` を保つ。`interpret_unique` により、この三条件を満たす拡張は一つしかない。

これがここでいう**自由性**である。継続を直接受け取る一般のハンドラすべてに `bind` の保存を仮定してはいない。

では、葉を置き換える `bind` と、変数を置き換える [Core の代入](foundations.md#代入は型にも作用する)には、どこまで同じ議論を使えるだろうか。
