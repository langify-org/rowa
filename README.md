# Rowa · genesis

**依存型、代数的エフェクト、スコープ付き行多相を、どこまで少ない概念から構成できるか。**

最初の問いは、同じ名前のハンドラが重なっていても、要求ごとに決まる応答の型を保ったまま、意図したハンドラに操作を届けられるか。

## 要求が応答の型を決める

[Signature](Rowa/Effect.lean) は要求の型と、要求ごとの応答型からなる。複数の操作を持つ場合は、操作名と引数を依存対 `Σ op, Param op` にまとめて一つの要求にする。

例えば `choose n` の継続は `Fin n` を受け取る。次の例では最初に選んだ数が、二度目の応答の型を決める。`collect` は可能な応答をすべて試すので、最初に 0 を選んだ枝では一度も継続を再開しない。

```lean
import Rowa.Effect
open Rowa Computation

abbrev choice : Signature := ⟨Nat, Fin⟩

def pairs {E : Row String Signature} :
    Computation (E.extend "choose" choice) (Σ n : Nat, Fin n) :=
  .call (.here "choose" choice) 3 fun i =>
    .call (.here "choose" choice) i.val fun j =>
      .pure ⟨i.val, j⟩

def collect (c : Computation (Row.empty.extend "choose" choice) A) : List A :=
  run (handle "choose" choice (fun a => .pure [a])
    (fun n k => .pure ((List.finRange n).flatMap fun i => run (k i))) c)

#eval (collect pairs).map fun ⟨n, j⟩ => (n, j.val)
-- [(1, 0), (2, 0), (2, 1)]
```

## スコープが要求の届け先を決める

[Row](Rowa/Row.lean) はラベルごとにスタックを持つ。[Slot](Rowa/Row/Slot.lean) はラベルと深さに加えて、その位置に必要なシグネチャがあるという証拠を持つ。同名の層を一つ越えると深さが一つ増え、別の名前の層を越えても深さは変わらない。

- [`exchange_iff` と `denote_surjective`](Rowa/Row/Syntax.lean) により、閉じた行の構文を異なるラベルの隣接交換で割ると、有限台のスタック表現と一対一に対応する。
- [`handle_here` と `handle_shift`](Rowa/Effect.lean) は、最内層で処理する場合と外側に転送する場合の継続を記述する。
- [`handle_mask`](Rowa/Effect.lean) は、任意の外側の行と操作節について、`handle l S pure op (mask l S c) = c` を示す。ここで `pure` は返り値をそのまま返す節。

現段階では Lean の型を使って、整礎的な計算木を扱う。外側の行 `E` は任意の閉じた行を取れる。次の問いは、未知の行変数を含む構文から、スコープを保つ `Slot` をどう導出するか。

## 検証

Lean のバージョンは [lean-toolchain](lean-toolchain) に固定している。`lake build` で全モジュールを検査できる。上の例はビルド後に `lake env lean --stdin` で実行できる。
