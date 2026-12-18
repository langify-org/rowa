# 4. 代入と bind の共通構造

[研究ノート](README.md) · 前章 [要求とハンドラ](effects.md) · 次章 [表層から実行へ](architecture.md)

**置き換え先を一つずつ指定すると、全体の変換はどう決まるか。** [Core の代入](foundations.md#代入は型にも作用する)と [計算の逐次合成](effects.md#モナドを使えば何が決まるか)の型を並べてみる。

```text
subst     (Fin n → Term m)          → Term n          → Term m
flip bind (A     → Computation E B) → Computation E A → Computation E B
```

引数の順番をそろえると、どちらも「葉を木に写す規則」を「木全体を写す規則」に延ばしている。構文で置き換える葉は自由変数、計算では返り値である。

## なぜ相対モナドか

計算の `A` は型で、そのまま `pure` の引数の型になる。構文の `n` は自然数で、変数の型は `Fin n` になる。この添字と葉の型の対応を `J` と書けば、両方を一つの定義で扱える。

[`RelativeMonad J T`](../Rowa/Algebra/RelativeMonad.lean) では、添字 `i` に対して葉の型を `J i`、木の型を `T i` とする。添字 `i` から `j` への射を関数 `J i → J j` とする場合を扱う。

```text
unit   : J i → T i
extend : (J i → T j) → T i → T j
```

| [二つの実例](../Rowa/Algebra/Instances.lean) | 添字 | `J` | `T` | `unit` | `extend f t` |
|---|---|---|---|---|---|
| 構文 | 参照できる変数の数 `n` | `Fin` | `Term` | `var` | `t.subst f` |
| 計算 | 返り値の型 `A` | `id` | `Computation E` | `pure` | `t >>= f` |

計算では行 `E` を固定する。`RelativeMonad.ofMonad` は同じ構成を任意の `LawfulMonad` に与える。

## 三つの法則を読む

```text
left    extend f (unit x)     = f x
right   extend unit t         = t
assoc   extend g (extend f t) = extend (extend g ∘ f) t
```

最初の二つは、葉一つなら指定どおり置き換わり、すべての葉をそのまま戻せば木も変わらない、という法則。三つ目は二度の置き換えをまとめる法則である。

- 構文では `t[σ][τ] = t[i ↦ σ(i)[τ]]`。最初の代入が持ち込む自由変数にも、次の代入が届く。
- 計算では `(c >>= f) >>= g = c >>= (fun x => f x >>= g)`。`f` が新しい要求を発生させても、その先で返る値を `g` に渡せる。

## 一度の導出で二つの map を得る

葉を別の葉に写す関数 `f : J i → J j` を受け取ったら、`unit` で木に包んでから拡張すればよい。

```text
map f = extend (unit ∘ f)
```

恒等律 `map id t = t` は `right` から従う。合成則も、`assoc` で二回の拡張をまとめ、`left` で途中の `unit` を取り除けば得られる。

$$
\mathrm{map}\ g\ (\mathrm{map}\ f\ t)
= \mathrm{extend}\ (x \mapsto \mathrm{extend}\ (\mathrm{unit}\circ g)\ (\mathrm{unit}\ (f\ x)))\ t
= \mathrm{map}\ (g \circ f)\ t
$$

この議論を [`map_id` と `map_comp`](../Rowa/Algebra/RelativeMonad.lean) で一度だけ証明する。[`Core.Term.map_eq_rename` と `Computation.map_eq`](../Rowa/Algebra/Instances.lean) が、そこで導いた `map` と既存の変数の付け替え、計算の返り値の変換との一致をそれぞれ保証する。

## 共通化の範囲

`Term n` の添字が保証するのは変数がスコープ内にあること。代入が型を保つことには別途 [`Subst.Respects`](../Rowa/Core/Transport.lean) が必要になる。計算の側でも、`mask` のように行を変える操作は固定した `E` の `bind` だけでは扱えない。

どの法則を型付きの代入や行をまたぐ変換に持ち上げられるかは、次の問いになる。現在の二つの構成はそれぞれ独立に定義し、両方を参照する証明を `Algebra/Instances.lean` に置いている。

定式化の背景は Altenkirch・Chapman・Uustalu の [Relative Monads Formalised](https://jfr.unibo.it/article/view/4389) を参照。
