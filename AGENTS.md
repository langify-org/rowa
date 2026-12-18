# genesis での開発

[設計原則](PHILOSOPHY.md) と [研究ノート](docs/README.md) を読む。ここは独立した Lean 研究ブランチ。ツールチェーンは [lean-toolchain](lean-toolchain) に従う。

## 変更の単位

- 一つの問いから始め、定義とそれを特徴づける定理を近くに置く。数学的な責務が分かれた時点でファイルを分ける。
- 原始概念を増やす場合は、既存の定義で試した構成と限界、型付け・簡約・実行時表現への影響を説明する。新しい表層構文には変換先を示す。
- 変換や最適化では、何を保存するかと前提を明示する。速度を主張する場合は比較対象と測定条件を残す。
- Lean が提供する機能と Rowa 自身で構成済みの機能を区別する。定理の弱化や仮定の追加は明示する。
- 研究の結論が変わったら、[研究ノート](docs/README.md) の該当章に動機、根拠となる Lean の宣言、残る問いを反映する。README は全体の入口として短く保つ。

## 境界と確認

- 依存方向の正本は [Import 検査](checks/Imports.lean)。独立した体系を結ぶコードは変換側に置く。新しい領域は最初の定義と一緒に導入する。
- リポジトリのルートで以下を実行する。

```sh
lake env lean --run checks/Imports.lean
lake build --wfail
lake env leanchecker
```

研究ノートの Lean 例は章ごとに上から順に実行する。掲載例を変更したら、ビルド後に以下で [Core](docs/foundations.md) の証明と [エフェクト](docs/effects.md) の出力を確認する。

```sh
(
  set -e
  for chapter in docs/foundations.md docs/effects.md; do
    sed -n '/^```lean$/,/^```$/ { /^```/!p; }' "$chapter" | lake env lean -DwarningAsError=true --stdin
  done
)
```

主要な定理の仮定を調べるには `#print axioms` を使う。
