# ツールと実行境界

> English: [`tooling.md`](./tooling.md) | 基底思想: [`../PHILOSOPHY.ja.md`](../PHILOSOPHY.ja.md) | 標準ライブラリ: [`stdlib.ja.md`](./stdlib.ja.md) | 検証と信頼境界: [`verification.ja.md`](./verification.ja.md)

パッケージ解決、ホスト非依存のビルド成果物、および `rowac`・`rowa`・Nix を結ぶエフェクト連動の最小権限実行境界を定義する。

## 不変の核

### マニフェスト無しのパッケージ解決

独自の設定マニフェストやロックファイル形式を持たず、ディレクトリ構造と宣言的 Nix 入力のみで標準ライブラリと外部パッケージを一様に解決する。

- 相対パス以外のベア指定子（`"std"`・`"pkg"`・`"pkg/sub"`・`"pkg/api.wit"`）を、環境変数 `ROWA_PATH`（`:` 区切り検索ディレクトリ列）上の `<dir>/<spec>.rowa` または `<dir>/<spec>/mod.rowa` として単一規則で解決する。
- 外部 Flake 依存パッケージは、WASI の capability ベース `openAt` がディレクトリ外へのシンボリックリンクを拒否する制約に合わせ、Nix（`mkRowaPath`）で自己完結したディレクトリへと実体構成する。
- 同一の `ROWA_PATH` を `rowac`・`rowa`・`rowac lsp`・Nix ビルド導出のすべてで共有し、プロジェクト固有の重複設定を排除する。

### ホスト非依存のビルド成果物

WebAssembly Component のコンパイルと、実行ホストの選択およびデプロイ時の運用設定を厳格に分離する。

- Nix ビルド系（`rowa.lib`: `build`, `compose`, `certify`, `checkFmt`, `verify`）の責務を、移植可能な Core WebAssembly 3.0 モジュールおよび標準 WASI 0.3 Component（`.wasm`）の生成・形式翻訳検証・仕様詳細化検査のみに限定する。
- リッスンアドレス・環境変数・マウント先ディレクトリ・特定ランタイムの起動ラッパをビルド成果物に焼き込まず、運用権限の付与は実行ホストまたはデプロイ層に委ねる。

### コンパイラとランナーの分離および未処理エフェクト最小権限

CLI ツールの権限境界を、Rowa のエフェクト行および出力バイナリの WIT import と 1 対 1 に一致させる。

- 純粋な変換・解析パッケージおよび CLI（`packages/rowac`: `check`, `build`, `compose`, `dump-core`, `fmt`, `lsp`, `verify`）と、コンポーネントを実行する開発ランナーパッケージおよび CLI（`packages/rowa`: `run`, `serve`, `verify`）を直交する別バイナリへと分離する。
- 次プロセスの起動を `packages/rowa` 内の代数的エフェクト `HostExec` として表現し、`rowa` の極小 `exec` ホストランタイムのみで解釈する。`rowac`（およびシード `bootstrap/rowac.wasm`）は `HostExec` の宣言・ハンドラのいずれも含まず、コンパイルやエディタ LSP セッション中にユーザー Wasm や外部プロセスが実行される経路を型・バイナリ・ホスト境界のすべてで遮断する。
- `rowa` が Wasmtime に付与するホスト権限を、対象 `.wasm` に残存する未処理 WIT import（`scanComponentBinary`）から機械的に導出する。`handle ... with` で閉じたエフェクトや `rowac compose` でリンク時に仮想化されたエフェクトはバイナリの import から消滅するため自動的にホスト権限ゼロ（default-deny）となり、`wasi:filesystem/*` が未処理で残る場合も `/` ではなくカレント `.` のみを公開する。
- 仕様詳細化検査も同じ分離に従う。`rowac verify` は `*.spec.rowa` と同名 `*.rowa` の公開契約（引数・型・エフェクト行）を静的に照合したうえで、生成器・状態機械双模倣・トレース故障注入ハンドラを合成した検証コンポーネントをコンパイルするだけの `HostExec` ゼロの純粋変換である。`rowa verify` はそのコンポーネントをホスト権限ゼロの Wasmtime で実行し、Nix の `tc.verify`（`rowa.lib.<system>`）は同じ検証をサンドボックス内の外部審判として実行する。合成された純粋検証コア自体も通常の Rowa プログラムとして翻訳検証と差分適合検査の対象になる。

## 進化させる表層

不変の核を損なわない範囲で、日常開発の摩擦に応じて整理・更新する領域。

- **CLI 操作系**: `rowa` / `rowac` のサブコマンドオプション、対象ファイルの自動探索規則、および診断表示の細部
- **Nix 補助機能**: ポータブル AOT プリコンパイル（`compileCwasm`）、`mkDevShell` の利便性、および `nix flake init -t` 用スタータテンプレート（`templates/`）
- **エディタ連携と整形規則**: `rowac lsp` が扱う LSP 3.17 機能範囲および `rowac fmt` の改行・整列ヒューリスティクス
