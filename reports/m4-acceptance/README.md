# M4 最終検収証跡（`reports/m4-acceptance/`）について

本ディレクトリには、M4 公開候補（`CatalanIrrationalityLean_M4_20261211.zip`、SHA-256: `533d1d2e4f6d47b299957cffc69d46a711b2aeec86daae4eb0b2995b7bcff7e9`）に対する GPT による独立最終検収の証跡（`M4_acceptance_evidence.zip`、SHA-256: `027121e8b9d0a31db75acf6e03cfb100d54a5895ec1e238eb4b4a000132cbe6c`）を収録しています。

## 1. 手元のローカルパスの置換について

公開ツリーへの収録にあたり、ログ・設定ファイル・再現スクリプト（計 13 ファイル、341 か所）に含まれていた実行環境固有のローカルパス（ユーザーホーム配下の絶対パスや隠しディレクトリ配下のツールチェーンパス等）を、検証内容・ハッシュ値・コマンド意味を一切変えずに以下のプレースホルダへ置換しました。

- 検収用作業ディレクトリおよび公開準備アーカイブのローカルパス → `<workdir>`
- Lean ツールチェーンディレクトリ（絶対パス） → `<elan_toolchains>/leanprover--lean4---v4.36.0/bin`
- 再現スクリプト内の環境変数参照ツールチェーンパス → `$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin`
- その他の一時ツールディレクトリ・ローカル `bin` パス → `<tmp_bin>`、`<home>/.local/bin`
- `audit-commands.log` および `kernel-commands.log` に出力されていた環境変数 `PATH` の展開値 → `<PATH>`

## 2. `m4.export.ndjson` の除外とハッシュ記録

`leanexport` が出力した `m4.export.ndjson`（サイズ: `360,648,559 bytes`、行数: `6,742,164`）は、ファイルサイズが約 360 MB に達するため公開ツリーには含めず、ハッシュ値とメタデータのみを記録しています（`export.sha256` および `M4_acceptance_report.md` 参照）。

- **`m4.export.ndjson` SHA-256**: `3ad184900d7efbef85d740654bb25c07de9445fa813b62b0e20ecc1d7131e959`
- **エクスポーター `leanexport` SHA-256**: `f636fac376b5e32381aa32aa90e4a51e4092176b2a9ad28bc7d7c74d61237897`
- **独立型検査器 `nanoda_bin 0.4.17` SHA-256**: `85daddc584afe0d8fa28e18d4c566219bc3c8ddd8b0d43b90285a8f5b35faf2c`
