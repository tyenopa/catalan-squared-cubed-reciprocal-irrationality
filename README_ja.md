# カタラン数逆数2乗和・3乗和の無理性（Lean 4 形式化）

[English README (README.md)](README.md)

本リポジトリは、カタラン数 $C_m = \frac{1}{m+1}\binom{2m}{m}$ の逆数 2 乗和および 3 乗和

$$S_2 = \sum_{m=0}^{\infty} \frac{1}{C_m^2}, \qquad S_3 = \sum_{m=0}^{\infty} \frac{1}{C_m^3}$$

の無条件無理性証明の Lean 4 / Mathlib 形式化一式および対応論文 v4（[PDF](paper/catalan_s2_s3_irrationality_20261211_v4.pdf) / [TeX](paper/catalan_s2_s3_irrationality_20261211_v4.tex)）を収録しています。

## 公開主定理と論文との対応

`CatalanIrrationalityLean/Main.lean` において、Mathlib 標準定義（`catalan`, `Summable`, `Irrational`, `tsum`）のみを用いて以下の 4 定理を証明しています。

```lean
theorem summable_inv_catalan_sq :
    Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ 2)

theorem irrational_sum_inv_catalan_sq :
    Irrational (∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ 2)

theorem summable_inv_catalan_cube :
    Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ 3)

theorem irrational_sum_inv_catalan_cube :
    Irrational (∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ 3)
```

これら 4 つの言明は、論文 v4 の **Theorem 1**（$S_2, S_3$ の無理性）および両級数の収束（$m \ge 0$ の和の `Summable`）に対応しています。公開 4 定理、ブループリント 42 定理、および監査対象の全宣言の依存公理は、標準 3 公理（`propext`, `Classical.choice`, `Quot.sound`）のみであり、`sorry` は 0 件です。

## 形式化の範囲

- **証明経路**：Lean 形式化は論文の **Appendix C**（Remark 6.1）の初等経路（Chebyshev の上界、Mertens の評価、奇数添字の対数平均）をたどっており、論文本文の素数定理（Prime Number Theorem）を用いた証明および複素解析による議論は形式化していません。
- **数値検証**：論文の検証スクリプト `verify_constants.py` が担う数値不等式の検証は、Lean 内部の計算可能な有理区間証明書（健全性を証明した検査関数と `decide +kernel`）が担っています。`native_decide` や外部数値オラクルは使用していません。
- **独立カーネル検査の範囲**：外部カーネル（`nanoda_bin 0.4.17`）による再検査の範囲は、本プロジェクト宣言の依存先（依存閉包内の Mathlib 宣言・証明項を含む）までであり、Mathlib 全体を再ビルド・再検査したものではありません。
- **検証マシン**：独立最終検収における再ビルドと独立外部カーネルによる検査は、同一のマシン上で実施しました。

## 版の対応

- **Release `v1.0`** に論文 **v4**（`catalan_s2_s3_irrationality_20261211_v4.pdf`, `catalan_s2_s3_irrationality_20261211_v4.tex`）を収録・対応づけています。

## 入手と照合

GitHub Release `v1.0` では、以下の 4 ファイルを配布します。

1. Lean プロジェクトのアーカイブ（`.zip`、Lean プロジェクト本体のみ）
2. 論文 PDF（`catalan_s2_s3_irrationality_20261211_v4.pdf`）
3. 論文 TeX ソース（`catalan_s2_s3_irrationality_20261211_v4.tex`）
4. チェックサム一覧（`SHA256SUMS.txt`）

4 ファイルを同じディレクトリにダウンロードしたうえで、次のコマンドで SHA-256 を照合できます。

```sh
shasum -a 256 -c SHA256SUMS.txt
```

## ディレクトリ構成

- `CatalanIrrationalityLean.lean`, `CatalanIrrationalityLean/` — Lean 4 形式化ソース（`Defs`, `Approximants`, `Denominator`, `Mertens`, `Numerical`, `Arithmetic`, `Analytic`, `Theorem`, `Main`）
- `Audit.lean` — 公開 4 定理の型検査および非 `private` 全 279 宣言の `#print axioms` を実行する監査ドライバ
- `scripts/audit.py` — 字句監査・言明ハッシュ照合・カーネル公理監査スクリプト（`--strict` モードで `sorry`・禁じ手・言明変更・非標準公理を全面拒否）
- `audit/` — 独立検証用入力ファイル一式（`Audit.lean`, `CompareTypes.lean`, `ProjectAxioms.lean`, `export-roots.txt`, `nanoda-config.json`）
- `paper/` — 論文 v4（`catalan_s2_s3_irrationality_20261211_v4.tex`, `catalan_s2_s3_irrationality_20261211_v4.pdf`）
- `reports/` — 凍結言明ハッシュロック（`locks.json`）、ツールチェーン記録（`versions.json`）、独立最終検収および外部カーネル `nanoda_bin` 検査証跡（`m4-acceptance/`）、v1.0 公開ツリーでのビルド・監査記録（`v1.0/`）
- `.github/workflows/ci.yml` — `lake build`・`scripts/audit.py --strict`・`Audit.lean`・`audit/` 検査を自動実行する CI 設定

## 実行環境

- **Lean 4**: `leanprover/lean4:v4.36.0`（commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`、`lean-toolchain` に固定）
- **Mathlib**: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（`lake-manifest.json` に固定）
- **Python**: Python 3（標準ライブラリのみ、`scripts/audit.py` 用）

## 再現・検証手順

[Elan](https://github.com/leanprover/elan) を導入した環境で本リポジトリを展開またはクローンし、`lakefile.toml` があるディレクトリへ移動します。Mathlib のローカルキャッシュがない場合は、先に `lake exe cache get` で事前ビルド済み `.olean` を取得してください。

### 1. ビルド・strict 監査・`Audit.lean` コンパイル

```sh
lake build
python3 scripts/audit.py --strict --output-dir reports/local
lake env lean Audit.lean
```

（出力先に `reports/local` を指定することで、記録済みの `reports/v1.0` を上書きせずに検証できます。）

### 2. 独立型照合・全宣言公理検査（`audit/`）

```sh
lake env lean audit/Audit.lean
lake env lean audit/CompareTypes.lean
lake env lean audit/ProjectAxioms.lean
```

### 3. 独立外部カーネルによる再検査（`leanexport` + `nanoda_bin`）

Lean v4.36.0 ツールチェーン同梱の `leanexport` および `nanoda_bin 0.4.17` を使用します（ツールチェーンの `bin` ディレクトリを `PATH` に通した状態で実行）。

```bash
export_names=()
while IFS= read -r name; do
  export_names+=("$name")
done < audit/export-roots.txt
lake env leanexport CatalanIrrationalityLean -- \
  "${export_names[@]}" > m4.export.ndjson
nanoda_bin audit/nanoda-config.json
```

独立最終検収（`reports/m4-acceptance/`）では、書き出された依存閉包 `m4.export.ndjson`（6,742,164 行、360,648,559 バイト、SHA-256 `3ad184900d7efbef85d740654bb25c07de9445fa813b62b0e20ecc1d7131e959`）の全 48,472 宣言を `nanoda_bin 0.4.17` が標準 3 公理（`propext`, `Classical.choice`, `Quot.sound`）許可リストのもとエラー 0 で再検査しています。

### 4. 論文 PDF の再現ビルド

```sh
cd paper
export SOURCE_DATE_EPOCH=1796828400
export FORCE_SOURCE_DATE=1
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  catalan_s2_s3_irrationality_20261211_v4.tex
```

## AI の担当

本研究、論文執筆、および Lean 4 形式化は、人間による統括・指示のもと AI システムが遂行しました。

- **研究および論文**：**Gemini 4 Neon**（Google）が $S_2, S_3$ 両級数の元の無理性証明を構築しました。**Claude Opus 5.5**（Anthropic）および **GPT-6**（OpenAI）が査読・最適化・補助（文献調査、短縮改訂、`verify_constants.py` 作成、DHK 条件の検証、原稿整形・コンパイル、Appendix C の執筆等）を担当しました。
- **Lean 4 形式化**：**Gemini** が M0（言明凍結）・M1・M2・M3-V・統合・M4（`T1`〜`T3` および公開主定理）を担当し、**GPT** が設計図・`A1`〜`A10`・独立検収（再ビルドおよび外部カーネル検査）を担当しました。**Claude** は統括・言明照合・監査記録の照合を担当し、Lean 自体は実行せず他のエージェントの記録をもとに最終確定しました。

No human expert has reviewed the mathematics or the formalization.

## ライセンス

- **コードおよび形式化**（`CatalanIrrationalityLean/`, `scripts/`, `audit/`, `Audit.lean`, 設定ファイル）: [Apache License 2.0](LICENSE)
- **論文**（`paper/`）: [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-paper)

リポジトリ: <https://github.com/tyenopa/catalan-squared-cubed-reciprocal-irrationality>
