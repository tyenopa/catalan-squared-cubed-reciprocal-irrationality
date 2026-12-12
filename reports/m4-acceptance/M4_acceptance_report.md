# カタラン数逆数和 Lean M4 公開候補の独立最終検収

2026年12月11日（JST）

対象 ZIP は `CatalanIrrationalityLean_M4_20261211.zip`。照合した SHA-256 は `533d1d2e4f6d47b299957cffc69d46a711b2aeec86daae4eb0b2995b7bcff7e9`。

## (a) 別担当者による再ビルドと厳格監査 ［検証済］

| 検査 | 結果 |
| --- | --- |
| `lake build` | 終了コード0。プロジェクトを空のディレクトリに展開し、既存のプロジェクト成果物がない状態からビルドした。実時間 837.140 秒、macOS が報告した子プロセスの最大 RSS は 1,419,919,360 バイト。 |
| `python3 scripts/audit.py --strict --output-dir reports/independent` | 終了コード0。照会 279 宣言、`sorry` 0件、`sorryAx` 依存0件、エラー0件。 |
| 自作の `Audit.lean` | 終了コード0。Mathlib の `catalan`、`Summable`、`Irrational`、`tsum` で公開4定理の型を明記し、4つの `example` で使用した。 |
| 独立に実行した `#print axioms` | 公開4定理と T1〜T3 の全7件がそれぞれ `propext`、`Classical.choice`、`Quot.sound` の3公理のみに依存。 |

Lean は `lean-toolchain` 固定の4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）。`lake-manifest.json` の依存9件について HEAD、取得元、追跡ソースに変更がないことを確認し、依存側のビルドキャッシュを再利用した。Mathlib の固定コミットは `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。ビルドにはリンター等の警告がある。

### 凍結言明の照合

M0 の ZIP と以前の独立ビルドに使ったソースおよび固定ファイルがバイト単位で一致することを確認した。実ソースから言明ハッシュを再計算し、M0 と M4 の両方で設計図42件・公開4件の各ロックと一致した。両版の `#check` では M0 から公開4件と設計図の41件が一致した。差分は M1 で承認された N1 の1件に限られ、M4 の設計図42件は M1 の実ソースとすべて一致した。N1 は M0 の存在型の包含区間から、計算可能な `logEnclose` が返す区間の健全性へ変更された。比較した全ハッシュ、両版の型出力と N1 の差分を証跡に収録した。

### 監査スクリプトの差分

- `private` の除外により、スクリプト単体が個別に照会する範囲は狭くなった。旧式の照会はソース名から組み立てた名前を渡し、Lean 内部の private 名を解決しない方式だった。対象7定理に対する推移的な公理検査は維持される。追加で、環境から実際の名前を得て安全な宣言 1,622 件を検査し、そのうち 360 件の private 名の宣言も含めた。明示的に `private` と書かれた97件をすべて照合した。全件が標準の3公理の範囲内だった。したがって、M4 の受け入れ検査では個別照会から外れた範囲も確認した。
- `main_unchanged_from_M0` と `main_matches_lock` は JSON の表示項目。前者は M0 のファイルハッシュ、後者は M4 のロックを参照する。結果はそれぞれ `false` と `true`。両値を実ファイルから独立に再計算した。M0 と M4 の `Main.lean` の差分は4定理の証明本体で、公開・設計図の言明ハッシュを照合する条件は同じだった。中間版の `mode` 表示も変更されている。厳格モードの拒否条件は変わらない。

### `set_option` の4箇所

| ソース位置 | 設定 | 適用範囲 |
| --- | --- | --- |
| `Analytic.lean:16` | `maxHeartbeats 3000000` | ファイルスコープで以後のコマンドに作用 |
| `Approximants.lean:1147` | `maxHeartbeats 800000 in` | B5 |
| `Arithmetic.lean:1711` | `maxHeartbeats 800000 in` | V6 |
| `Arithmetic.lean:2481` | `maxHeartbeats 800000 in` | V7 |

いずれもコマンドごとの計算資源の上限を引き上げる。型検査の受理条件や公理の許可リストを変更するオプションはなかった。

## (b) 独立カーネルによる再検査 ［検証済］

Lean 4.36.0 同梱の `leanexport`（書き出し元識別子 `lean4export`、NDJSON 形式3.1.0）で、Lean 環境上で列挙した安全なプロジェクト宣言とその推移依存を出力した。Rust 実装の独立型検査器 `nanoda_bin 0.4.17` が 48,472 宣言を再検査し、エラー0、終了コード0だった。許可リストは `propext`、`Classical.choice`、`Quot.sound`。`unpermitted_axiom_hard_error=true` と `unsafe_permit_all_axioms=false` を設定した。書き出し中の公理宣言もこの3つだけだった。`sorryAx` を含む別の入力は同じ許可方針で終了コード1となった。

| 記録 | 値 |
| --- | --- |
| `m4.export.ndjson` の SHA-256 | `3ad184900d7efbef85d740654bb25c07de9445fa813b62b0e20ecc1d7131e959` |
| 書き出し行数 | 6,742,164 |
| 書き出しサイズ | 360,648,559 バイト |
| 書き出しの起点 | 1,622 プロジェクト宣言（private 名 360 件を含む） |
| エクスポーター `leanexport` の SHA-256 | `f636fac376b5e32381aa32aa90e4a51e4092176b2a9ad28bc7d7c74d61237897` |
| 検査器 `nanoda_bin` の SHA-256 | `85daddc584afe0d8fa28e18d4c566219bc3c8ddd8b0d43b90285a8f5b35faf2c` |

Lean がコンパイル用に生成した `_unsafe_rec` 4件と `ctorIdx._impl` 2件は、書き出しの起点から除いた。名前と Lean 環境上の `unsafe`・`partial` 区分は宣言照会ログに記録した。

バイナリはインストール済みの Lean 4.36.0 の macOS AArch64 ツールチェーン同梱品を使用し、実行したファイル自体の SHA-256 を計算した。型検査器は Lean 本体とは別実装である。入手元と上流は [Lean v4.36.0 配布ページ](https://github.com/leanprover/lean4/releases/tag/v4.36.0)、[Lean の書き出し実装](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport.lean)、[nanoda_lib](https://github.com/ammkrn/nanoda_lib)。

(a) では Mathlib 等の `.olean` をキャッシュから読み込んだ。(b) では、書き出した推移依存に含まれる Mathlib の宣言とその証明項も NDJSON から再検査した。`catalan`、`Irrational`、`Real.log` の所属と出力への収録を照合した。検査範囲は当該プロジェクトが必要とする依存閉包までであり、Mathlib 全体のソース再ビルドや、閉包外の定理の型検査は含まない。

## 提出記録

添付 ZIP にビルドログ全文、厳格監査の `audit.json` と `axioms.log`、自作 `Audit.lean` とその公理出力、型とハッシュの照合記録、独立カーネルの設定・出力・バイナリ情報、実行コマンドと検査用ソースを収録した。書き出し本体の証跡は SHA-256、行数、対象宣言情報で記録した。
