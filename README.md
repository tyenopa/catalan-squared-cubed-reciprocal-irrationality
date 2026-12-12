# Irrationality of $\sum_{m=0}^{\infty} C_m^{-2}$ and $\sum_{m=0}^{\infty} C_m^{-3}$ (Lean 4 Formalization)

[日本語版 README (README_ja.md)](README_ja.md)

This repository contains the complete, unconditional Lean 4 / Mathlib formalization and companion paper v4 ([PDF](paper/catalan_s2_s3_irrationality_20261211_v4.pdf) / [TeX](paper/catalan_s2_s3_irrationality_20261211_v4.tex)) proving the irrationality of the reciprocal squared and cubed Catalan series:

$$S_2 = \sum_{m=0}^{\infty} \frac{1}{C_m^2}, \qquad S_3 = \sum_{m=0}^{\infty} \frac{1}{C_m^3}, \qquad C_m = \frac{1}{m+1}\binom{2m}{m}.$$

## Public Main Theorems and Correspondence with the Paper

Defined in `CatalanIrrationalityLean/Main.lean` using only standard Mathlib definitions (`catalan`, `Summable`, `Irrational`, `tsum`):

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

These four public statements correspond directly to **Theorem 1** of the companion paper (irrationality of $S_2$ and $S_3$) together with the convergence (`Summable`) of both series over $m \ge 0$. All 4 public theorems, all 42 blueprint theorems, and all audited project declarations depend strictly on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `sorry_count = 0`.

## Scope of the Formalization

- **Proof route**: The Lean formalization follows the elementary route in **Appendix C** (Remark 6.1) of the paper—using Chebyshev's upper bound, Mertens' estimate, and a logarithmic average over odd indices—avoiding both the Prime Number Theorem and complex analysis. The Prime Number Theorem proof in the main body of the paper is not formalized.
- **Numerical verification**: The role of the paper's Python script `verify_constants.py` is carried out inside Lean itself by computable rational interval certificates (`decide +kernel`) with kernel-checked soundness lemmas; `native_decide` and external numeric oracles are not used.
- **Independent kernel check scope**: The external kernel check (`nanoda_bin 0.4.17`) verified the transitive dependency closure of the exported project declarations (including the Mathlib declarations and proof terms used in that closure), not the entirety of Mathlib.
- **Verification environment**: The acceptance rebuild and the independent external kernel check were performed on the same machine.

## Version Correspondence

- **Release `v1.0`** includes companion paper **v4** (`catalan_s2_s3_irrationality_20261211_v4.pdf` and `catalan_s2_s3_irrationality_20261211_v4.tex`).

## Obtaining and Verifying Release Files

GitHub Release `v1.0` distributes four files:

1. The Lean project source archive (`.zip`, Lean project only)
2. The companion paper PDF (`catalan_s2_s3_irrationality_20261211_v4.pdf`)
3. The companion paper TeX source (`catalan_s2_s3_irrationality_20261211_v4.tex`)
4. The SHA-256 checksum manifest (`SHA256SUMS.txt`)

After downloading all four files into the same directory, verify their integrity with:

```sh
shasum -a 256 -c SHA256SUMS.txt
```

## Repository Layout

- `CatalanIrrationalityLean.lean`, `CatalanIrrationalityLean/` — Lean 4 formalization (`Defs`, `Approximants`, `Denominator`, `Mertens`, `Numerical`, `Arithmetic`, `Analytic`, `Theorem`, `Main`).
- `Audit.lean` — Generated axiom-audit driver verifying all 4 public theorem types and `#print axioms` for all 279 non-private project declarations.
- `scripts/audit.py` — Lexical, statement-hash lock, and kernel axiom audit script (`--strict` rejects any `sorry`, forbidden tokens, statement drift, or non-standard axioms).
- `audit/` — Independent verification inputs (`Audit.lean`, `CompareTypes.lean`, `ProjectAxioms.lean`, `export-roots.txt`, `nanoda-config.json`).
- `paper/` — Companion paper v4 (`catalan_s2_s3_irrationality_20261211_v4.tex` and `catalan_s2_s3_irrationality_20261211_v4.pdf`).
- `reports/` — Frozen statement-hash locks (`locks.json`), pinned toolchain metadata (`versions.json`), independent M4 acceptance & `nanoda_bin` kernel-check evidence (`m4-acceptance/`), and v1.0 release build/audit logs (`v1.0/`).
- `.github/workflows/ci.yml` — Continuous integration workflow running `lake build`, `scripts/audit.py --strict`, `Audit.lean`, and the `audit/` checks.

## Environment

- **Lean 4**: `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, pinned in `lean-toolchain`)
- **Mathlib**: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in `lake-manifest.json`)
- **Python**: Python 3 (standard library only, for `scripts/audit.py`)

## Verification and Reproduction

Install [Elan](https://github.com/leanprover/elan), unpack or clone this repository, and enter the directory containing `lakefile.toml`. If starting without a local Mathlib build cache, fetch precompiled `.olean` files first with `lake exe cache get`.

### 1. Build, strict audit, and `Audit.lean` verification

```sh
lake build
python3 scripts/audit.py --strict --output-dir reports/local
lake env lean Audit.lean
```

(Writing to `reports/local` preserves the recorded release logs in `reports/v1.0`.)

### 2. Independent type and axiom checks (`audit/`)

```sh
lake env lean audit/Audit.lean
lake env lean audit/CompareTypes.lean
lake env lean audit/ProjectAxioms.lean
```

### 3. Independent external kernel check (`leanexport` + `nanoda_bin`)

Using `leanexport` and `nanoda_bin 0.4.17` from the pinned Lean v4.36.0 toolchain (with the toolchain `bin` directory on `PATH`):

```bash
export_names=()
while IFS= read -r name; do
  export_names+=("$name")
done < audit/export-roots.txt
lake env leanexport CatalanIrrationalityLean -- \
  "${export_names[@]}" > m4.export.ndjson
nanoda_bin audit/nanoda-config.json
```

In the recorded acceptance run (`reports/m4-acceptance/`), `nanoda_bin 0.4.17` checked 48,472 declarations across the transitive dependency closure (`m4.export.ndjson`: 6,742,164 lines, 360,648,559 bytes, SHA-256 `3ad184900d7efbef85d740654bb25c07de9445fa813b62b0e20ecc1d7131e959`) with 0 errors under the strict 3-axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`).

### 4. Rebuilding the paper PDF

```sh
cd paper
export SOURCE_DATE_EPOCH=1796828400
export FORCE_SOURCE_DATE=1
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  catalan_s2_s3_irrationality_20261211_v4.tex
```

## Statement on AI Contributions

AI systems conducted the mathematical research, manuscript preparation, and Lean 4 formalization under human overall supervision and instructions:

- **Mathematical research and paper**: **Gemini 4 Neon** (Google) developed the original irrationality proofs for both $S_2$ and $S_3$. **Claude Opus 5.5** (Anthropic) and **GPT-6** (OpenAI) performed review, optimization, and supporting work (literature checks, shortened revision, `verify_constants.py`, checking the David–Hirata-Kohno–Kawashima criteria, manuscript preparation/compilation, and Appendix C).
- **Lean 4 formalization**: **Gemini** handled M0 (statement freeze), M1, M2, M3-V, module integration, and M4 (`T1`–`T3` and the four public main theorems). **GPT** wrote the blueprint, implemented `A1`–`A10`, and executed the independent acceptance rebuilds and external kernel checks. **Claude** coordinated the formalization, verified statement locks, and reconciled the audit records without running Lean itself, basing final acceptance on the records produced by the other agents.

No human expert has reviewed the mathematics or the formalization.

## Licenses

- **Code and formalization** (`CatalanIrrationalityLean/`, `scripts/`, `audit/`, `Audit.lean`, configuration files): [Apache License 2.0](LICENSE)
- **Paper** (`paper/`): [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-paper)

Repository: <https://github.com/tyenopa/catalan-squared-cubed-reciprocal-irrationality>
