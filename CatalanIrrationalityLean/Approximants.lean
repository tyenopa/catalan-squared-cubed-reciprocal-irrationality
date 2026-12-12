import CatalanIrrationalityLean.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blueprint §2.1 & Appendix B: Approximants, Padé vanishing via `fwdDiff`, and algebraic residues

Covers blueprint IDs: `B1`, `B2`, `B3`, `B4a`, `B4b`, `B4c`, `B4`, `B5`.
-/

namespace CatalanIrrationality

open scoped BigOperators Nat
open Polynomial

/-! ### Helper lemmas for `B1`–`B5` -/

lemma oddDoubleFact_pos (r : ℕ) : 0 < oddDoubleFact r := by
  cases r with
  | zero => decide
  | succ r =>
    simp only [oddDoubleFact]
    exact Nat.doubleFactorial_pos _

lemma oddDoubleFact_odd (r : ℕ) : Odd (oddDoubleFact r) := by
  induction r with
  | zero => exact ⟨0, rfl⟩
  | succ r ih =>
    cases r with
    | zero => exact ⟨0, rfl⟩
    | succ r =>
      have hstep : oddDoubleFact (r + 2) = (2 * (r + 1) + 1) * oddDoubleFact (r + 1) := by
        simp only [oddDoubleFact]
        have : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
        rw [this, Nat.doubleFactorial_add_two]
      rw [hstep]
      exact Odd.mul ⟨r + 1, by ring⟩ ih

lemma oddDoubleFact_succ (r : ℕ) :
    oddDoubleFact (r + 1) = (2 * r + 1) * oddDoubleFact r := by
  cases r with
  | zero => rfl
  | succ r =>
    simp only [oddDoubleFact]
    have : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
    rw [this, Nat.doubleFactorial_add_two]

lemma oddDoubleFact_add_prod (a b : ℕ) :
    oddDoubleFact (a + b) = oddDoubleFact a * ∏ r ∈ Finset.range b, (2 * (a + r) + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, oddDoubleFact_succ, ih, Finset.prod_range_succ]
    ring

lemma factorial_mul_centralBinom (m : ℕ) :
    Nat.factorial m * Nat.centralBinom m = 2 ^ m * oddDoubleFact m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hcb := Nat.succ_mul_centralBinom_succ m
    calc Nat.factorial (m + 1) * Nat.centralBinom (m + 1)
        = Nat.factorial m * ((m + 1) * Nat.centralBinom (m + 1)) := by
          rw [Nat.factorial_succ]; ring
      _ = Nat.factorial m * (2 * (2 * m + 1) * Nat.centralBinom m) := by rw [hcb]
      _ = 2 * (2 * m + 1) * (Nat.factorial m * Nat.centralBinom m) := by ring
      _ = 2 * (2 * m + 1) * (2 ^ m * oddDoubleFact m) := by rw [ih]
      _ = 2 ^ (m + 1) * oddDoubleFact (m + 1) := by
        rw [pow_succ', oddDoubleFact_succ]; ring

lemma fallingProd_mul_factorial (N j : ℕ) (hj : j ≤ N) :
    fallingProd N j * Nat.factorial (N - j) = Nat.factorial N := by
  induction j with
  | zero => simp [fallingProd]
  | succ j ih =>
    unfold fallingProd
    rw [Finset.prod_range_succ]
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    have hfac : Nat.factorial (N - j) = (N - j) * Nat.factorial (N - (j + 1)) := by
      rw [hsub, Nat.factorial_succ, ← hsub]
    calc (∏ r ∈ Finset.range j, (N - r)) * (N - j) * Nat.factorial (N - (j + 1))
        = fallingProd N j * ((N - j) * Nat.factorial (N - (j + 1))) := by unfold fallingProd; ring
      _ = fallingProd N j * Nat.factorial (N - j) := by rw [← hfac]
      _ = Nat.factorial N := ih (by omega)

lemma factorial_eq_mul_prod_Icc (a b : ℕ) (hab : a ≤ b) :
    Nat.factorial b = Nat.factorial a * ∏ u ∈ Finset.Icc (a + 1) b, u := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := by omega
      have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : b + 1 ∉ Finset.Icc (a + 1) b := by simp
      rw [hIcc, Finset.prod_insert hnotmem, Nat.factorial_succ, ih hab']
      ring

lemma succ_cube_le_eight_mul_two_pow (m : ℕ) : (m + 1) ^ 3 ≤ 8 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases lt_or_ge m 3 with hlt | hge
    · interval_cases m <;> norm_num
    · have h1 : (m + 2) ^ 3 ≤ 2 * (m + 1) ^ 3 := by
        have hm : 3 ≤ m := hge
        nlinarith [sq_nonneg (m : ℤ)]
      calc (m + 2) ^ 3 ≤ 2 * (m + 1) ^ 3 := h1
        _ ≤ 2 * (8 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 8 * 2 ^ (m + 1) := by rw [pow_succ']; ring

lemma two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ Nat.centralBinom m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hcb := Nat.succ_mul_centralBinom_succ m
    have h1 : (m + 1) * 2 ^ (m + 1) ≤ (m + 1) * Nat.centralBinom (m + 1) := by
      rw [hcb, pow_succ']
      have h2 : 2 * (m + 1) ≤ 2 * (2 * m + 1) := by omega
      calc (m + 1) * (2 * 2 ^ m) = 2 * (m + 1) * 2 ^ m := by ring
        _ ≤ 2 * (2 * m + 1) * Nat.centralBinom m :=
          Nat.mul_le_mul h2 ih
    exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos m)

lemma catalan_cast_eq (m : ℕ) :
    (catalan m : ℝ) = (Nat.centralBinom m : ℝ) / ((m : ℝ) + 1) := by
  have hdvd : (m + 1) ∣ Nat.centralBinom m := Nat.succ_dvd_centralBinom m
  have hcat := catalan_eq_centralBinom_div m
  have hmul : catalan m * (m + 1) = Nat.centralBinom m := by
    rw [hcat, Nat.div_mul_cancel hdvd]
  have hmulR : (catalan m : ℝ) * ((m : ℝ) + 1) = (Nat.centralBinom m : ℝ) := by
    exact_mod_cast hmul
  rw [eq_div_iff (by positivity : ((m : ℝ) + 1) ≠ 0)]
  exact hmulR

lemma summable_poly_centralBinom (s : ℕ) (hs : 2 ≤ s) (C : ℝ) (f : ℕ → ℝ)
    (hf : ∀ m : ℕ, |f m| ≤ C * ((m : ℝ) + 1) ^ 3) :
    Summable (fun m : ℕ => f m * (((Nat.centralBinom m : ℝ) ^ s)⁻¹)) := by
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hgeom : Summable (fun m : ℕ => (max C 0 * 8) * ((1 / 2 : ℝ) ^ m)) :=
    (summable_geometric_two).mul_left (max C 0 * 8)
  refine Summable.of_norm_bounded (g := fun m : ℕ => (max C 0 * 8) * ((1 / 2 : ℝ) ^ m)) hgeom ?_
  intro m
  have hcb_nn : (0 : ℝ) ≤ (Nat.centralBinom m : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_of_nonneg hcb_nn]
  have hcb_pos : (0 : ℝ) < (Nat.centralBinom m : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have hcb_ge : (2 : ℝ) ^ m ≤ (Nat.centralBinom m : ℝ) := by exact_mod_cast two_pow_le_centralBinom m
  have hpow_ge : (4 : ℝ) ^ m ≤ (Nat.centralBinom m : ℝ) ^ s := by
    calc (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ ((2 : ℝ) ^ m) ^ s := pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hs
      _ ≤ (Nat.centralBinom m : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hcb_ge s
  have hinv_le : ((Nat.centralBinom m : ℝ) ^ s)⁻¹ ≤ ((4 : ℝ) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) hpow_ge
  have hcube : ((m : ℝ) + 1) ^ 3 ≤ 8 * (2 : ℝ) ^ m := by
    exact_mod_cast succ_cube_le_eight_mul_two_pow m
  have hfm : |f m| ≤ max C 0 * ((m : ℝ) + 1) ^ 3 :=
    le_trans (hf m) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc |f m| * ((Nat.centralBinom m : ℝ) ^ s)⁻¹
      ≤ (max C 0 * ((m : ℝ) + 1) ^ 3) * ((4 : ℝ) ^ m)⁻¹ :=
        mul_le_mul hfm hinv_le (by positivity) (by positivity)
    _ ≤ (max C 0 * (8 * (2 : ℝ) ^ m)) * ((4 : ℝ) ^ m)⁻¹ := by
        gcongr
    _ = (max C 0 * 8) * ((1 / 2 : ℝ) ^ m) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv, one_div, inv_pow]
        have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h2ne]

/-- Blueprint `B1`: Basic parameter identities and index bounds for `n ≥ 1`. -/
theorem B1_param_identities (c : Case) (n : ℕ) (hn : 1 ≤ n) :
    Even c.D ∧ c.m1 = c.D + 1 ∧ (∑ i : Fin c.s, (c.m i - c.d i)) = c.D ∧
      c.J n ≤ c.D * n ∧ ∀ i : Fin c.s, c.J n ≤ c.d i * n + 1 := by
  cases c
  · refine ⟨⟨2, rfl⟩, rfl, ?_, ?_, ?_⟩
    · change (∑ i : Fin 2, (Case.s2.m i - Case.s2.d i)) = 4
      rw [Fin.sum_univ_two]; decide
    · dsimp [Case.J, Case.ds, Case.D]; omega
    · intro i; fin_cases i <;> dsimp [Case.J, Case.ds, Case.d] <;> omega
  · refine ⟨⟨6, rfl⟩, rfl, ?_, ?_, ?_⟩
    · change (∑ i : Fin 3, (Case.s3.m i - Case.s3.d i)) = 12
      rw [Fin.sum_univ_three]; decide
    · dsimp [Case.J, Case.ds, Case.D]; omega
    · intro i; fin_cases i <;> dsimp [Case.J, Case.ds, Case.d] <;> omega

/-- Blueprint `B2`: Absolute convergence of `S_s` and `ξ_s`, and the affine reduction
`15 S_2 = 4 + 12 ξ_2`, `63 S_3 = -8 + 72 ξ_3` (v2, eq. (1)). -/
theorem B2_summable_and_reduction (c : Case) :
    Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ c.s) ∧
      Summable (fun m : ℕ => W_real c (m : ℝ) * (((Nat.centralBinom m : ℝ) ^ c.s)⁻¹)) ∧
      (match c with
        | .s2 => 15 * S_sum .s2 = 4 + 12 * xi_sum .s2
        | .s3 => 63 * S_sum .s3 = -8 + 72 * xi_sum .s3) := by
  have hcat_eq : ∀ (s m : ℕ), ((catalan m : ℝ)⁻¹) ^ s =
      ((m : ℝ) + 1) ^ s * (((Nat.centralBinom m : ℝ) ^ s)⁻¹) := by
    intro s m
    rw [catalan_cast_eq, inv_div, div_pow, div_eq_mul_inv]
  have hshift : ∀ (s m : ℕ),
      ((m : ℝ) + 1) ^ s * (((Nat.centralBinom m : ℝ) ^ s)⁻¹) =
        (2 : ℝ) ^ s * (2 * (m : ℝ) + 1) ^ s * (((Nat.centralBinom (m + 1) : ℝ) ^ s)⁻¹) := by
    intro s m
    have hcb : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hpos1 : (Nat.centralBinom m : ℝ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos m).ne'
    have hpos2 : (Nat.centralBinom (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos (m + 1)).ne'
    have h1 : ((m : ℝ) + 1) / (Nat.centralBinom m : ℝ) =
        2 * (2 * (m : ℝ) + 1) / (Nat.centralBinom (m + 1) : ℝ) := by
      rw [div_eq_div_iff hpos1 hpos2]; linarith
    have hp := congrArg (· ^ s) h1
    rw [div_pow, div_pow, mul_pow, div_eq_mul_inv, div_eq_mul_inv] at hp
    exact hp
  cases c
  · have hS_sum : Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ Case.s2.s) := by
      simp_rw [hcat_eq]
      exact summable_poly_centralBinom 2 (by omega) 1 (fun m => ((m : ℝ) + 1) ^ 2) (fun m => by
        rw [abs_of_nonneg (by positivity), one_mul]
        have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        nlinarith)
    have hxi_sum : Summable (fun m : ℕ => W_real .s2 (m : ℝ) * (((Nat.centralBinom m : ℝ) ^ Case.s2.s)⁻¹)) := by
      exact summable_poly_centralBinom 2 (by omega) 5 (fun m => W_real .s2 (m : ℝ)) (fun m => by
        dsimp [W_real]
        rw [abs_of_nonneg (by positivity)]
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [sq_nonneg (m : ℝ)])
    refine ⟨hS_sum, hxi_sum, ?_⟩
    have hA_sum : Summable (fun k : ℕ => (16 * (k : ℝ) ^ 2 - 16 * (k : ℝ) + 4) * (((Nat.centralBinom k : ℝ) ^ 2)⁻¹)) :=
      summable_poly_centralBinom 2 (by omega) 36 _ (fun k => by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        rw [abs_le]; constructor <;> nlinarith)
    have hS_shift : S_sum .s2 = -4 + ∑' k : ℕ, (16 * (k : ℝ) ^ 2 - 16 * (k : ℝ) + 4) * (((Nat.centralBinom k : ℝ) ^ 2)⁻¹) := by
      have h1 : S_sum .s2 = ∑' m : ℕ, (4 * (2 * (m : ℝ) + 1) ^ 2) * (((Nat.centralBinom (m + 1) : ℝ) ^ 2)⁻¹) := by
        unfold S_sum
        congr 1; ext m
        dsimp [Case.s]; rw [hcat_eq, hshift]; norm_num
      have h2 := hA_sum.tsum_eq_zero_add
      have h0 : (16 * (0 : ℝ) ^ 2 - 16 * (0 : ℝ) + 4) * (((Nat.centralBinom 0 : ℝ) ^ 2)⁻¹) = 4 := by
        norm_num [Nat.centralBinom]
      have htail : (fun m : ℕ => (16 * ((m + 1 : ℕ) : ℝ) ^ 2 - 16 * ((m + 1 : ℕ) : ℝ) + 4) * (((Nat.centralBinom (m + 1) : ℝ) ^ 2)⁻¹)) =
          fun m : ℕ => (4 * (2 * (m : ℝ) + 1) ^ 2) * (((Nat.centralBinom (m + 1) : ℝ) ^ 2)⁻¹) := by
        ext m; push_cast; ring
      simp only [Nat.cast_zero] at h2
      rw [h0, htail] at h2
      linarith
    have hdiff : 16 * S_sum .s2 - (S_sum .s2 + 4) = 12 * xi_sum .s2 := by
      have h1 : S_sum .s2 + 4 = ∑' k : ℕ, (16 * (k : ℝ) ^ 2 - 16 * (k : ℝ) + 4) * (((Nat.centralBinom k : ℝ) ^ 2)⁻¹) := by
        linarith
      rw [h1]
      unfold S_sum xi_sum
      simp_rw [hcat_eq]
      rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub (by simpa [hcat_eq] using hS_sum.mul_left 16) hA_sum]
      congr 1; ext k
      dsimp [Case.s, W_real]
      ring
    linarith
  · have hS_sum : Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ Case.s3.s) := by
      simp_rw [hcat_eq]
      exact summable_poly_centralBinom 3 (by omega) 1 (fun m => ((m : ℝ) + 1) ^ 3) (fun m => by
        rw [abs_of_nonneg (by positivity), one_mul])
    have hxi_sum : Summable (fun m : ℕ => W_real .s3 (m : ℝ) * (((Nat.centralBinom m : ℝ) ^ Case.s3.s)⁻¹)) := by
      exact summable_poly_centralBinom 3 (by omega) 7 (fun m => W_real .s3 (m : ℝ)) (fun m => by
        dsimp [W_real]
        rw [abs_of_nonneg (by positivity)]
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [sq_nonneg (m : ℝ)])
    refine ⟨hS_sum, hxi_sum, ?_⟩
    have hA_sum : Summable (fun k : ℕ => (64 * (k : ℝ) ^ 3 - 96 * (k : ℝ) ^ 2 + 48 * (k : ℝ) - 8) * (((Nat.centralBinom k : ℝ) ^ 3)⁻¹)) :=
      summable_poly_centralBinom 3 (by omega) 216 _ (fun k => by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((k : ℝ) - 1)])
    have hS_shift : S_sum .s3 = 8 + ∑' k : ℕ, (64 * (k : ℝ) ^ 3 - 96 * (k : ℝ) ^ 2 + 48 * (k : ℝ) - 8) * (((Nat.centralBinom k : ℝ) ^ 3)⁻¹) := by
      have h1 : S_sum .s3 = ∑' m : ℕ, (8 * (2 * (m : ℝ) + 1) ^ 3) * (((Nat.centralBinom (m + 1) : ℝ) ^ 3)⁻¹) := by
        unfold S_sum
        congr 1; ext m
        dsimp [Case.s]; rw [hcat_eq, hshift]; norm_num
      have h2 := hA_sum.tsum_eq_zero_add
      have h0 : (64 * (0 : ℝ) ^ 3 - 96 * (0 : ℝ) ^ 2 + 48 * (0 : ℝ) - 8) * (((Nat.centralBinom 0 : ℝ) ^ 3)⁻¹) = -8 := by
        norm_num [Nat.centralBinom]
      have htail : (fun m : ℕ => (64 * ((m + 1 : ℕ) : ℝ) ^ 3 - 96 * ((m + 1 : ℕ) : ℝ) ^ 2 + 48 * ((m + 1 : ℕ) : ℝ) - 8) * (((Nat.centralBinom (m + 1) : ℝ) ^ 3)⁻¹)) =
          fun m : ℕ => (8 * (2 * (m : ℝ) + 1) ^ 3) * (((Nat.centralBinom (m + 1) : ℝ) ^ 3)⁻¹) := by
        ext m; push_cast; ring
      simp only [Nat.cast_zero] at h2
      rw [h0, htail] at h2
      linarith
    have hdiff : 64 * S_sum .s3 - (S_sum .s3 - 8) = 72 * xi_sum .s3 := by
      have h1 : S_sum .s3 - 8 = ∑' k : ℕ, (64 * (k : ℝ) ^ 3 - 96 * (k : ℝ) ^ 2 + 48 * (k : ℝ) - 8) * (((Nat.centralBinom k : ℝ) ^ 3)⁻¹) := by
        linarith
      rw [h1]
      unfold S_sum xi_sum
      simp_rw [hcat_eq]
      rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub (by simpa [hcat_eq] using hS_sum.mul_left 64) hA_sum]
      congr 1; ext k
      dsimp [Case.s, W_real]
      ring
    linarith

lemma W_rat_cast (c : Case) (x : ℚ) : (W_rat c x : ℝ) = W_real c (x : ℝ) := by
  cases c <;> simp [W_rat, W_real]

lemma bTerm_cast (c : Case) (m : ℕ) :
    (bTerm c m : ℝ) = (((Nat.centralBinom m : ℝ) ^ c.s)⁻¹) := by
  unfold bTerm; push_cast; rfl

lemma my_summable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) : Summable (fun k => ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma my_tsum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' k, ∑ i ∈ s, f i k) = ∑ i ∈ s, ∑' k, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [(hf i (Finset.mem_insert_self i s)).tsum_add
      (my_summable_finset_sum s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Blueprint `B3`: Positivity and oddness of `g_n`, divisibility `g_n ∣ q_j`,
and absolute remainder series representation `L_n(4⁻ˢ) = ∑_{k > Dn} c_k` (v2, eqs. (2)–(3)). -/
theorem B3_gcd_and_series (c : Case) (n : ℕ) (hn : 1 ≤ n) :
    0 < gcdCoeff c n ∧ Odd (gcdCoeff c n) ∧
      (∀ j ≤ c.J n, (gcdCoeff c n : ℤ) ∣ qCoeff c n j) ∧
      Summable (fun k : ℕ => (cCoeff c n (c.D * n + 1 + k) : ℝ)) ∧
      L_val c n = ∑' k : ℕ, (cCoeff c n (c.D * n + 1 + k) : ℝ) := by
  have hJ_le : c.J n ≤ c.D * n := (B1_param_identities c n hn).2.2.2.1
  have hq0 : qCoeff c n 0 = ∏ i : Fin c.s, (oddDoubleFact (c.m i * n) : ℤ) := by
    simp [qCoeff, fallingProd]
  have hq0_pos : 0 < (qCoeff c n 0).natAbs := by
    rw [hq0]
    have hprod_pos : (0 : ℤ) < ∏ i : Fin c.s, (oddDoubleFact (c.m i * n) : ℤ) :=
      Finset.prod_pos fun i _ => by exact_mod_cast oddDoubleFact_pos (c.m i * n)
    omega
  have hq0_odd : Odd (qCoeff c n 0).natAbs := by
    rw [hq0]
    have hcast : (∏ i : Fin c.s, (oddDoubleFact (c.m i * n) : ℤ)) =
        ((∏ i : Fin c.s, oddDoubleFact (c.m i * n) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, Int.natAbs_natCast]
    cases c
    · change Odd (∏ i : Fin 2, oddDoubleFact (Case.s2.m i * n))
      rw [Fin.prod_univ_two]; exact Odd.mul (oddDoubleFact_odd _) (oddDoubleFact_odd _)
    · change Odd (∏ i : Fin 3, oddDoubleFact (Case.s3.m i * n))
      rw [Fin.prod_univ_three]; exact Odd.mul (Odd.mul (oddDoubleFact_odd _) (oddDoubleFact_odd _)) (oddDoubleFact_odd _)
  have hdvd0 : gcdCoeff c n ∣ (qCoeff c n 0).natAbs :=
    Finset.gcd_dvd (Finset.mem_range.mpr (Nat.succ_pos _))
  have hg_pos : 0 < gcdCoeff c n := Nat.pos_of_dvd_of_pos hdvd0 hq0_pos
  have hg_odd : Odd (gcdCoeff c n) := by
    rcases hdvd0 with ⟨r, hr⟩
    rw [hr] at hq0_odd
    exact (Nat.odd_mul.mp hq0_odd).1
  have hdvd_all : ∀ j ≤ c.J n, (gcdCoeff c n : ℤ) ∣ qCoeff c n j := by
    intro j hj
    have h1 : gcdCoeff c n ∣ (qCoeff c n j).natAbs :=
      Finset.gcd_dvd (Finset.mem_range.mpr (by omega))
    exact Int.natCast_dvd.mpr h1
  have hxi_sum := (B2_summable_and_reduction c).2.1
  let f : ℕ → ℝ := fun m => W_real c (m : ℝ) * (((Nat.centralBinom m : ℝ) ^ c.s)⁻¹)
  let a : ℕ → ℝ := fun j => (QCoeff c n j : ℝ) * ((4 : ℝ) ^ (c.s * j))⁻¹
  have hc_eq : ∀ k : ℕ, (cCoeff c n (c.D * n + 1 + k) : ℝ) =
      ∑ j ∈ Finset.range (c.J n + 1), a j * f ((c.D * n + 1 - j) + k) := by
    intro k
    unfold cCoeff
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ c.D * n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hJ_le
    have hsub : c.D * n + 1 + k - j = (c.D * n + 1 - j) + k := by omega
    rw [hsub, W_rat_cast, bTerm_cast]
    dsimp only [a, f]
    push_cast
    ring
  have hterm_sum : ∀ j ∈ Finset.range (c.J n + 1),
      Summable (fun k : ℕ => a j * f ((c.D * n + 1 - j) + k)) := by
    intro j _
    have hshift : Summable (fun k : ℕ => f ((c.D * n + 1 - j) + k)) :=
      hxi_sum.comp_injective (fun _ _ h => Nat.add_left_cancel h)
    exact hshift.mul_left (a j)
  have hc_sum : Summable (fun k : ℕ => (cCoeff c n (c.D * n + 1 + k) : ℝ)) := by
    simp_rw [hc_eq]
    exact my_summable_finset_sum _ _ hterm_sum
  have hL_eq : L_val c n = ∑' k : ℕ, (cCoeff c n (c.D * n + 1 + k) : ℝ) := by
    simp_rw [hc_eq]
    rw [my_tsum_finset_sum _ _ hterm_sum]
    have hP_eq : (P_eval c n : ℝ) =
        ∑ j ∈ Finset.range (c.J n + 1), a j * ∑ m ∈ Finset.range (c.D * n + 1 - j), f m := by
      unfold P_eval
      push_cast
      have h1 : (∑ m ∈ Finset.range (c.D * n + 1),
          (W_rat c (m : ℚ) : ℝ) * (bTerm c m : ℝ) *
            ∑ j ∈ Finset.range (min (c.J n) (c.D * n - m) + 1), a j) =
          ∑ m ∈ Finset.range (c.D * n + 1),
            ∑ j ∈ Finset.range (c.J n + 1), if m + j ≤ c.D * n then f m * a j else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_le : m ≤ c.D * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [W_rat_cast, bTerm_cast, Finset.mul_sum]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun j _ => by dsimp only [f]; push_cast; rfl
        ext j
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      have h2 : (∑ j ∈ Finset.range (c.J n + 1),
          a j * ∑ m ∈ Finset.range (c.D * n + 1 - j), f m) =
          ∑ j ∈ Finset.range (c.J n + 1),
            ∑ m ∈ Finset.range (c.D * n + 1), if m + j ≤ c.D * n then f m * a j else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ c.D * n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hJ_le
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun m _ => mul_comm _ _
        ext m
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      simpa [a] using h1.trans ((Finset.sum_comm).trans h2.symm)
    have hQ_eq : (Q_eval c n : ℝ) * xi_sum c =
        ∑ j ∈ Finset.range (c.J n + 1), a j * ∑' m : ℕ, f m := by
      unfold Q_eval xi_sum
      push_cast
      rw [Finset.sum_mul]
    unfold L_val
    rw [hQ_eq, hP_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_left, ← mul_sub]
    congr 1
    have hsplit := hxi_sum.sum_add_tsum_nat_add (c.D * n + 1 - j)
    have hcomm : (fun k : ℕ => f (k + (c.D * n + 1 - j))) = fun k : ℕ => f ((c.D * n + 1 - j) + k) := by
      ext k; rw [Nat.add_comm]
    rw [hcomm] at hsplit
    linarith
  exact ⟨hg_pos, hg_odd, hdvd_all, hc_sum, hL_eq⟩

lemma qCoeff_bTerm_to_diffPoly (c : Case) (n k j : ℕ) (hn : 1 ≤ n)
    (hk1 : c.D * n < k) (hk2 : k ≤ c.m1 * n) (hj : j ≤ c.J n) :
    (qCoeff c n j : ℚ) * ((4 : ℚ) ^ (c.s * j))⁻¹ * W_rat c ((k - j : ℕ) : ℚ) * bTerm c (k - j) =
      ((2 : ℚ) ^ (c.s * k))⁻¹ * (-1 : ℚ) ^ j * (Nat.choose (c.D * n) j : ℚ) *
        (diffPoly c n k).eval (j : ℚ) := by
  have hB1 := B1_param_identities c n hn
  have hj_le_k : j ≤ k := by have := hB1.2.2.2.1; omega
  have hmi_ge : ∀ i : Fin c.s, k ≤ c.m i * n := by
    intro i
    have hm1_le : c.m1 ≤ c.m i := by cases c <;> fin_cases i <;> decide
    exact le_trans hk2 (Nat.mul_le_mul_right n hm1_le)
  have hdi_ge : ∀ i : Fin c.s, j ≤ c.d i * n + 1 := fun i => le_trans hj (hB1.2.2.2.2 i)
  have hdi_le_k : ∀ i : Fin c.s, c.d i * n + 1 ≤ k := by
    intro i
    have hd_le : c.d i ≤ c.D := by cases c <;> fin_cases i <;> decide
    have : c.d i * n ≤ c.D * n := Nat.mul_le_mul_right n hd_le
    omega
  have hW : (W_poly c).eval ((k : ℚ) - (j : ℚ)) = W_rat c ((k - j : ℕ) : ℚ) := by
    rw [Nat.cast_sub hj_le_k]
    cases c <;> simp [W_poly, W_rat]
  have hcb_eq : (Nat.centralBinom (k - j) : ℚ) =
      (2 : ℚ) ^ (k - j) * (oddDoubleFact (k - j) : ℚ) / (Nat.factorial (k - j) : ℚ) := by
    have hfac := factorial_mul_centralBinom (k - j)
    have hfacQ : (Nat.factorial (k - j) : ℚ) * (Nat.centralBinom (k - j) : ℚ) =
        (2 : ℚ) ^ (k - j) * (oddDoubleFact (k - j) : ℚ) := by exact_mod_cast hfac
    have hne : (Nat.factorial (k - j) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k - j)).ne'
    rw [eq_div_iff hne, mul_comm]; exact hfacQ
  have hfac_i : ∀ i : Fin c.s,
      (fallingProd (c.d i * n + 1) j : ℚ) * (Nat.factorial (k - j) : ℚ) =
        (Nat.factorial (c.d i * n + 1) : ℚ) *
          ∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - (j : ℚ)) := by
    intro i
    have hdi_g := hdi_ge i
    have hdi_l := hdi_le_k i
    have h1 := fallingProd_mul_factorial (c.d i * n + 1) j hdi_g
    have h2 := factorial_eq_mul_prod_Icc (c.d i * n + 1 - j) (k - j) (by omega)
    have hprod_eq : (∏ u ∈ Finset.Icc (c.d i * n + 1 - j + 1) (k - j), (u : ℚ)) =
        ∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - (j : ℚ)) := by
      refine Finset.prod_bij (fun u _ => u + j) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
      · intro u1 _ u2 _ h; omega
      · intro v hv; simp only [Finset.mem_Icc] at hv
        refine ⟨v - j, ?_, by omega⟩
        simp only [Finset.mem_Icc]; omega
      · intro u _; push_cast; ring
    have h1Q : (fallingProd (c.d i * n + 1) j : ℚ) * (Nat.factorial (c.d i * n + 1 - j) : ℚ) =
        (Nat.factorial (c.d i * n + 1) : ℚ) := by exact_mod_cast h1
    have h2Q : (Nat.factorial (k - j) : ℚ) =
        (Nat.factorial (c.d i * n + 1 - j) : ℚ) *
          ∏ u ∈ Finset.Icc (c.d i * n + 1 - j + 1) (k - j), (u : ℚ) := by
      rw [← Nat.cast_prod, ← Nat.cast_mul]; exact_mod_cast h2
    rw [h2Q, hprod_eq, ← mul_assoc, h1Q]
  have hodd_i : ∀ i : Fin c.s,
      (oddDoubleFact (c.m i * n - j) : ℚ) =
        (oddDoubleFact (k - j) : ℚ) *
          ∏ u ∈ Finset.Ico k (c.m i * n), ((2 * u + 1 : ℕ) - 2 * (j : ℚ)) := by
    intro i
    have hmi := hmi_ge i
    have hsplit : c.m i * n - j = (k - j) + (c.m i * n - k) := by omega
    rw [hsplit]
    have h1 := oddDoubleFact_add_prod (k - j) (c.m i * n - k)
    have h1Q : (oddDoubleFact ((k - j) + (c.m i * n - k)) : ℚ) =
        (oddDoubleFact (k - j) : ℚ) *
          ∏ r ∈ Finset.range (c.m i * n - k), ((2 * ((k - j) + r) + 1 : ℕ) : ℚ) := by
      exact_mod_cast h1
    rw [h1Q]
    congr 1
    refine Finset.prod_bij (fun r _ => k + r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Ico]; omega
    · intro r1 _ r2 _ h; omega
    · intro u hu; simp only [Finset.mem_Ico] at hu
      refine ⟨u - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _
      have hcast : (2 * ((k - j) + r) + 1 : ℕ) + 2 * j = 2 * (k + r) + 1 := by omega
      have hcastQ : ((2 * ((k - j) + r) + 1 : ℕ) : ℚ) + 2 * (j : ℚ) = ((2 * (k + r) + 1 : ℕ) : ℚ) := by
        exact_mod_cast hcast
      linarith
  have heval : (diffPoly c n k).eval (j : ℚ) =
      W_rat c ((k - j : ℕ) : ℚ) *
        ∏ i : Fin c.s,
          ((Nat.factorial (c.d i * n + 1) : ℚ) *
            (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - (j : ℚ))) *
            (∏ u ∈ Finset.Ico k (c.m i * n), (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ)))) := by
    unfold diffPoly
    simp only [eval_mul, eval_comp, eval_sub, eval_C, eval_X, eval_prod, hW]
  rw [heval]
  simp only [qCoeff, bTerm, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_prod, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcb_eq]
  have hodd_ne : (oddDoubleFact (k - j) : ℚ) ≠ 0 := by exact_mod_cast (oddDoubleFact_pos (k - j)).ne'
  have h2_ne : (2 : ℚ) ^ (k - j) ≠ 0 := by positivity
  have hfac_ne : (Nat.factorial (k - j) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k - j)).ne'
  have hprod_comb :
      (∏ i : Fin c.s, (fallingProd (c.d i * n + 1) j : ℚ)) *
      (∏ i : Fin c.s, (oddDoubleFact (c.m i * n - j) : ℚ)) *
      ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) ^ c.s =
      ∏ i : Fin c.s,
        ((Nat.factorial (c.d i * n + 1) : ℚ) *
          (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - (j : ℚ))) *
          (∏ u ∈ Finset.Ico k (c.m i * n), (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ)))) := by
    have hpow_prod : ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) ^ c.s =
        ∏ _i : Fin c.s, ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hodd_i i, ← hfac_i i]
    field_simp [hodd_ne]
  have hpow2 : (2 : ℚ) ^ (c.s * j) * ((4 : ℚ) ^ (c.s * j))⁻¹ * (((2 : ℚ) ^ (k - j)) ^ c.s)⁻¹ =
      ((2 : ℚ) ^ (c.s * k))⁻¹ := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    have hexp : 2 * (c.s * j) + (k - j) * c.s = c.s * j + c.s * k := by
      have : j * c.s ≤ k * c.s := Nat.mul_le_mul_right c.s hj_le_k
      have : (k - j) * c.s = k * c.s - j * c.s := Nat.sub_mul k j c.s
      have : c.s * j = j * c.s := Nat.mul_comm _ _
      have : c.s * k = k * c.s := Nat.mul_comm _ _
      omega
    have h2ne1 : (2 : ℚ) ^ (c.s * j) ≠ 0 := by positivity
    have h2ne2 : (2 : ℚ) ^ (c.s * k) ≠ 0 := by positivity
    rw [mul_assoc, ← mul_inv, ← pow_add, hexp, pow_add]
    field_simp [h2ne1, h2ne2]
  have hb_simp : (((2 : ℚ) ^ (k - j) * (oddDoubleFact (k - j) : ℚ) / (Nat.factorial (k - j) : ℚ)) ^ c.s)⁻¹ =
      (((2 : ℚ) ^ (k - j)) ^ c.s)⁻¹ * ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) ^ c.s := by
    rw [div_pow, inv_div, mul_pow, div_eq_mul_inv, mul_inv, div_pow, div_eq_mul_inv]
    ring
  rw [hb_simp]
  calc (-1 : ℚ) ^ j * (Nat.choose (c.D * n) j : ℚ) * (2 : ℚ) ^ (c.s * j) *
        (∏ i : Fin c.s, (fallingProd (c.d i * n + 1) j : ℚ)) *
        (∏ i : Fin c.s, (oddDoubleFact (c.m i * n - j) : ℚ)) *
        ((4 : ℚ) ^ (c.s * j))⁻¹ * W_rat c ((k - j : ℕ) : ℚ) *
        ((((2 : ℚ) ^ (k - j)) ^ c.s)⁻¹ * ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) ^ c.s)
      = ((2 : ℚ) ^ (c.s * j) * ((4 : ℚ) ^ (c.s * j))⁻¹ * (((2 : ℚ) ^ (k - j)) ^ c.s)⁻¹) *
        (-1 : ℚ) ^ j * (Nat.choose (c.D * n) j : ℚ) * W_rat c ((k - j : ℕ) : ℚ) *
        ((∏ i : Fin c.s, (fallingProd (c.d i * n + 1) j : ℚ)) *
         (∏ i : Fin c.s, (oddDoubleFact (c.m i * n - j) : ℚ)) *
         ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) ^ c.s) := by ring
    _ = ((2 : ℚ) ^ (c.s * k))⁻¹ * (-1 : ℚ) ^ j * (Nat.choose (c.D * n) j : ℚ) *
        (W_rat c ((k - j : ℕ) : ℚ) *
          ∏ i : Fin c.s,
            ((Nat.factorial (c.d i * n + 1) : ℚ) *
              (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - (j : ℚ))) *
              (∏ u ∈ Finset.Ico k (c.m i * n), (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ))))) := by
        rw [hpow2, hprod_comb]; ring

/-- Blueprint `B4a` (Appendix B, eq. (B.2)): Rewriting `g_n c_k` as an alternating binomial sum
over `0 ≤ j ≤ Dn` via zero-extension of `diffPoly` for `Dn < k ≤ m_1 n`. -/
theorem B4a_alternating_binom_sum (c : Case) (n k : ℕ) (hn : 1 ≤ n)
    (hk1 : c.D * n < k) (hk2 : k ≤ c.m1 * n) :
    (gcdCoeff c n : ℚ) * cCoeff c n k =
      ((2 : ℚ) ^ (c.s * k))⁻¹ *
        ∑ j ∈ Finset.range (c.D * n + 1),
          (-1 : ℚ) ^ j * (Nat.choose (c.D * n) j : ℚ) * (diffPoly c n k).eval (j : ℚ) := by
  have hB1 := B1_param_identities c n hn
  have hJ_le : c.J n ≤ c.D * n := hB1.2.2.2.1
  have hB3 := B3_gcd_and_series c n hn
  have hg_dvd := hB3.2.2.1
  unfold cCoeff
  rw [Finset.mul_sum, Finset.mul_sum]
  have hsub : Finset.range (c.J n + 1) ⊆ Finset.range (c.D * n + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ c.J n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hQ : (gcdCoeff c n : ℚ) * (QCoeff c n j : ℚ) = (qCoeff c n j : ℚ) := by
      unfold QCoeff
      have hdvd := hg_dvd j hj_le
      have hmul : (gcdCoeff c n : ℤ) * (qCoeff c n j / (gcdCoeff c n : ℤ)) = qCoeff c n j :=
        Int.mul_ediv_cancel' hdvd
      exact_mod_cast hmul
    calc (gcdCoeff c n : ℚ) * ((QCoeff c n j : ℚ) * ((4 : ℚ) ^ (c.s * j))⁻¹ *
            W_rat c ((k - j : ℕ) : ℚ) * bTerm c (k - j))
        = ((gcdCoeff c n : ℚ) * (QCoeff c n j : ℚ)) * ((4 : ℚ) ^ (c.s * j))⁻¹ *
            W_rat c ((k - j : ℕ) : ℚ) * bTerm c (k - j) := by ring
      _ = (qCoeff c n j : ℚ) * ((4 : ℚ) ^ (c.s * j))⁻¹ *
            W_rat c ((k - j : ℕ) : ℚ) * bTerm c (k - j) := by rw [hQ]
      _ = ((2 : ℚ) ^ (c.s * k))⁻¹ * (-1 : ℚ) ^ j * (Nat.choose (c.D * n) j : ℚ) *
            (diffPoly c n k).eval (j : ℚ) :=
          qCoeff_bTerm_to_diffPoly c n k j hn hk1 hk2 hj_le
      _ = ((2 : ℚ) ^ (c.s * k))⁻¹ *
            ((-1 : ℚ) ^ j * (Nat.choose (c.D * n) j : ℚ) * (diffPoly c n k).eval (j : ℚ)) := by ring
  · intro j hj1 hj2
    have hj_hi : j ≤ c.D * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
    have hj_lo : c.J n < j := by
      simp only [Finset.mem_range] at hj2; omega
    have hzero : (diffPoly c n k).eval (j : ℚ) = 0 := by
      unfold diffPoly
      rw [eval_mul, eval_prod]
      suffices h : ∏ i : Fin c.s,
          (Polynomial.C (Nat.factorial (c.d i * n + 1) : ℚ) *
            (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)) *
            (∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X))).eval (j : ℚ) = 0 by
        rw [h, mul_zero]
      let iLast : Fin c.s := match c with | .s2 => ⟨1, by decide⟩ | .s3 => ⟨2, by decide⟩
      have hds : c.d iLast = c.ds := by cases c <;> rfl
      refine Finset.prod_eq_zero (Finset.mem_univ iLast) ?_
      simp only [eval_mul, eval_prod, eval_sub, eval_C, eval_X]
      have hmem : j ∈ Finset.Icc (c.d iLast * n + 2) k := by
        rw [hds]; simp only [Finset.mem_Icc]
        dsimp [Case.J] at hj_lo; omega
      have hprod0 : (∏ u ∈ Finset.Icc (c.d iLast * n + 2) k, ((u : ℚ) - (j : ℚ))) = 0 :=
        Finset.prod_eq_zero hmem (sub_self _)
      rw [hprod0, mul_zero, zero_mul]
    rw [hzero, mul_zero, mul_zero]

lemma natDegree_prod_linear_le {ι : Type*} (s : Finset ι) (a b : ι → ℚ) :
    (∏ u ∈ s, (Polynomial.C (a u) - Polynomial.C (b u) * Polynomial.X)).natDegree ≤ s.card := by
  refine le_trans (Polynomial.natDegree_prod_le s _) ?_
  calc (∑ u ∈ s, (Polynomial.C (a u) - Polynomial.C (b u) * Polynomial.X).natDegree)
      ≤ ∑ _u ∈ s, 1 := by
        refine Finset.sum_le_sum fun u _ => ?_
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · simp
        · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
    _ = s.card := by simp

/-- Blueprint `B4b` (Appendix B, eq. (B.3)): Degree bound `deg P_k < Dn` for `Dn < k ≤ m_1 n`. -/
theorem B4b_diffPoly_degree_lt (c : Case) (n k : ℕ) (hn : 1 ≤ n)
    (hk1 : c.D * n < k) (hk2 : k ≤ c.m1 * n) :
    (diffPoly c n k).natDegree < c.D * n := by
  have hB1 := B1_param_identities c n hn
  unfold diffPoly
  have hW_deg : ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).natDegree ≤ c.s - 1 := by
    have hlin : (Polynomial.C (k : ℚ) - Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    have hWp : (W_poly c).natDegree ≤ c.s - 1 := by
      cases c
      · dsimp [W_poly, Case.s]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans Polynomial.natDegree_mul_le (by simp)
      · dsimp [W_poly, Case.s]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans Polynomial.natDegree_mul_le (by simp)
        · exact le_trans Polynomial.natDegree_mul_le (by simp)
    calc ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).natDegree
        ≤ (W_poly c).natDegree * (Polynomial.C (k : ℚ) - Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ (c.s - 1) * 1 := Nat.mul_le_mul hWp hlin
      _ = c.s - 1 := mul_one _
  have hprod_deg :
      (∏ i : Fin c.s,
        (Polynomial.C (Nat.factorial (c.d i * n + 1) : ℚ) *
          (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)) *
          (∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)))).natDegree ≤
      ∑ i : Fin c.s, (c.m i * n - c.d i * n - 1) := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    have h1 : (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)).natDegree ≤
        (Finset.Icc (c.d i * n + 2) k).card := by
      have heq : (fun u : ℕ => Polynomial.C (u : ℚ) - Polynomial.X) =
          fun u : ℕ => Polynomial.C (u : ℚ) - Polynomial.C 1 * Polynomial.X := by
        ext u; simp
      rw [heq]; exact natDegree_prod_linear_le _ _ _
    have h2 : (∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)).natDegree ≤
        (Finset.Ico k (c.m i * n)).card :=
      natDegree_prod_linear_le _ _ _
    have hdi_le : c.d i * n + 1 ≤ k := by
      have : c.d i ≤ c.D := by cases c <;> fin_cases i <;> decide
      have : c.d i * n ≤ c.D * n := Nat.mul_le_mul_right n this
      omega
    have hmi_ge : k ≤ c.m i * n := by
      have : c.m1 ≤ c.m i := by cases c <;> fin_cases i <;> decide
      exact le_trans hk2 (Nat.mul_le_mul_right n this)
    have hcard1 : (Finset.Icc (c.d i * n + 2) k).card = k - (c.d i * n + 1) := by
      rw [Nat.card_Icc]; omega
    have hcard2 : (Finset.Ico k (c.m i * n)).card = c.m i * n - k := Nat.card_Ico _ _
    refine le_trans Polynomial.natDegree_mul_le ?_
    refine le_trans (Nat.add_le_add Polynomial.natDegree_mul_le h2) ?_
    rw [Polynomial.natDegree_C, zero_add]
    rw [hcard1] at h1; rw [hcard2] at h2
    omega
  have hsum_val : (c.s - 1) + ∑ i : Fin c.s, (c.m i * n - c.d i * n - 1) = c.D * n - 1 := by
    cases c
    · change (2 - 1) + (∑ i : Fin 2, (Case.s2.m i * n - Case.s2.d i * n - 1)) = 4 * n - 1
      rw [Fin.sum_univ_two]
      dsimp [Case.m, Case.d]; omega
    · change (3 - 1) + (∑ i : Fin 3, (Case.s3.m i * n - Case.s3.d i * n - 1)) = 12 * n - 1
      rw [Fin.sum_univ_three]
      dsimp [Case.m, Case.d]; omega
  have hDn_pos : 1 ≤ c.D * n := by cases c <;> dsimp [Case.D] <;> omega
  have htot := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hW_deg hprod_deg)
  omega

lemma fwdDiff_poly_degree_lt (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) :
    (P.comp (Polynomial.X + 1) - P).natDegree < P.natDegree := by
  have hle : (P.comp (Polynomial.X + 1) - P).natDegree ≤ P.natDegree := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ le_rfl)
    calc (P.comp (Polynomial.X + 1)).natDegree
        ≤ P.natDegree * (Polynomial.X + 1 : Polynomial ℚ).natDegree := Polynomial.natDegree_comp_le
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ (by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp)))
      _ = P.natDegree := mul_one _
  by_contra hnot
  have heq : (P.comp (Polynomial.X + 1) - P).natDegree = P.natDegree := by omega
  have hlc : (P.comp (Polynomial.X + 1) - P).coeff P.natDegree = 0 := by
    rw [Polynomial.coeff_sub]
    have hmonic : (Polynomial.X + 1 : Polynomial ℚ).Monic := by
      simpa using Polynomial.monic_X_add_C (1 : ℚ)
    have hdeg1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_add_C (1 : ℚ)
    have hcomp_deg : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_comp, hdeg1, mul_one]
    have hcomp_lc : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by rw [hdeg1]; norm_num), hmonic.leadingCoeff, one_pow, mul_one]
    rw [Polynomial.leadingCoeff, hcomp_deg] at hcomp_lc
    rw [hcomp_lc, Polynomial.leadingCoeff, sub_self]
  have hne : (P.comp (Polynomial.X + 1) - P).coeff P.natDegree ≠ 0 := by
    rw [← heq]
    refine Polynomial.leadingCoeff_ne_zero.mpr ?_
    intro h0
    rw [h0, Polynomial.natDegree_zero] at heq
    omega
  exact hne hlc

lemma fwdDiff_iter_poly_eq_zero :
    ∀ N : ℕ, 1 ≤ N → ∀ P : Polynomial ℚ, P.natDegree < N →
      (fwdDiff (1 : ℚ))^[N] (fun x : ℚ => P.eval x) = 0 := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro hN P hdeg
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
    · have hconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hfd1 : fwdDiff (1 : ℚ) (fun x : ℚ => P.eval x) = 0 := by
        ext x; rw [hconst]; simp [fwdDiff]
      rw [Function.iterate_succ_apply, hfd1]
      clear ih hconst hfd1 hdeg h0 hN P
      induction N with
      | zero => rfl
      | succ N ihN =>
        rw [Function.iterate_succ_apply']
        rw [ihN]; ext x; simp [fwdDiff]
    · have hN1 : 1 ≤ N := by omega
      let Q : Polynomial ℚ := P.comp (Polynomial.X + 1) - P
      have hQ_deg : Q.natDegree < N := by
        have := fwdDiff_poly_degree_lt P hpos
        dsimp only [Q]; omega
      have hfd1 : fwdDiff (1 : ℚ) (fun x : ℚ => P.eval x) = fun x : ℚ => Q.eval x := by
        ext x
        simp only [fwdDiff, Q, eval_sub, eval_comp, eval_add, eval_X, eval_one, add_comm]
      rw [Function.iterate_succ_apply, hfd1]
      exact ih hN1 Q hQ_deg

/-- Blueprint `B4c` (Appendix B): Alternating binomial sum vanishes for every polynomial
of degree `< N`, proved via `fwdDiff 1`. -/
theorem B4c_fwdDiff_alternating_sum_eq_zero (N : ℕ) (hN : 1 ≤ N) (P : Polynomial ℚ)
    (hdeg : P.natDegree < N) :
    ∑ j ∈ Finset.range (N + 1), (-1 : ℚ) ^ j * (Nat.choose N j : ℚ) * P.eval (j : ℚ) = 0 := by
  have h0 := congrFun (fwdDiff_iter_poly_eq_zero N hN P hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at h0
  simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at h0
  have hmul := congrArg (fun x : ℚ => (-1 : ℚ) ^ N * x) h0
  rw [mul_zero, Finset.mul_sum] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsign : (-1 : ℚ) ^ N * (-1 : ℚ) ^ (N - j) = (-1 : ℚ) ^ j := by
    rw [← pow_add]
    have : N + (N - j) = 2 * (N - j) + j := by omega
    rw [this, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  calc (-1 : ℚ) ^ j * (Nat.choose N j : ℚ) * P.eval (j : ℚ)
      = ((-1 : ℚ) ^ N * (-1 : ℚ) ^ (N - j)) * (Nat.choose N j : ℚ) * P.eval (j : ℚ) := by rw [hsign]
    _ = (-1 : ℚ) ^ N * ((-1 : ℚ) ^ (N - j) * (Nat.choose N j : ℚ) * P.eval (j : ℚ)) := by ring

/-- Blueprint `B4` (v2, Lemma 2 first half): Padé vanishing `c_k = 0` for `Dn < k ≤ m_1 n`. -/
theorem B4_pade_vanishing (c : Case) (n k : ℕ) (hn : 1 ≤ n)
    (hk1 : c.D * n < k) (hk2 : k ≤ c.m1 * n) :
    cCoeff c n k = 0 := by
  have hB4a := B4a_alternating_binom_sum c n k hn hk1 hk2
  have hB4b := B4b_diffPoly_degree_lt c n k hn hk1 hk2
  have hDn : 1 ≤ c.D * n := by cases c <;> dsimp [Case.D] <;> omega
  have hB4c := B4c_fwdDiff_alternating_sum_eq_zero (c.D * n) hDn (diffPoly c n k) hB4b
  rw [hB4c, mul_zero] at hB4a
  have hg_pos : 0 < gcdCoeff c n := (B3_gcd_and_series c n hn).1
  have hg_ne : (gcdCoeff c n : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  exact (mul_eq_zero.mp hB4a).resolve_left hg_ne

/-! ### `B5`: Purely algebraic partial-fraction residue sum over `ℚ[X]` -/

/-- Explicit local Taylor jet `R` of degree `< m` (`m ∈ {1, 2, 3}`) such that
`(X - C a)^m ∣ (P - R * Q)` when `Q.eval a ≠ 0`. -/
noncomputable def localJet (P Q : Polynomial ℚ) (a : ℚ) : ℕ → Polynomial ℚ
  | 1 =>
    let c0 := P.eval a / Q.eval a
    Polynomial.C c0
  | 2 =>
    let q0 := Q.eval a
    let q1 := Q.derivative.eval a
    let c0 := P.eval a / q0
    let c1 := (P.derivative.eval a - c0 * q1) / q0
    Polynomial.C c0 + Polynomial.C c1 * (Polynomial.X - Polynomial.C a)
  | 3 =>
    let q0 := Q.eval a
    let q1 := Q.derivative.eval a
    let q2 := Q.derivative.derivative.eval a
    let c0 := P.eval a / q0
    let c1 := (P.derivative.eval a - c0 * q1) / q0
    let c2 := (P.derivative.derivative.eval a - 2 * c1 * q1 - c0 * q2) / (2 * q0)
    Polynomial.C c0 + Polynomial.C c1 * (Polynomial.X - Polynomial.C a) +
      Polynomial.C c2 * (Polynomial.X - Polynomial.C a) ^ 2
  | _ => 0

lemma localJet_natDegree_lt (P Q : Polynomial ℚ) (a : ℚ) (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    (localJet P Q a m).natDegree ≤ m - 1 := by
  interval_cases m
  · simp [localJet]
  · dsimp [localJet]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp [Polynomial.natDegree_X_sub_C]
  · dsimp [localJet]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X_sub_C])
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact le_trans (Polynomial.natDegree_pow_le) (by simp [Polynomial.natDegree_X_sub_C])

lemma localJet_dvd (P Q : Polynomial ℚ) (a : ℚ) (hQa : Q.eval a ≠ 0)
    (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    (Polynomial.X - Polynomial.C a) ^ m ∣ P - localJet P Q a m * Q := by
  have hdvd1 : ∀ F : Polynomial ℚ, F.eval a = 0 → (Polynomial.X - Polynomial.C a) ∣ F := fun F h =>
    Polynomial.dvd_iff_isRoot.mpr h
  have hdvd2 : ∀ F : Polynomial ℚ, F.eval a = 0 → F.derivative.eval a = 0 →
      (Polynomial.X - Polynomial.C a) ^ 2 ∣ F := by
    intro F h0 h1
    rcases hdvd1 F h0 with ⟨G, rfl⟩
    have hG0 : G.eval a = 0 := by
      have hd := congrArg (Polynomial.eval a) (@Polynomial.derivative_mul _ _ (Polynomial.X - Polynomial.C a) G)
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
      rw [h1] at hd; exact hd.symm
    rcases hdvd1 G hG0 with ⟨H, rfl⟩
    exact ⟨H, by ring⟩
  have hdvd3 : ∀ F : Polynomial ℚ, F.eval a = 0 → F.derivative.eval a = 0 →
      F.derivative.derivative.eval a = 0 → (Polynomial.X - Polynomial.C a) ^ 3 ∣ F := by
    intro F h0 h1 h2
    rcases hdvd2 F h0 h1 with ⟨G, rfl⟩
    have hG0 : G.eval a = 0 := by
      have hd1 : (((Polynomial.X - Polynomial.C a) ^ 2) * G).derivative =
          Polynomial.C 2 * (Polynomial.X - Polynomial.C a) * G +
            (Polynomial.X - Polynomial.C a) ^ 2 * G.derivative := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp [Polynomial.derivative_X_sub_C]
      have hd2 : (((Polynomial.X - Polynomial.C a) ^ 2) * G).derivative.derivative =
          Polynomial.C 2 * G + Polynomial.C 4 * (Polynomial.X - Polynomial.C a) * G.derivative +
            (Polynomial.X - Polynomial.C a) ^ 2 * G.derivative.derivative := by
        rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
          Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp [Polynomial.derivative_X_sub_C, map_ofNat]
        ring
      have hev := congrArg (Polynomial.eval a) hd2
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, eval_pow, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, zero_mul, add_zero] at hev
      rw [h2] at hev
      linarith
    rcases hdvd1 G hG0 with ⟨H, rfl⟩
    exact ⟨H, by ring⟩
  interval_cases m
  · rw [pow_one]
    refine hdvd1 _ ?_
    simp [localJet, hQa]
  · refine hdvd2 _ ?_ ?_
    · simp [localJet, hQa]
    · simp only [localJet, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
        zero_add, zero_mul, sub_zero, mul_one, eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self, mul_zero, add_zero]
      field_simp [hQa]; ring
  · refine hdvd3 _ ?_ ?_ ?_
    · simp [localJet, hQa]
    · simp only [localJet, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_C,
        Polynomial.derivative_X, zero_add, zero_mul, sub_zero, mul_one,
        eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, sub_self, mul_zero, zero_mul, add_zero]
      field_simp [hQa]; ring
    · simp only [localJet, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_C,
        Polynomial.derivative_X, Polynomial.derivative_zero, zero_add, zero_mul, sub_zero, mul_one,
        eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_natCast,
        sub_self, mul_zero, zero_mul, add_zero, Nat.cast_ofNat]
      field_simp [hQa]; ring

lemma isCoprime_X_sub_C_pow {a b : ℚ} (hab : a ≠ b) (m n : ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C a) ^ m) ((Polynomial.X - Polynomial.C b) ^ n) := by
  have h1 : IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
    refine ⟨Polynomial.C ((b - a)⁻¹), -Polynomial.C ((b - a)⁻¹), ?_⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have : Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b) =
        Polynomial.C ((b - a)⁻¹ * (b - a)) := by
      simp only [map_mul, map_sub]; ring
    rw [this, inv_mul_cancel₀ hne, map_one]
  exact (h1.pow_left).pow_right

lemma localJet_top_coeff (P Q : Polynomial ℚ) (a : ℚ) (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    (localJet P Q a m).coeff (m - 1) =
      match m with
      | 1 => P.eval a / Q.eval a
      | 2 => (P.derivative.eval a - (P.eval a / Q.eval a) * Q.derivative.eval a) / Q.eval a
      | 3 => (P.derivative.derivative.eval a -
          2 * ((P.derivative.eval a - (P.eval a / Q.eval a) * Q.derivative.eval a) / Q.eval a) * Q.derivative.eval a -
          (P.eval a / Q.eval a) * Q.derivative.derivative.eval a) / (2 * Q.eval a)
      | _ => 0 := by
  interval_cases m
  · simp [localJet]
  · simp [localJet, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  · simp only [localJet, Nat.reduceSub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h0 : (Polynomial.C (P.eval a / Q.eval a)).coeff 2 = 0 := by simp [Polynomial.coeff_C]
    have h1 : (Polynomial.X - Polynomial.C a).coeff 2 = 0 := by
      simp [Polynomial.coeff_X, Polynomial.coeff_C]
    have h2 : ((Polynomial.X - Polynomial.C a) ^ 2).coeff 2 = 1 := by
      rw [sq, sub_mul, mul_sub, mul_sub]
      simp [Polynomial.coeff_X_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    rw [h0, h1, h2]; ring

/-- Purely algebraic residue theorem over `ℚ[X]`: if `Q = ∏_{a ∈ S} (X - C a)^(m a)` with
`1 ≤ m a ≤ 3` and `deg P + 2 ≤ deg Q`, then the sum of the `(m a - 1)`-th local jet
coefficients of `P / Q_a` over `a ∈ S` is `0`. -/
lemma algebraic_sum_of_residues (S : Finset ℚ) (m : ℚ → ℕ)
    (hm1 : ∀ a ∈ S, 1 ≤ m a) (hm3 : ∀ a ∈ S, m a ≤ 3)
    (P : Polynomial ℚ) (hdeg : P.natDegree + 2 ≤ ∑ a ∈ S, m a) :
    let Q_of : ℚ → Polynomial ℚ := fun a => ∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b) ^ m b
    ∑ a ∈ S, (localJet P (Q_of a) a (m a)).coeff (m a - 1) = 0 := by
  intro Q_of
  let Q : Polynomial ℚ := ∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ m a
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic S _ fun a _ => (Polynomial.monic_X_sub_C a).pow (m a)
  have hQ_deg : Q.natDegree = ∑ a ∈ S, m a := by
    rw [Polynomial.natDegree_prod_of_monic S _ fun a _ => (Polynomial.monic_X_sub_C a).pow (m a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hQa_monic : ∀ a ∈ S, (Q_of a).Monic := fun a _ =>
    Polynomial.monic_prod_of_monic _ _ fun b _ => (Polynomial.monic_X_sub_C b).pow (m b)
  have hQa_deg : ∀ a ∈ S, (Q_of a).natDegree = (∑ b ∈ S, m b) - m a := by
    intro a ha
    rw [Polynomial.natDegree_prod_of_monic _ _ fun b _ => (Polynomial.monic_X_sub_C b).pow (m b)]
    have hsum := Finset.add_sum_erase S m ha
    have heq : (∑ b ∈ S.erase a, ((Polynomial.X - Polynomial.C b) ^ m b).natDegree) =
        ∑ b ∈ S.erase a, m b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [heq]; omega
  have hQa_ne : ∀ a ∈ S, (Q_of a).eval a ≠ 0 := by
    intro a ha
    dsimp only [Q_of]
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr hba.symm)
  let H : Polynomial ℚ := P - ∑ a ∈ S, localJet P (Q_of a) a (m a) * Q_of a
  have hQdvd : Q ∣ H := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact isCoprime_X_sub_C_pow hab (m a) (m b)
    · intro a ha
      have hsplit : H = (P - localJet P (Q_of a) a (m a) * Q_of a) -
          ∑ b ∈ S.erase a, localJet P (Q_of b) b (m b) * Q_of b := by
        dsimp only [H]
        rw [← Finset.add_sum_erase S (fun b => localJet P (Q_of b) b (m b) * Q_of b) ha]
        ring
      rw [hsplit]
      refine dvd_sub (localJet_dvd P (Q_of a) a (hQa_ne a ha) (m a) (hm1 a ha) (hm3 a ha)) ?_
      refine Finset.dvd_sum fun b hb => ?_
      have hmem : a ∈ S.erase b := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1.symm, ha⟩
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) _
  have hH_zero : H = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hQdvd hne
    have hH_lt : H.natDegree < Q.natDegree := by
      rw [hQ_deg]
      have hsum_lt : (∑ a ∈ S, localJet P (Q_of a) a (m a) * Q_of a).natDegree ≤ (∑ a ∈ S, m a) - 1 := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun a ha => ?_)
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h1 := localJet_natDegree_lt P (Q_of a) a (m a) (hm1 a ha) (hm3 a ha)
        have h2 := hQa_deg a ha
        have hma := hm1 a ha
        have hsum_ge : m a ≤ ∑ b ∈ S, m b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
        omega
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · omega
      · omega
    omega
  have hP_eq : P = ∑ a ∈ S, localJet P (Q_of a) a (m a) * Q_of a := sub_eq_zero.mp hH_zero
  let N : ℕ := (∑ a ∈ S, m a) - 1
  have hP_coeff : P.coeff N = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff_sum : ∀ (t : Finset ℚ) (g : ℚ → Polynomial ℚ),
      (∑ a ∈ t, g a).coeff N = ∑ a ∈ t, (g a).coeff N := by
    classical
    intro t g
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
  symm
  calc (0 : ℚ) = P.coeff N := hP_coeff.symm
    _ = (∑ a ∈ S, localJet P (Q_of a) a (m a) * Q_of a).coeff N :=
        congrArg (fun p : Polynomial ℚ => p.coeff N) hP_eq
    _ = ∑ a ∈ S, (localJet P (Q_of a) a (m a) * Q_of a).coeff N := hcoeff_sum S _
    _ = ∑ a ∈ S, (localJet P (Q_of a) a (m a)).coeff (m a - 1) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hma1 := hm1 a ha
      have hma3 := hm3 a ha
      have hsum_ge : m a ≤ ∑ b ∈ S, m b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
      have hN_eq : N = (m a - 1) + (Q_of a).natDegree := by
        rw [hQa_deg a ha]; dsimp only [N]; omega
      rw [hN_eq, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (m a - 1, (Q_of a).natDegree)]
      · rw [← Polynomial.leadingCoeff, (hQa_monic a ha).leadingCoeff, mul_one]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : m a - 1 < x.1
        · have := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (localJet_natDegree_lt P (Q_of a) a (m a) hma1 hma3) h1)
          rw [this, zero_mul]
        · have h2 : (Q_of a).natDegree < x.2 := by
            have : x.1 ≠ m a - 1 := by
              intro heq
              apply hne; ext; exact heq; omega
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_antidiagonal]

/-- Logarithmic derivative helpers for polynomial ratios at a non-root `a`:
matching `(P/Q)'/(P/Q)` and `((P/Q)'/(P/Q))'` with `localJet` coefficients for `m = 1, 2, 3`. -/
lemma deriv_div_eq_logDeriv (P Q : Polynomial ℚ) (a : ℚ) (hPa : P.eval a ≠ 0) (hQa : Q.eval a ≠ 0) :
    let u0 := P.eval a / Q.eval a
    let L1 := P.derivative.eval a / P.eval a - Q.derivative.eval a / Q.eval a
    let L2 := (P.derivative.derivative.eval a * P.eval a - (P.derivative.eval a) ^ 2) / (P.eval a) ^ 2 -
      (Q.derivative.derivative.eval a * Q.eval a - (Q.derivative.eval a) ^ 2) / (Q.eval a) ^ 2
    (P.derivative.eval a - u0 * Q.derivative.eval a) / Q.eval a = u0 * L1 ∧
    (P.derivative.derivative.eval a -
      2 * ((P.derivative.eval a - u0 * Q.derivative.eval a) / Q.eval a) * Q.derivative.eval a -
      u0 * Q.derivative.derivative.eval a) / (2 * Q.eval a) = u0 * (L1 ^ 2 + L2) / 2 := by
  dsimp only
  constructor <;> field_simp [hPa, hQa] <;> ring

lemma poly_logDeriv1_mul (f g : Polynomial ℚ) (a : ℚ)
    (hf : f.eval a ≠ 0) (hg : g.eval a ≠ 0) :
    (f * g).derivative.eval a / (f * g).eval a =
      f.derivative.eval a / f.eval a + g.derivative.eval a / g.eval a := by
  rw [Polynomial.derivative_mul, eval_add, eval_mul, eval_mul, eval_mul]
  field_simp [hf, hg]

lemma poly_logDeriv2_mul (f g : Polynomial ℚ) (a : ℚ)
    (hf : f.eval a ≠ 0) (hg : g.eval a ≠ 0) :
    ((f * g).derivative.derivative.eval a * (f * g).eval a - ((f * g).derivative.eval a) ^ 2) /
      ((f * g).eval a) ^ 2 =
      (f.derivative.derivative.eval a * f.eval a - (f.derivative.eval a) ^ 2) / (f.eval a) ^ 2 +
      (g.derivative.derivative.eval a * g.eval a - (g.derivative.eval a) ^ 2) / (g.eval a) ^ 2 := by
  have hd2 : (f * g).derivative.derivative =
      f.derivative.derivative * g + Polynomial.C 2 * f.derivative * g.derivative +
        f * g.derivative.derivative := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_mul]
    simp only [map_ofNat]
    ring
  rw [hd2, Polynomial.derivative_mul]
  simp only [eval_add, eval_mul, eval_C]
  field_simp [hf, hg]
  ring

lemma poly_logDeriv1_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (a : ℚ)
    (hf : ∀ i ∈ s, (f i).eval a ≠ 0) :
    (∏ i ∈ s, f i).derivative.eval a / (∏ i ∈ s, f i).eval a =
      ∑ i ∈ s, (f i).derivative.eval a / (f i).eval a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hfi : (f i).eval a ≠ 0 := hf i (Finset.mem_insert_self i s)
    have hfs : (∏ j ∈ s, f j).eval a ≠ 0 := by
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [poly_logDeriv1_mul (f i) (∏ j ∈ s, f j) a hfi hfs,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma poly_logDeriv2_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (a : ℚ)
    (hf : ∀ i ∈ s, (f i).eval a ≠ 0) :
    ((∏ i ∈ s, f i).derivative.derivative.eval a * (∏ i ∈ s, f i).eval a -
        ((∏ i ∈ s, f i).derivative.eval a) ^ 2) / ((∏ i ∈ s, f i).eval a) ^ 2 =
      ∑ i ∈ s, ((f i).derivative.derivative.eval a * (f i).eval a -
        ((f i).derivative.eval a) ^ 2) / ((f i).eval a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hfi : (f i).eval a ≠ 0 := hf i (Finset.mem_insert_self i s)
    have hfs : (∏ j ∈ s, f j).eval a ≠ 0 := by
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [poly_logDeriv2_mul (f i) (∏ j ∈ s, f j) a hfi hfs,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Blueprint `B5` (v2, Lemma 2 second half, eqs. (4)–(5)): Purely algebraic partial-fraction
identity `g_n c_k = ∑_{m_1 n ≤ t < k} R(k, t)` over `ℚ` for `k > m_1 n`. -/
lemma localJet_top_coeff_one (P Q : Polynomial ℚ) (a : ℚ) :
    (localJet P Q a 1).coeff 0 = P.eval a / Q.eval a := by
  simp [localJet]

set_option maxHeartbeats 800000 in
theorem B5_algebraic_residue_sum (c : Case) (n k : ℕ) (hn : 1 ≤ n) (hk : c.m1 * n < k) :
    (gcdCoeff c n : ℚ) * cCoeff c n k =
      ∑ t ∈ Finset.Ico (c.m1 * n) k, R_rat c n k t := by
  classical
  have hB1 := B1_param_identities c n hn
  have hD_even : Even c.D := hB1.1
  have hm1_eq : c.m1 = c.D + 1 := hB1.2.1
  have hJ_le : c.J n ≤ c.D * n := hB1.2.2.2.1
  have hdi_ge : ∀ i : Fin c.s, c.J n ≤ c.d i * n + 1 := hB1.2.2.2.2
  have hk_gt_Dn : c.D * n < k := by
    have : c.D * n < c.m1 * n := by rw [hm1_eq]; nlinarith
    omega
  have hdi_le_k : ∀ i : Fin c.s, c.d i * n + 1 ≤ k := by
    intro i
    have : c.d i ≤ c.D := by cases c <;> fin_cases i <;> decide
    have : c.d i * n ≤ c.D * n := Nat.mul_le_mul_right n this
    omega
  -- Define pole set S = S_int ∪ S_half
  let S_int : Finset ℚ := (Finset.range (c.D * n + 1)).image (fun j : ℕ => (j : ℚ))
  let S_half : Finset ℚ := (Finset.Ico (c.m1 * n) k).image (fun t : ℕ => (t : ℚ) + (1 / 2 : ℚ))
  have hdisj : Disjoint S_int S_half := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨t, _, ht⟩
    have h2 : (2 * j : ℚ) = (2 * t + 1 : ℚ) := by linarith
    have h2N : 2 * j = 2 * t + 1 := by exact_mod_cast h2
    omega
  let S : Finset ℚ := S_int ∪ S_half
  -- Pole multiplicity function m : ℚ → ℕ
  let m : ℚ → ℕ := fun x =>
    if x ∈ S_int then 1 else poleOrder c n (x - 1 / 2).num.toNat
  have hm_int : ∀ j ∈ Finset.range (c.D * n + 1), m (j : ℚ) = 1 := by
    intro j hj
    have hmem : (j : ℚ) ∈ S_int := Finset.mem_image_of_mem _ hj
    simp [m, hmem]
  have hm_half : ∀ t ∈ Finset.Ico (c.m1 * n) k, m ((t : ℚ) + (1 / 2 : ℚ)) = poleOrder c n t := by
    intro t ht
    have hnot : (t : ℚ) + (1 / 2 : ℚ) ∉ S_int :=
      Finset.disjoint_right.mp hdisj (Finset.mem_image_of_mem _ ht)
    have hnum : (((t : ℚ) + (1 / 2 : ℚ) - 1 / 2)).num.toNat = t := by
      have : (t : ℚ) + 1 / 2 - 1 / 2 = (t : ℚ) := by ring
      rw [this]; simp
    dsimp only [m]; rw [if_neg hnot, hnum]
  have hpo_ge1 : ∀ t ∈ Finset.Ico (c.m1 * n) k, 1 ≤ poleOrder c n t := by
    intro t ht
    have ht1 : c.m1 * n ≤ t := (Finset.mem_Ico.mp ht).1
    unfold poleOrder
    refine Finset.card_pos.mpr ⟨⟨0, by cases c <;> decide⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have : c.m ⟨0, by cases c <;> decide⟩ = c.m1 := by cases c <;> rfl
    rw [this]; exact ht1
  have hpo_le3 : ∀ t : ℕ, poleOrder c n t ≤ 3 := by
    intro t
    unfold poleOrder
    refine le_trans (Finset.card_le_univ _) ?_
    rw [Fintype.card_fin]
    cases c <;> decide
  have hm1 : ∀ a ∈ S, 1 ≤ m a := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · rcases Finset.mem_image.mp ha1 with ⟨j, hj, rfl⟩
      rw [hm_int j hj]
    · rcases Finset.mem_image.mp ha2 with ⟨t, ht, rfl⟩
      rw [hm_half t ht]; exact hpo_ge1 t ht
  have hm3 : ∀ a ∈ S, m a ≤ 3 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · rcases Finset.mem_image.mp ha1 with ⟨j, hj, rfl⟩
      rw [hm_int j hj]; omega
    · rcases Finset.mem_image.mp ha2 with ⟨t, ht, rfl⟩
      rw [hm_half t ht]; exact hpo_le3 t
  -- Numerator polynomial P (with (-2)^(-∑_t poleOrder) scaled in so denominator is monic Q)
  let N_half : ℕ := ∑ t ∈ Finset.Ico (c.m1 * n) k, poleOrder c n t
  have hN_half_eq : N_half = ∑ i : Fin c.s, (if k ≤ c.m i * n then 0 else k - c.m i * n) := by
    dsimp only [N_half, poleOrder]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hki
    · refine Finset.sum_eq_zero fun t ht => ?_
      have := (Finset.mem_Ico.mp ht).2
      simp [show ¬ c.m i * n ≤ t by omega]
    · rw [← Finset.card_filter]
      have hset : (Finset.Ico (c.m1 * n) k).filter (fun t => c.m i * n ≤ t) = Finset.Ico (c.m i * n) k := by
        ext t; simp only [Finset.mem_filter, Finset.mem_Ico]
        have hm1_le : c.m1 * n ≤ c.m i * n := by
          have : c.m1 ≤ c.m i := by cases c <;> fin_cases i <;> decide
          exact Nat.mul_le_mul_right n this
        omega
      rw [hset, Nat.card_Ico]
  let P : Polynomial ℚ :=
    Polynomial.C (((2 : ℚ) ^ (c.s * k))⁻¹ * ((-2 : ℚ) ^ N_half)⁻¹) *
      (W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X) *
      ∏ i : Fin c.s,
        (Polynomial.C (Nat.factorial (c.d i * n + 1) : ℚ) *
          (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)) *
          (if k ≤ c.m i * n then
            ∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)
          else 1))
  -- Sum of multiplicities = (Dn + 1) + N_half
  have hsum_m : ∑ a ∈ S, m a = (c.D * n + 1) + N_half := by
    dsimp only [S]
    rw [Finset.sum_union hdisj]
    have h1 : ∑ a ∈ S_int, m a = c.D * n + 1 := by
      rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)]
      calc ∑ j ∈ Finset.range (c.D * n + 1), m (j : ℚ)
          = ∑ _j ∈ Finset.range (c.D * n + 1), 1 := Finset.sum_congr rfl fun j hj => hm_int j hj
        _ = c.D * n + 1 := by simp
    have h2 : ∑ a ∈ S_half, m a = N_half := by
      rw [Finset.sum_image (fun x _ y _ h => by
        have : (x : ℚ) = (y : ℚ) := by linarith
        exact_mod_cast this)]
      exact Finset.sum_congr rfl fun t ht => hm_half t ht
    rw [h1, h2]
  -- Degree bound: P.natDegree + 2 ≤ ∑ a ∈ S, m a
  have hP_deg : P.natDegree + 2 ≤ ∑ a ∈ S, m a := by
    rw [hsum_m]
    have hW_deg : ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).natDegree ≤ c.s - 1 := by
      have hlin : (Polynomial.C (k : ℚ) - Polynomial.X).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
      have hWp : (W_poly c).natDegree ≤ c.s - 1 := by
        cases c
        · dsimp [W_poly, Case.s]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans Polynomial.natDegree_mul_le (by simp)
        · dsimp [W_poly, Case.s]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
            exact le_trans Polynomial.natDegree_mul_le (by simp)
          · exact le_trans Polynomial.natDegree_mul_le (by simp)
      calc ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).natDegree
          ≤ (W_poly c).natDegree * (Polynomial.C (k : ℚ) - Polynomial.X).natDegree := Polynomial.natDegree_comp_le
        _ ≤ (c.s - 1) * 1 := Nat.mul_le_mul hWp hlin
        _ = c.s - 1 := mul_one _
    have hprod_deg :
        (∏ i : Fin c.s,
          (Polynomial.C (Nat.factorial (c.d i * n + 1) : ℚ) *
            (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)) *
            (if k ≤ c.m i * n then
              ∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)
            else 1))).natDegree ≤
        ∑ i : Fin c.s, ((c.m i * n - c.d i * n - 1) + (if k ≤ c.m i * n then 0 else k - c.m i * n)) := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum fun i _ => ?_)
      have h1 : (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)).natDegree ≤
          k - (c.d i * n + 1) := by
        have heq : (fun u : ℕ => Polynomial.C (u : ℚ) - Polynomial.X) =
            fun u : ℕ => Polynomial.C (u : ℚ) - Polynomial.C 1 * Polynomial.X := by ext u; simp
        rw [heq]
        refine le_trans (natDegree_prod_linear_le _ _ _) ?_
        rw [Nat.card_Icc]; have := hdi_le_k i; omega
      have h2 : (if k ≤ c.m i * n then
          ∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)
        else 1).natDegree ≤ (if k ≤ c.m i * n then c.m i * n - k else 0) := by
        split_ifs with hki
        · refine le_trans (natDegree_prod_linear_le _ _ _) ?_
          rw [Nat.card_Ico]
        · simp
      refine le_trans Polynomial.natDegree_mul_le ?_
      refine le_trans (Nat.add_le_add Polynomial.natDegree_mul_le h2) ?_
      rw [Polynomial.natDegree_C, zero_add]
      have hdi := hdi_le_k i
      have hmd : c.d i * n + 1 ≤ c.m i * n := by
        have : c.d i < c.m i := by cases c <;> fin_cases i <;> decide
        nlinarith
      split_ifs at h2 ⊢ <;> omega
    have hP_le : P.natDegree ≤ (c.s - 1) +
        ∑ i : Fin c.s, ((c.m i * n - c.d i * n - 1) + (if k ≤ c.m i * n then 0 else k - c.m i * n)) := by
      dsimp only [P]
      refine le_trans Polynomial.natDegree_mul_le ?_
      refine le_trans (Nat.add_le_add Polynomial.natDegree_mul_le hprod_deg) ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact Nat.add_le_add hW_deg le_rfl
    rw [Finset.sum_add_distrib, ← hN_half_eq] at hP_le
    have hsum_val : (c.s - 1) + ∑ i : Fin c.s, (c.m i * n - c.d i * n - 1) = c.D * n - 1 := by
      cases c
      · change (2 - 1) + (∑ i : Fin 2, (Case.s2.m i * n - Case.s2.d i * n - 1)) = 4 * n - 1
        rw [Fin.sum_univ_two]; dsimp [Case.m, Case.d]; omega
      · change (3 - 1) + (∑ i : Fin 3, (Case.s3.m i * n - Case.s3.d i * n - 1)) = 12 * n - 1
        rw [Fin.sum_univ_three]; dsimp [Case.m, Case.d]; omega
    have hDn_pos : 1 ≤ c.D * n := by cases c <;> dsimp [Case.D] <;> omega
    omega
  -- Apply algebraic_sum_of_residues!
  have hres := algebraic_sum_of_residues S m hm1 hm3 P hP_deg
  dsimp only at hres
  set Q_of : ℚ → Polynomial ℚ := fun a => ∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b) ^ m b
  -- Split the sum over S = S_int ∪ S_half
  rw [Finset.sum_union hdisj] at hres
  have hmul_fac := congrArg (fun x : ℚ => (Nat.factorial (c.D * n) : ℚ) * x) hres
  rw [mul_zero, mul_add] at hmul_fac
  -- Helper: rewrite ∏ b ∈ S_half, (X - C b)^(m b) as (-2)^(-N_half) * ∏ i, if k ≤ m_i n then 1 else ∏ u ∈ Ico (m_i n) k, (2u + 1 - 2X)
  have hQ_half_eq : (∏ b ∈ S_half, (Polynomial.X - Polynomial.C b) ^ m b) =
      Polynomial.C (((-2 : ℚ) ^ N_half)⁻¹) *
        ∏ i : Fin c.s, (if k ≤ c.m i * n then 1 else
          ∏ u ∈ Finset.Ico (c.m i * n) k, (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)) := by
    rw [Finset.prod_image (fun x _ y _ h => by have : (x : ℚ) = (y : ℚ) := (by linarith); exact_mod_cast this)]
    have hlin : ∀ t : ℕ, Polynomial.X - Polynomial.C ((t : ℚ) + 1 / 2) =
        Polynomial.C ((-2 : ℚ)⁻¹) * (Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) := by
      intro t
      have h1 : ((-2 : ℚ)⁻¹) * ((2 * t + 1 : ℕ) : ℚ) = -((t : ℚ) + 1 / 2) := by push_cast; ring
      have h2 : ((-2 : ℚ)⁻¹) * (2 : ℚ) = -1 := by norm_num
      rw [mul_sub, ← Polynomial.C_mul, h1, ← mul_assoc, ← Polynomial.C_mul, h2]
      simp [sub_eq_add_neg, add_comm]
    calc (∏ t ∈ Finset.Ico (c.m1 * n) k, (Polynomial.X - Polynomial.C ((t : ℚ) + 1 / 2)) ^ m ((t : ℚ) + 1 / 2))
        = ∏ t ∈ Finset.Ico (c.m1 * n) k,
            (Polynomial.C ((-2 : ℚ)⁻¹) ^ poleOrder c n t *
              (Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) ^ poleOrder c n t) := by
          refine Finset.prod_congr rfl fun t ht => ?_
          rw [hm_half t ht, hlin t, mul_pow]
      _ = (∏ t ∈ Finset.Ico (c.m1 * n) k, Polynomial.C ((-2 : ℚ)⁻¹) ^ poleOrder c n t) *
            ∏ t ∈ Finset.Ico (c.m1 * n) k,
              (Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) ^ poleOrder c n t :=
          Finset.prod_mul_distrib
      _ = Polynomial.C (((-2 : ℚ) ^ N_half)⁻¹) *
            ∏ i : Fin c.s, (if k ≤ c.m i * n then 1 else
              ∏ u ∈ Finset.Ico (c.m i * n) k, (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)) := by
          congr 1
          · rw [Finset.prod_pow_eq_pow_sum, ← map_pow, inv_pow]
          · have hswap :
                (∏ t ∈ Finset.Ico (c.m1 * n) k,
                  (Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) ^ poleOrder c n t) =
                ∏ t ∈ Finset.Ico (c.m1 * n) k,
                  ∏ i : Fin c.s, (if c.m i * n ≤ t then
                    (Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) else 1) := by
              refine Finset.prod_congr rfl fun t _ => ?_
              rw [← Finset.prod_filter, Finset.prod_const]
              rfl
            rw [hswap, Finset.prod_comm]
            refine Finset.prod_congr rfl fun i _ => ?_
            split_ifs with hki
            · refine Finset.prod_eq_one fun t ht => ?_
              have := (Finset.mem_Ico.mp ht).2
              simp [show ¬ c.m i * n ≤ t by omega]
            · rw [← Finset.prod_filter]
              refine Finset.prod_congr ?_ fun _ _ => rfl
              ext t; simp only [Finset.mem_filter, Finset.mem_Ico]
              have hm1_le : c.m1 * n ≤ c.m i * n := by
                have : c.m1 ≤ c.m i := by cases c <;> fin_cases i <;> decide
                exact Nat.mul_le_mul_right n this
              omega
  -- Part 1: Show (Dn)! * ∑_{a ∈ S_int} res_a = (gcdCoeff c n : ℚ) * cCoeff c n k
  have hInt_sum : (Nat.factorial (c.D * n) : ℚ) *
      ∑ a ∈ S_int, (localJet P (Q_of a) a (m a)).coeff (m a - 1) =
      (gcdCoeff c n : ℚ) * cCoeff c n k := by
    rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h), Finset.mul_sum]
    have hB3 := B3_gcd_and_series c n hn
    unfold cCoeff
    rw [Finset.mul_sum]
    have hsub : Finset.range (c.J n + 1) ⊆ Finset.range (c.D * n + 1) :=
      Finset.range_mono (by omega)
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ c.J n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj_Dn : j ≤ c.D * n := le_trans hj_le hJ_le
      have hj_mem : j ∈ Finset.range (c.D * n + 1) := Finset.mem_range.mpr (by omega)
      rw [hm_int j hj_mem, Nat.sub_self, localJet_top_coeff_one]
      -- Evaluate Q_of j at j
      have hS_erase : S.erase (j : ℚ) = (S_int.erase (j : ℚ)) ∪ S_half := by
        ext x; simp only [S, Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hne, h1 | h2⟩
          · exact Or.inl ⟨hne, h1⟩
          · exact Or.inr h2
        · rintro (⟨hne, h1⟩ | h2)
          · exact ⟨hne, Or.inl h1⟩
          · refine ⟨?_, Or.inr h2⟩
            intro heq; subst heq
            exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ hj_mem) h2
      have hdisj' : Disjoint (S_int.erase (j : ℚ)) S_half :=
        Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj
      have hQ_eval : (Q_of (j : ℚ)).eval (j : ℚ) =
          ((-1 : ℚ) ^ j * (Nat.factorial (c.D * n) : ℚ) / (Nat.choose (c.D * n) j : ℚ)) *
            (∏ b ∈ S_half, (Polynomial.X - Polynomial.C b) ^ m b).eval (j : ℚ) := by
        dsimp only [Q_of]
        rw [hS_erase, Finset.prod_union hdisj', eval_mul]
        congr 1
        have hprod_int : (∏ b ∈ S_int.erase (j : ℚ), (Polynomial.X - Polynomial.C b) ^ m b).eval (j : ℚ) =
            ∏ r ∈ (Finset.range (c.D * n + 1)).erase j, ((j : ℚ) - (r : ℚ)) := by
          rw [eval_prod]
          have himg : S_int.erase (j : ℚ) = ((Finset.range (c.D * n + 1)).erase j).image (fun r : ℕ => (r : ℚ)) := by
            ext x; simp only [S_int, Finset.mem_erase, Finset.mem_image]
            constructor
            · rintro ⟨hne, r, hr, rfl⟩
              exact ⟨r, ⟨fun h => hne (by exact_mod_cast h), hr⟩, rfl⟩
            · rintro ⟨r, ⟨hne, hr⟩, rfl⟩
              exact ⟨fun h => hne (by exact_mod_cast h), r, hr, rfl⟩
          rw [himg, Finset.prod_image (fun x _ y _ h => by exact_mod_cast h)]
          refine Finset.prod_congr rfl fun r hr => ?_
          rw [hm_int r (Finset.mem_of_mem_erase hr), pow_one, eval_sub, eval_X, eval_C]
        rw [hprod_int]
        -- ∏_{r ≠ j} (j - r) = j! * (-1)^(Dn - j) * (Dn - j)!
        have hsplit : (Finset.range (c.D * n + 1)).erase j =
            Finset.range j ∪ Finset.Icc (j + 1) (c.D * n) := by
          ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
          omega
        have hd2 : Disjoint (Finset.range j) (Finset.Icc (j + 1) (c.D * n)) := by
          rw [Finset.disjoint_left]; intro r hr1 hr2
          simp only [Finset.mem_range, Finset.mem_Icc] at hr1 hr2; omega
        rw [hsplit, Finset.prod_union hd2]
        have hleft : (∏ r ∈ Finset.range j, ((j : ℚ) - (r : ℚ))) = (Nat.factorial j : ℚ) := by
          have h1 := fallingProd_mul_factorial j j le_rfl
          simp only [Nat.sub_self, Nat.factorial_zero, mul_one, fallingProd] at h1
          have h1Q : (∏ r ∈ Finset.range j, ((j - r : ℕ) : ℚ)) = (Nat.factorial j : ℚ) := by
            exact_mod_cast h1
          rw [← h1Q]
          refine Finset.prod_congr rfl fun r hr => ?_
          rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp hr))]
        have hright : (∏ r ∈ Finset.Icc (j + 1) (c.D * n), ((j : ℚ) - (r : ℚ))) =
            (-1 : ℚ) ^ (c.D * n - j) * (Nat.factorial (c.D * n - j) : ℚ) := by
          have h1 : (∏ r ∈ Finset.Icc (j + 1) (c.D * n), ((j : ℚ) - (r : ℚ))) =
              ∏ r ∈ Finset.Icc (j + 1) (c.D * n), ((-1 : ℚ) * ((r : ℚ) - (j : ℚ))) := by
            refine Finset.prod_congr rfl fun r _ => by ring
          rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
          have hcard : c.D * n + 1 - (j + 1) = c.D * n - j := by omega
          rw [hcard]
          congr 1
          have hfac := factorial_eq_mul_prod_Icc 0 (c.D * n - j) (Nat.zero_le _)
          simp only [Nat.factorial_zero, one_mul, zero_add] at hfac
          have hfacQ : (Nat.factorial (c.D * n - j) : ℚ) =
              ∏ u ∈ Finset.Icc 1 (c.D * n - j), (u : ℚ) := by rw [← Nat.cast_prod]; exact_mod_cast hfac
          rw [hfacQ]
          refine Finset.prod_bij (fun r _ => r - j) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
          · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
          · intro u hu; simp only [Finset.mem_Icc] at hu
            refine ⟨u + j, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro r hr; simp only [Finset.mem_Icc] at hr
            rw [Nat.cast_sub (by omega)]
        rw [hleft, hright]
        have hsign : (-1 : ℚ) ^ (c.D * n - j) = (-1 : ℚ) ^ j := by
          rcases hD_even with ⟨d, hd⟩
          have hev : Even (c.D * n) := ⟨d * n, by rw [hd]; ring⟩
          have hdiff : c.D * n - j + j = c.D * n := Nat.sub_add_cancel hj_Dn
          have : (-1 : ℚ) ^ (c.D * n - j) * (-1 : ℚ) ^ j = 1 := by
            rw [← pow_add, hdiff]
            rcases hev with ⟨m, hm⟩
            rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
          have h2 : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          calc (-1 : ℚ) ^ (c.D * n - j) = (-1 : ℚ) ^ (c.D * n - j) * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) := by rw [h2, mul_one]
            _ = ((-1 : ℚ) ^ (c.D * n - j) * (-1 : ℚ) ^ j) * (-1 : ℚ) ^ j := by ring
            _ = (-1 : ℚ) ^ j := by rw [this, one_mul]
        rw [hsign]
        have hch := Nat.choose_mul_factorial_mul_factorial hj_Dn
        have hchQ : (Nat.choose (c.D * n) j : ℚ) * (Nat.factorial j : ℚ) * (Nat.factorial (c.D * n - j) : ℚ) =
            (Nat.factorial (c.D * n) : ℚ) := by exact_mod_cast hch
        have hch_ne : (Nat.choose (c.D * n) j : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos hj_Dn).ne'
        rw [eq_div_iff hch_ne]
        linear_combination (-1 : ℚ) ^ j * hchQ
      -- Now simplify P.eval j / (Q_of j).eval j
      rw [hQ_eval, hQ_half_eq]
      have hQ : (gcdCoeff c n : ℚ) * (QCoeff c n j : ℚ) = (qCoeff c n j : ℚ) := by
        unfold QCoeff
        have hmul : (gcdCoeff c n : ℤ) * (qCoeff c n j / (gcdCoeff c n : ℤ)) = qCoeff c n j :=
          Int.mul_ediv_cancel' (hB3.2.2.1 j hj_le)
        exact_mod_cast hmul
      have hfac_ne : (Nat.factorial (c.D * n) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (c.D * n)).ne'
      have h2N_ne : ((-2 : ℚ) ^ N_half)⁻¹ ≠ 0 := by positivity
      have hodd_ne : (oddDoubleFact (k - j) : ℚ) ≠ 0 := by
        exact_mod_cast (oddDoubleFact_pos (k - j)).ne'
      -- Evaluate P at j and match with qCoeff * 4^(-sj) * W * bTerm
      have hj_le_k : j ≤ k := by omega
      have hW : (W_poly c).eval ((k : ℚ) - (j : ℚ)) = W_rat c ((k - j : ℕ) : ℚ) := by
        rw [Nat.cast_sub hj_le_k]
        cases c <;> simp [W_poly, W_rat]
      have hcb_eq : (Nat.centralBinom (k - j) : ℚ) =
          (2 : ℚ) ^ (k - j) * (oddDoubleFact (k - j) : ℚ) / (Nat.factorial (k - j) : ℚ) := by
        have hfac := factorial_mul_centralBinom (k - j)
        have hfacQ : (Nat.factorial (k - j) : ℚ) * (Nat.centralBinom (k - j) : ℚ) =
            (2 : ℚ) ^ (k - j) * (oddDoubleFact (k - j) : ℚ) := by exact_mod_cast hfac
        have hne : (Nat.factorial (k - j) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k - j)).ne'
        rw [eq_div_iff hne, mul_comm]; exact hfacQ
      have hfac_i : ∀ i : Fin c.s,
          (fallingProd (c.d i * n + 1) j : ℚ) * (Nat.factorial (k - j) : ℚ) =
            (Nat.factorial (c.d i * n + 1) : ℚ) *
              ∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - (j : ℚ)) := by
        intro i
        have hdi_g := le_trans hj_le (hdi_ge i)
        have hdi_l := hdi_le_k i
        have h1 := fallingProd_mul_factorial (c.d i * n + 1) j hdi_g
        have h2 := factorial_eq_mul_prod_Icc (c.d i * n + 1 - j) (k - j) (by have := hdi_le_k i; omega)
        have hprod_eq : (∏ u ∈ Finset.Icc (c.d i * n + 1 - j + 1) (k - j), (u : ℚ)) =
            ∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - (j : ℚ)) := by
          refine Finset.prod_bij (fun u _ => u + j) ?_ ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; have := hdi_le_k i; omega
          · intro u1 _ u2 _ h; omega
          · intro v hv; simp only [Finset.mem_Icc] at hv
            refine ⟨v - j, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro u _; push_cast; ring
        have h1Q : (fallingProd (c.d i * n + 1) j : ℚ) * (Nat.factorial (c.d i * n + 1 - j) : ℚ) =
            (Nat.factorial (c.d i * n + 1) : ℚ) := by exact_mod_cast h1
        have h2Q : (Nat.factorial (k - j) : ℚ) =
            (Nat.factorial (c.d i * n + 1 - j) : ℚ) *
              ∏ u ∈ Finset.Icc (c.d i * n + 1 - j + 1) (k - j), (u : ℚ) := by
          rw [← Nat.cast_prod, ← Nat.cast_mul]; exact_mod_cast h2
        rw [h2Q, hprod_eq, ← mul_assoc, h1Q]
      have hodd_ratio : ∀ i : Fin c.s,
          (oddDoubleFact (c.m i * n - j) : ℚ) / (oddDoubleFact (k - j) : ℚ) =
            (if k ≤ c.m i * n then
              ∏ u ∈ Finset.Ico k (c.m i * n), (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ))
            else 1) /
            (if k ≤ c.m i * n then 1 else
              ∏ u ∈ Finset.Ico (c.m i * n) k, (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ))) := by
        intro i
        split_ifs with hki
        · rw [div_one, div_eq_iff hodd_ne]
          have hsplit : c.m i * n - j = (k - j) + (c.m i * n - k) := by omega
          rw [hsplit]
          have h1Q : (oddDoubleFact ((k - j) + (c.m i * n - k)) : ℚ) =
              (oddDoubleFact (k - j) : ℚ) *
                ∏ r ∈ Finset.range (c.m i * n - k), ((2 * ((k - j) + r) + 1 : ℕ) : ℚ) := by
            exact_mod_cast oddDoubleFact_add_prod (k - j) (c.m i * n - k)
          rw [h1Q, mul_comm]; congr 1
          refine Finset.prod_bij (fun r _ => k + r) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Ico]; omega
          · intro r1 _ r2 _ h; omega
          · intro u hu; simp only [Finset.mem_Ico] at hu
            refine ⟨u - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro r _
            have hcast : (2 * ((k - j) + r) + 1 : ℕ) + 2 * j = 2 * (k + r) + 1 := by omega
            have hcastQ : ((2 * ((k - j) + r) + 1 : ℕ) : ℚ) + 2 * (j : ℚ) = ((2 * (k + r) + 1 : ℕ) : ℚ) := by
              exact_mod_cast hcast
            linarith
        · have hmi_lt : c.m i * n < k := Nat.lt_of_not_ge hki
          have hj_le_mi : j ≤ c.m i * n := by
            have : c.D ≤ c.m i := by cases c <;> fin_cases i <;> decide
            have : c.D * n ≤ c.m i * n := Nat.mul_le_mul_right n this
            omega
          have hsplit : k - j = (c.m i * n - j) + (k - c.m i * n) := by omega
          have h1Q : (oddDoubleFact (k - j) : ℚ) =
              (oddDoubleFact (c.m i * n - j) : ℚ) *
                ∏ u ∈ Finset.Ico (c.m i * n) k, (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ)) := by
            rw [hsplit]
            have h2Q : (oddDoubleFact ((c.m i * n - j) + (k - c.m i * n)) : ℚ) =
                (oddDoubleFact (c.m i * n - j) : ℚ) *
                  ∏ r ∈ Finset.range (k - c.m i * n), ((2 * ((c.m i * n - j) + r) + 1 : ℕ) : ℚ) := by
              exact_mod_cast oddDoubleFact_add_prod (c.m i * n - j) (k - c.m i * n)
            rw [h2Q]; congr 1
            refine Finset.prod_bij (fun r _ => c.m i * n + r) ?_ ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Ico]; omega
            · intro r1 _ r2 _ h; omega
            · intro u hu; simp only [Finset.mem_Ico] at hu
              refine ⟨u - c.m i * n, Finset.mem_range.mpr (by omega), by omega⟩
            · intro r _
              have hcast : (2 * ((c.m i * n - j) + r) + 1 : ℕ) + 2 * j = 2 * (c.m i * n + r) + 1 := by omega
              have hcastQ : ((2 * ((c.m i * n - j) + r) + 1 : ℕ) : ℚ) + 2 * (j : ℚ) =
                  ((2 * (c.m i * n + r) + 1 : ℕ) : ℚ) := by exact_mod_cast hcast
              linarith
          have hmi_ne : (oddDoubleFact (c.m i * n - j) : ℚ) ≠ 0 := by
            exact_mod_cast (oddDoubleFact_pos _).ne'
          rw [h1Q]
          have hprod_ne : (∏ u ∈ Finset.Ico (c.m i * n) k, (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ))) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
            have hu1 := (Finset.mem_Ico.mp hu).1
            have : (2 * j : ℚ) < ((2 * u + 1 : ℕ) : ℚ) := by exact_mod_cast (show 2 * j < 2 * u + 1 by omega)
            linarith
          field_simp [hmi_ne, hprod_ne]
      have hden_ne : (∏ i : Fin c.s,
          (if k ≤ c.m i * n then (1 : ℚ) else
            ∏ u ∈ Finset.Ico (c.m i * n) k, (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ)))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        split_ifs
        · exact one_ne_zero
        · refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
          have hu1 := (Finset.mem_Ico.mp hu).1
          have : c.D * n ≤ c.m i * n := by
            have : c.D ≤ c.m i := by cases c <;> fin_cases i <;> decide
            exact Nat.mul_le_mul_right n this
          have : (2 * j : ℚ) < ((2 * u + 1 : ℕ) : ℚ) := by exact_mod_cast (show 2 * j < 2 * u + 1 by omega)
          linarith
      have hpow2 : (2 : ℚ) ^ (c.s * j) * ((4 : ℚ) ^ (c.s * j))⁻¹ * (((2 : ℚ) ^ (k - j)) ^ c.s)⁻¹ =
          ((2 : ℚ) ^ (c.s * k))⁻¹ := by
        rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        have hexp : 2 * (c.s * j) + (k - j) * c.s = c.s * j + c.s * k := by
          have : j * c.s ≤ k * c.s := Nat.mul_le_mul_right c.s hj_le_k
          have : (k - j) * c.s = k * c.s - j * c.s := Nat.sub_mul k j c.s
          have : c.s * j = j * c.s := Nat.mul_comm _ _
          have : c.s * k = k * c.s := Nat.mul_comm _ _
          omega
        have h2ne1 : (2 : ℚ) ^ (c.s * j) ≠ 0 := by positivity
        have h2ne2 : (2 : ℚ) ^ (c.s * k) ≠ 0 := by positivity
        rw [mul_assoc, ← mul_inv, ← pow_add, hexp, pow_add]
        field_simp [h2ne1, h2ne2]
      have hprod_comb :
          (∏ i : Fin c.s, (fallingProd (c.d i * n + 1) j : ℚ)) *
          (∏ i : Fin c.s, (oddDoubleFact (c.m i * n - j) : ℚ)) *
          ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) ^ c.s =
          (∏ i : Fin c.s,
            ((Nat.factorial (c.d i * n + 1) : ℚ) *
              (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - (j : ℚ))) *
              (if k ≤ c.m i * n then
                ∏ u ∈ Finset.Ico k (c.m i * n), (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ))
              else 1))) /
          (∏ i : Fin c.s,
            (if k ≤ c.m i * n then (1 : ℚ) else
              ∏ u ∈ Finset.Ico (c.m i * n) k, (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ)))) := by
        rw [← Finset.prod_div_distrib]
        have hpow_prod : ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) ^ c.s =
            ∏ _i : Fin c.s, ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hpow_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← hfac_i i]
        have hrearr : (fallingProd (c.d i * n + 1) j : ℚ) * (oddDoubleFact (c.m i * n - j) : ℚ) *
              ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) =
            ((fallingProd (c.d i * n + 1) j : ℚ) * (Nat.factorial (k - j) : ℚ)) *
              ((oddDoubleFact (c.m i * n - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) := by ring
        rw [hrearr, hodd_ratio i]
        ring
      have hPeval : P.eval (j : ℚ) =
          ((2 : ℚ) ^ (c.s * k))⁻¹ * ((-2 : ℚ) ^ N_half)⁻¹ * W_rat c ((k - j : ℕ) : ℚ) *
            ∏ i : Fin c.s,
              ((Nat.factorial (c.d i * n + 1) : ℚ) *
                (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - (j : ℚ))) *
                (if k ≤ c.m i * n then
                  ∏ u ∈ Finset.Ico k (c.m i * n), (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ))
                else 1)) := by
        dsimp only [P]
        simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_prod, hW]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs <;> simp [eval_prod, eval_sub, eval_C, eval_X]
      have hQheval : (Polynomial.C (((-2 : ℚ) ^ N_half)⁻¹) *
            ∏ i : Fin c.s, (if k ≤ c.m i * n then 1 else
              ∏ u ∈ Finset.Ico (c.m i * n) k, (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X))).eval (j : ℚ) =
          ((-2 : ℚ) ^ N_half)⁻¹ *
            ∏ i : Fin c.s, (if k ≤ c.m i * n then (1 : ℚ) else
              ∏ u ∈ Finset.Ico (c.m i * n) k, (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ))) := by
        simp only [eval_mul, eval_C, eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs <;> simp [eval_prod, eval_sub, eval_C, eval_X]
      rw [hPeval, hQheval]
      have hch_ne : (Nat.choose (c.D * n) j : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj_Dn).ne'
      have hsign_sq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsign_ne : (-1 : ℚ) ^ j ≠ 0 := by positivity
      calc (gcdCoeff c n : ℚ) * ((QCoeff c n j : ℚ) * ((4 : ℚ) ^ (c.s * j))⁻¹ *
              W_rat c ((k - j : ℕ) : ℚ) * bTerm c (k - j))
          = (qCoeff c n j : ℚ) * ((4 : ℚ) ^ (c.s * j))⁻¹ *
              W_rat c ((k - j : ℕ) : ℚ) * bTerm c (k - j) := by rw [← hQ]; ring
        _ = ((2 : ℚ) ^ (c.s * k))⁻¹ * (-1 : ℚ) ^ j * (Nat.choose (c.D * n) j : ℚ) *
              W_rat c ((k - j : ℕ) : ℚ) *
              ((∏ i : Fin c.s, (fallingProd (c.d i * n + 1) j : ℚ)) *
               (∏ i : Fin c.s, (oddDoubleFact (c.m i * n - j) : ℚ)) *
               ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) ^ c.s) := by
            unfold qCoeff bTerm; push_cast; rw [hcb_eq]
            have hb_simp : (((2 : ℚ) ^ (k - j) * (oddDoubleFact (k - j) : ℚ) / (Nat.factorial (k - j) : ℚ)) ^ c.s)⁻¹ =
                (((2 : ℚ) ^ (k - j)) ^ c.s)⁻¹ * ((Nat.factorial (k - j) : ℚ) / (oddDoubleFact (k - j) : ℚ)) ^ c.s := by
              rw [div_pow, inv_div, mul_pow, div_eq_mul_inv, mul_inv, div_pow, div_eq_mul_inv]; ring
            rw [hb_simp, ← hpow2]; ring
        _ = (Nat.factorial (c.D * n) : ℚ) *
              (((2 : ℚ) ^ (c.s * k))⁻¹ * ((-2 : ℚ) ^ N_half)⁻¹ * W_rat c ((k - j : ℕ) : ℚ) *
                (∏ i : Fin c.s,
                  ((Nat.factorial (c.d i * n + 1) : ℚ) *
                    (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - (j : ℚ))) *
                    (if k ≤ c.m i * n then
                      ∏ u ∈ Finset.Ico k (c.m i * n), (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ))
                    else 1))) /
                (((-1 : ℚ) ^ j * (Nat.factorial (c.D * n) : ℚ) / (Nat.choose (c.D * n) j : ℚ)) *
                  (((-2 : ℚ) ^ N_half)⁻¹ *
                    ∏ i : Fin c.s, (if k ≤ c.m i * n then (1 : ℚ) else
                      ∏ u ∈ Finset.Ico (c.m i * n) k, (((2 * u + 1 : ℕ) : ℚ) - 2 * (j : ℚ)))))) := by
            rw [hprod_comb]
            field_simp [hfac_ne, h2N_ne, hden_ne, hch_ne, hsign_ne]
            rw [show ((-1 : ℚ) ^ j) ^ 2 = 1 by rw [sq]; exact hsign_sq]
            ring
    · intro j hj1 hj2
      have hj_Dn : j ≤ c.D * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
      have hj_lo : c.J n < j := by simp only [Finset.mem_range] at hj2; omega
      rw [hm_int j hj1, Nat.sub_self, localJet_top_coeff_one]
      have hP0 : P.eval (j : ℚ) = 0 := by
        dsimp only [P]
        rw [eval_mul, eval_prod]
        suffices h : ∏ i : Fin c.s,
            (Polynomial.C (Nat.factorial (c.d i * n + 1) : ℚ) *
              (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)) *
              (if k ≤ c.m i * n then
                ∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)
              else 1)).eval (j : ℚ) = 0 by
          rw [h, mul_zero]
        let iLast : Fin c.s := match c with | .s2 => ⟨1, by decide⟩ | .s3 => ⟨2, by decide⟩
        have hds : c.d iLast = c.ds := by cases c <;> rfl
        refine Finset.prod_eq_zero (Finset.mem_univ iLast) ?_
        simp only [eval_mul, eval_prod, eval_sub, eval_C, eval_X]
        have hmem : j ∈ Finset.Icc (c.d iLast * n + 2) k := by
          rw [hds]; simp only [Finset.mem_Icc]
          dsimp [Case.J] at hj_lo; omega
        have hprod0 : (∏ u ∈ Finset.Icc (c.d iLast * n + 2) k, ((u : ℚ) - (j : ℚ))) = 0 :=
          Finset.prod_eq_zero hmem (sub_self _)
        rw [hprod0, mul_zero, zero_mul]
      rw [hP0, zero_div, mul_zero]
  -- Part 2: Show -(Dn)! * ∑_{a ∈ S_half} res_a = ∑_{t ∈ Ico (m_1 n) k} R_rat c n k t
  have hHalf_sum : -(Nat.factorial (c.D * n) : ℚ) *
      ∑ a ∈ S_half, (localJet P (Q_of a) a (m a)).coeff (m a - 1) =
      ∑ t ∈ Finset.Ico (c.m1 * n) k, R_rat c n k t := by
    rw [Finset.sum_image (fun x _ y _ h => by have : (x : ℚ) = (y : ℚ) := (by linarith); exact_mod_cast this),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    set z0 : ℚ := (t : ℚ) + (1 / 2 : ℚ)
    have hmt : m z0 = poleOrder c n t := hm_half t ht
    have hpo1 : 1 ≤ poleOrder c n t := hpo_ge1 t ht
    have hpo3 : poleOrder c n t ≤ 3 := hpo_le3 t
    have hS_erase : S.erase z0 = S_int ∪ (S_half.erase z0) := by
      ext x; simp only [S, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, h1 | h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hne, h2⟩
      · rintro (h1 | ⟨hne, h2⟩)
        · refine ⟨?_, Or.inl h1⟩
          intro heq; subst heq
          exact Finset.disjoint_left.mp hdisj h1 (Finset.mem_image_of_mem _ ht)
        · exact ⟨hne, Or.inr h2⟩
    have hdisj' : Disjoint S_int (S_half.erase z0) :=
      Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdisj
    -- Express Q_of z0 explicitly
    let Q_int : Polynomial ℚ := ∏ j ∈ Finset.range (c.D * n + 1), (Polynomial.X - Polynomial.C (j : ℚ))
    let Q_rem : Polynomial ℚ :=
      ∏ i : Fin c.s, (if k ≤ c.m i * n then 1 else
        ∏ u ∈ (Finset.Ico (c.m i * n) k).erase t, (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X))
    have hQ_of_eq : Q_of z0 =
        Polynomial.C (((-2 : ℚ) ^ (N_half - poleOrder c n t))⁻¹) * Q_rem * Q_int := by
      dsimp only [Q_of]
      rw [hS_erase, Finset.prod_union hdisj', mul_comm]
      have hQi : (∏ b ∈ S_int, (Polynomial.X - Polynomial.C b) ^ m b) = Q_int := by
        rw [Finset.prod_image (fun x _ y _ h => by exact_mod_cast h)]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [hm_int j hj, pow_one]
      rw [hQi]; congr 1
      -- Factor out (X - C z0)^(poleOrder c n t) from hQ_half_eq
      have hmul_full : (Polynomial.X - Polynomial.C z0) ^ poleOrder c n t *
          (∏ b ∈ S_half.erase z0, (Polynomial.X - Polynomial.C b) ^ m b) =
          ∏ b ∈ S_half, (Polynomial.X - Polynomial.C b) ^ m b := by
        rw [← hmt]
        exact Finset.mul_prod_erase S_half (fun b => (Polynomial.X - Polynomial.C b) ^ m b)
          (Finset.mem_image_of_mem _ ht)
      have hmul_rhs : (Polynomial.X - Polynomial.C z0) ^ poleOrder c n t *
          (Polynomial.C (((-2 : ℚ) ^ (N_half - poleOrder c n t))⁻¹) * Q_rem) =
          ∏ b ∈ S_half, (Polynomial.X - Polynomial.C b) ^ m b := by
        rw [hQ_half_eq]
        have hlin : Polynomial.X - Polynomial.C z0 =
            Polynomial.C ((-2 : ℚ)⁻¹) * (Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) := by
          have h1 : ((-2 : ℚ)⁻¹) * ((2 * t + 1 : ℕ) : ℚ) = -z0 := by dsimp only [z0]; push_cast; ring
          have h2 : ((-2 : ℚ)⁻¹) * (2 : ℚ) = -1 := by norm_num
          rw [mul_sub, ← Polynomial.C_mul, h1, ← mul_assoc, ← Polynomial.C_mul, h2]
          simp [sub_eq_add_neg, add_comm]
        have hpo_le_N : poleOrder c n t ≤ N_half :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
        have hpow_C : Polynomial.C ((-2 : ℚ)⁻¹) ^ poleOrder c n t *
            Polynomial.C (((-2 : ℚ) ^ (N_half - poleOrder c n t))⁻¹) =
            Polynomial.C (((-2 : ℚ) ^ N_half)⁻¹) := by
          rw [← map_pow, ← map_mul, inv_pow, ← mul_inv, ← pow_add, Nat.add_sub_of_le hpo_le_N]
        have hprod_split :
            (Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) ^ poleOrder c n t * Q_rem =
            ∏ i : Fin c.s, (if k ≤ c.m i * n then 1 else
              ∏ u ∈ Finset.Ico (c.m i * n) k, (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)) := by
          have hpow_f : (Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) ^ poleOrder c n t =
              ∏ i : Fin c.s, (if c.m i * n ≤ t then
                (Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) else 1) := by
            rw [← Finset.prod_filter, Finset.prod_const]; rfl
          rw [hpow_f]; dsimp only [Q_rem]; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have ht_lt : t < k := (Finset.mem_Ico.mp ht).2
          by_cases hki : k ≤ c.m i * n
          · simp [hki, show ¬ c.m i * n ≤ t by omega]
          · simp only [hki, ↓reduceIte]
            by_cases hmti : c.m i * n ≤ t
            · simp only [hmti, ↓reduceIte]
              exact Finset.mul_prod_erase _ _ (Finset.mem_Ico.mpr ⟨hmti, ht_lt⟩)
            · simp only [hmti, ↓reduceIte, one_mul]
              rw [Finset.erase_eq_of_notMem (by simp [Finset.mem_Ico]; omega)]
        rw [hlin, mul_pow]
        calc Polynomial.C (-2 : ℚ)⁻¹ ^ poleOrder c n t *
              (Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) ^ poleOrder c n t *
              (Polynomial.C (((-2 : ℚ) ^ (N_half - poleOrder c n t))⁻¹) * Q_rem)
            = (Polynomial.C (-2 : ℚ)⁻¹ ^ poleOrder c n t *
                Polynomial.C (((-2 : ℚ) ^ (N_half - poleOrder c n t))⁻¹)) *
              ((Polynomial.C ((2 * t + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X) ^ poleOrder c n t * Q_rem) := by ring
          _ = _ := by rw [hpow_C, hprod_split]
      have hne_fac : (Polynomial.X - Polynomial.C z0) ^ poleOrder c n t ≠ 0 :=
        pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z0)
      exact mul_left_cancel₀ hne_fac (hmul_full.trans hmul_rhs.symm)
    -- Non-vanishing of P and Q_of z0 at z0
    have hW_ne : ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).eval z0 ≠ 0 := by
      have hx_pos : (0 : ℚ) < (k : ℚ) - z0 := by
        have ht_lt : t < k := (Finset.mem_Ico.mp ht).2
        have : (t : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast ht_lt
        dsimp only [z0]; linarith
      simp only [eval_comp, eval_sub, eval_C, eval_X]
      cases c <;> simp [W_poly] <;> nlinarith
    have hP_ne : P.eval z0 ≠ 0 := by
      dsimp only [P]
      simp only [eval_mul, eval_C, eval_prod]
      refine mul_ne_zero (mul_ne_zero ?_ hW_ne) ?_
      · positivity
      · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        refine mul_ne_zero (mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') ?_) ?_
        · refine Finset.prod_ne_zero_iff.mpr fun u _ => ?_
          rw [eval_sub, eval_C, eval_X]
          intro h0
          have h2 : (2 * u : ℚ) = (2 * t + 1 : ℚ) := by dsimp only [z0] at h0; linarith
          have h2N : 2 * u = 2 * t + 1 := by exact_mod_cast h2
          omega
        · split_ifs
          · rw [eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
            simp only [eval_sub, eval_mul, eval_C, eval_X]
            have ht_lt : t < k := (Finset.mem_Ico.mp ht).2
            have hu1 := (Finset.mem_Ico.mp hu).1
            have : (t : ℚ) < (u : ℚ) := by exact_mod_cast (show t < u by omega)
            intro h0; dsimp only [z0] at h0; push_cast at h0; linarith
          · simp
    have hQ_ne : (Q_of z0).eval z0 ≠ 0 := by
      dsimp only [Q_of]; rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
      have hne : b ≠ z0 := (Finset.mem_erase.mp hb).1
      rw [eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr hne.symm)
    -- Match P.eval z0 / (Q_of z0).eval z0 = U_reg c n k t 0
    have hu0_eq : P.eval z0 / (Q_of z0).eval z0 = U_reg c n k t 0 := by
      have hpo_le_N : poleOrder c n t ≤ N_half := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
      have hconst_ratio : (((-2 : ℚ) ^ N_half)⁻¹) / (((-2 : ℚ) ^ (N_half - poleOrder c n t))⁻¹) =
          (-1 / 2 : ℚ) ^ poleOrder c n t := by
        rw [div_eq_mul_inv, inv_inv, ← inv_pow]
        have h1 : ((-2 : ℚ)⁻¹) ^ N_half = ((-2 : ℚ)⁻¹) ^ (N_half - poleOrder c n t) * ((-2 : ℚ)⁻¹) ^ poleOrder c n t := by
          rw [← pow_add, Nat.sub_add_cancel hpo_le_N]
        rw [h1, inv_pow]
        have hne : (-2 : ℚ) ^ (N_half - poleOrder c n t) ≠ 0 := by positivity
        field_simp [hne]
      have hpow_prod : (-1 / 2 : ℚ) ^ poleOrder c n t =
          ∏ i : Fin c.s, (if k ≤ c.m i * n then 1 else if c.m i * n ≤ t ∧ t < k then (-1 / 2 : ℚ) else 1) := by
        have ht_lt : t < k := (Finset.mem_Ico.mp ht).2
        have heq : (fun i : Fin c.s => if k ≤ c.m i * n then (1 : ℚ) else if c.m i * n ≤ t ∧ t < k then (-1 / 2 : ℚ) else 1) =
            fun i : Fin c.s => if c.m i * n ≤ t then (-1 / 2 : ℚ) else 1 := by
          ext i
          by_cases hki : k ≤ c.m i * n
          · simp [hki, show ¬ c.m i * n ≤ t by omega]
          · simp [hki, ht_lt]
        rw [heq, ← Finset.prod_filter, Finset.prod_const]; rfl
      rw [hQ_of_eq]
      dsimp only [P, Q_rem, Q_int, U_reg]
      simp only [add_zero, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_prod]
      have hW_eq : (W_poly c).eval ((k : ℚ) - z0) = W_rat c ((k : ℚ) - z0) := by
        cases c <;> simp [W_poly, W_rat]
      rw [hW_eq]
      have hQint_eval : (∏ j ∈ Finset.range (c.D * n + 1), (z0 - (j : ℚ)))⁻¹ =
          ∏ j ∈ Finset.range (c.D * n + 1), (z0 - (j : ℚ))⁻¹ := by
        rw [Finset.prod_inv_distrib]
      have h1 : (((-2 : ℚ) ^ N_half)⁻¹) *
            ((∏ i : Fin c.s,
              ((Nat.factorial (c.d i * n + 1) : ℚ) *
                (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - z0)) *
                (if k ≤ c.m i * n then
                  ∏ u ∈ Finset.Ico k (c.m i * n), ((2 * u + 1 : ℚ) - 2 * z0)
                else 1)))) /
            (((-2 : ℚ) ^ (N_half - poleOrder c n t))⁻¹ *
              (∏ i : Fin c.s,
                (if k ≤ c.m i * n then (1 : ℚ) else
                  ∏ u ∈ (Finset.Ico (c.m i * n) k).erase t, ((2 * u + 1 : ℚ) - 2 * z0)))) =
            ∏ i : Fin c.s,
              ((Nat.factorial (c.d i * n + 1) : ℚ) *
                (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - z0)) *
                (if k ≤ c.m i * n then
                  ∏ u ∈ Finset.Ico k (c.m i * n), ((2 * u + 1 : ℚ) - 2 * z0)
                else
                  (∏ u ∈ (Finset.Ico (c.m i * n) k).erase t, ((2 * u + 1 : ℚ) - 2 * z0)⁻¹) *
                    (if c.m i * n ≤ t ∧ t < k then (-1 / 2 : ℚ) else 1))) := by
        rw [mul_div_mul_comm, hconst_ratio, hpow_prod, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs <;> simp only [Finset.prod_inv_distrib, div_eq_mul_inv, inv_one, one_mul, mul_one] <;> ring
      have heval_i1 : ∀ i : Fin c.s,
          (if k ≤ c.m i * n then
            ∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)
          else 1).eval z0 =
          (if k ≤ c.m i * n then
            ∏ u ∈ Finset.Ico k (c.m i * n), ((2 * (u : ℚ) + 1) - 2 * z0)
          else 1) := by
        intro i; split_ifs <;> simp [eval_prod, eval_sub, eval_C, eval_X]
      have heval_i2 : ∀ i : Fin c.s,
          (if k ≤ c.m i * n then (1 : Polynomial ℚ) else
            ∏ u ∈ (Finset.Ico (c.m i * n) k).erase t, (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)).eval z0 =
          (if k ≤ c.m i * n then (1 : ℚ) else
            ∏ u ∈ (Finset.Ico (c.m i * n) k).erase t, ((2 * (u : ℚ) + 1) - 2 * z0)) := by
        intro i; split_ifs <;> simp [eval_prod, eval_sub, eval_C, eval_X]
      simp_rw [heval_i1, heval_i2]
      rw [← hQint_eval]
      calc ((2 : ℚ) ^ (c.s * k))⁻¹ * ((-2 : ℚ) ^ N_half)⁻¹ * W_rat c ((k : ℚ) - z0) *
            (∏ i : Fin c.s, ((Nat.factorial (c.d i * n + 1) : ℚ) *
              (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - z0)) *
              (if k ≤ c.m i * n then ∏ u ∈ Finset.Ico k (c.m i * n), (2 * (u : ℚ) + 1 - 2 * z0) else 1))) /
            (((-2 : ℚ) ^ (N_half - poleOrder c n t))⁻¹ *
              (∏ i : Fin c.s, (if k ≤ c.m i * n then 1 else
                ∏ u ∈ (Finset.Ico (c.m i * n) k).erase t, (2 * (u : ℚ) + 1 - 2 * z0))) *
              ∏ j ∈ Finset.range (c.D * n + 1), (z0 - (j : ℚ)))
          = ((2 : ℚ) ^ (c.s * k))⁻¹ * W_rat c ((k : ℚ) - z0) *
              ((((-2 : ℚ) ^ N_half)⁻¹ *
                ∏ i : Fin c.s, ((Nat.factorial (c.d i * n + 1) : ℚ) *
                  (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - z0)) *
                  (if k ≤ c.m i * n then ∏ u ∈ Finset.Ico k (c.m i * n), (2 * (u : ℚ) + 1 - 2 * z0) else 1))) /
               (((-2 : ℚ) ^ (N_half - poleOrder c n t))⁻¹ *
                ∏ i : Fin c.s, (if k ≤ c.m i * n then 1 else
                  ∏ u ∈ (Finset.Ico (c.m i * n) k).erase t, (2 * (u : ℚ) + 1 - 2 * z0)))) *
              (∏ j ∈ Finset.range (c.D * n + 1), (z0 - (j : ℚ)))⁻¹ := by ring
        _ = _ := by rw [h1]
    -- Match logarithmic derivatives L1 = U_logDeriv1 and L2 = U_logDeriv2
    have hL1_eq : P.derivative.eval z0 / P.eval z0 - (Q_of z0).derivative.eval z0 / (Q_of z0).eval z0 =
        U_logDeriv1 c n k t := by
      have hP_ld1 : P.derivative.eval z0 / P.eval z0 =
          ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).derivative.eval z0 /
            ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).eval z0 +
          ∑ i : Fin c.s,
            ((∑ u ∈ Finset.Icc (c.d i * n + 2) k, (-1 : ℚ) / ((u : ℚ) - z0)) +
            (if k ≤ c.m i * n then
              ∑ u ∈ Finset.Ico k (c.m i * n), (-2 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0)
            else 0)) := by
        dsimp only [P]
        have hC_ne : (Polynomial.C (((2 : ℚ) ^ (c.s * k))⁻¹ * ((-2 : ℚ) ^ N_half)⁻¹)).eval z0 ≠ 0 := by
          simp
        have hprod_ne : (∏ i : Fin c.s,
            (Polynomial.C (Nat.factorial (c.d i * n + 1) : ℚ) *
              (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)) *
              (if k ≤ c.m i * n then
                ∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)
              else 1))).eval z0 ≠ 0 := by
          intro h0; apply hP_ne; dsimp only [P]; rw [eval_mul, h0, mul_zero]
        rw [poly_logDeriv1_mul _ _ z0 (by rw [eval_mul]; exact mul_ne_zero hC_ne hW_ne) hprod_ne,
          poly_logDeriv1_mul _ _ z0 hC_ne hW_ne]
        simp only [Polynomial.derivative_C, eval_zero, zero_div, zero_add]
        congr 1
        rw [poly_logDeriv1_prod _ _ z0 (fun i _ => by
          rw [eval_prod] at hprod_ne; exact (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i))]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfi_ne : (Polynomial.C (Nat.factorial (c.d i * n + 1) : ℚ) *
              (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)) *
              (if k ≤ c.m i * n then
                ∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)
              else 1)).eval z0 ≠ 0 := by
          rw [eval_prod] at hprod_ne; exact (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
        simp only [eval_mul] at hfi_ne
        have h1ne := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hfi_ne).1).1
        have h2ne := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hfi_ne).1).2
        have h3ne := (mul_ne_zero_iff.mp hfi_ne).2
        rw [poly_logDeriv1_mul _ _ z0 (by rw [eval_mul]; exact mul_ne_zero h1ne h2ne) h3ne,
          poly_logDeriv1_mul _ _ z0 h1ne h2ne]
        simp only [Polynomial.derivative_C, eval_zero, zero_div, zero_add]
        congr 1
        · rw [poly_logDeriv1_prod _ _ z0 (fun u hu => by
            rw [eval_prod] at h2ne; exact (Finset.prod_ne_zero_iff.mp h2ne) u hu)]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X]
        · split_ifs at h3ne ⊢ with hki
          · rw [poly_logDeriv1_prod _ _ z0 (fun u hu => by
              rw [eval_prod] at h3ne; exact (Finset.prod_ne_zero_iff.mp h3ne) u hu)]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
              Polynomial.derivative_mul]
          · simp
      have hQ_ld1 : (Q_of z0).derivative.eval z0 / (Q_of z0).eval z0 =
          (∑ i : Fin c.s,
            (if k ≤ c.m i * n then 0 else
              ∑ u ∈ (Finset.Ico (c.m i * n) k).erase t, (-2 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0))) +
          ∑ j ∈ Finset.range (c.D * n + 1), (1 : ℚ) / (z0 - (j : ℚ)) := by
        rw [hQ_of_eq] at hQ_ne ⊢
        simp only [eval_mul] at hQ_ne
        have h1ne := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hQ_ne).1).1
        have h2ne := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hQ_ne).1).2
        have h3ne := (mul_ne_zero_iff.mp hQ_ne).2
        rw [poly_logDeriv1_mul _ _ z0 (by rw [eval_mul]; exact mul_ne_zero h1ne h2ne) h3ne,
          poly_logDeriv1_mul _ _ z0 h1ne h2ne]
        simp only [Polynomial.derivative_C, eval_zero, zero_div, zero_add]
        congr 1
        · dsimp only [Q_rem] at h2ne ⊢
          rw [poly_logDeriv1_prod _ _ z0 (fun i _ => by
            rw [eval_prod] at h2ne; exact (Finset.prod_ne_zero_iff.mp h2ne) i (Finset.mem_univ i))]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hine : (if k ≤ c.m i * n then (1 : Polynomial ℚ) else
              ∏ u ∈ (Finset.Ico (c.m i * n) k).erase t, (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)).eval z0 ≠ 0 := by
            rw [eval_prod] at h2ne; exact (Finset.prod_ne_zero_iff.mp h2ne) i (Finset.mem_univ i)
          split_ifs at hine ⊢ with hki
          · simp
          · rw [poly_logDeriv1_prod _ _ z0 (fun u hu => by
              rw [eval_prod] at hine; exact (Finset.prod_ne_zero_iff.mp hine) u hu)]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
              Polynomial.derivative_mul]
        · dsimp only [Q_int] at h3ne ⊢
          rw [poly_logDeriv1_prod _ _ z0 (fun j hj => by
            rw [eval_prod] at h3ne; exact (Finset.prod_ne_zero_iff.mp h3ne) j hj)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Polynomial.derivative_X_sub_C]
      have hW_ld1 : ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).derivative.eval z0 /
          ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).eval z0 =
          match c with
          | .s2 => -4 / (1 + 4 * ((k : ℚ) - z0))
          | .s3 => -(2 + 8 * ((k : ℚ) - z0)) / (1 + 2 * ((k : ℚ) - z0) + 4 * ((k : ℚ) - z0) ^ 2) := by
        cases c
        · dsimp [W_poly]
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp,
            Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
            Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_zero,
            eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_zero]
          ring
        · dsimp [W_poly]
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
            Polynomial.X_comp, Polynomial.one_comp, Polynomial.derivative_add, Polynomial.derivative_mul,
            Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
            Polynomial.derivative_one, Polynomial.derivative_zero, eval_add, eval_mul, eval_pow, eval_sub,
            eval_C, eval_X, eval_one, eval_zero, eval_natCast, Nat.cast_ofNat]
          ring
      rw [hP_ld1, hQ_ld1, hW_ld1]
      unfold U_logDeriv1
      dsimp only
      have hsub_sum :
          (∑ i : Fin c.s,
            ((∑ u ∈ Finset.Icc (c.d i * n + 2) k, (-1 : ℚ) / ((u : ℚ) - z0)) +
            (if k ≤ c.m i * n then
              ∑ u ∈ Finset.Ico k (c.m i * n), (-2 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0)
            else 0))) -
          (∑ i : Fin c.s,
            (if k ≤ c.m i * n then 0 else
              ∑ u ∈ (Finset.Ico (c.m i * n) k).erase t, (-2 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0))) =
          ∑ i : Fin c.s,
            ((∑ u ∈ Finset.Icc (c.d i * n + 2) k, (-1 : ℚ) / ((u : ℚ) - z0)) +
            (if k ≤ c.m i * n then
              ∑ u ∈ Finset.Ico k (c.m i * n), (-2 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0)
            else
              ∑ u ∈ (Finset.Ico (c.m i * n) k).erase t, (2 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · ring
        · rw [add_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun u _ => by ring
      dsimp only [z0] at hsub_sum ⊢
      rw [← hsub_sum]
      cases c <;> ring
    have hL2_eq :
        (P.derivative.derivative.eval z0 * P.eval z0 - (P.derivative.eval z0) ^ 2) / (P.eval z0) ^ 2 -
        ((Q_of z0).derivative.derivative.eval z0 * (Q_of z0).eval z0 - ((Q_of z0).derivative.eval z0) ^ 2) /
          ((Q_of z0).eval z0) ^ 2 = U_logDeriv2 c n k t := by
      have hP_ld2 :
          (P.derivative.derivative.eval z0 * P.eval z0 - (P.derivative.eval z0) ^ 2) / (P.eval z0) ^ 2 =
          (((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).derivative.derivative.eval z0 *
              ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).eval z0 -
            (((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).derivative.eval z0) ^ 2) /
            (((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).eval z0) ^ 2 +
          ∑ i : Fin c.s,
            ((∑ u ∈ Finset.Icc (c.d i * n + 2) k, -(1 : ℚ) / ((u : ℚ) - z0) ^ 2) +
            (if k ≤ c.m i * n then
              ∑ u ∈ Finset.Ico k (c.m i * n), -(4 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0) ^ 2
            else 0)) := by
        dsimp only [P]
        have hC_ne : (Polynomial.C (((2 : ℚ) ^ (c.s * k))⁻¹ * ((-2 : ℚ) ^ N_half)⁻¹)).eval z0 ≠ 0 := by
          simp
        have hprod_ne : (∏ i : Fin c.s,
            (Polynomial.C (Nat.factorial (c.d i * n + 1) : ℚ) *
              (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)) *
              (if k ≤ c.m i * n then
                ∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)
              else 1))).eval z0 ≠ 0 := by
          intro h0; apply hP_ne; dsimp only [P]; rw [eval_mul, h0, mul_zero]
        rw [poly_logDeriv2_mul _ _ z0 (by rw [eval_mul]; exact mul_ne_zero hC_ne hW_ne) hprod_ne,
          poly_logDeriv2_mul _ _ z0 hC_ne hW_ne]
        simp only [Polynomial.derivative_C, Polynomial.derivative_zero, eval_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_self, zero_div, zero_add]
        congr 1
        rw [poly_logDeriv2_prod _ _ z0 (fun i _ => by
          rw [eval_prod] at hprod_ne; exact (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i))]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfi_ne : (Polynomial.C (Nat.factorial (c.d i * n + 1) : ℚ) *
              (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)) *
              (if k ≤ c.m i * n then
                ∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)
              else 1)).eval z0 ≠ 0 := by
          rw [eval_prod] at hprod_ne; exact (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
        simp only [eval_mul] at hfi_ne
        have h1ne := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hfi_ne).1).1
        have h2ne := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hfi_ne).1).2
        have h3ne := (mul_ne_zero_iff.mp hfi_ne).2
        rw [poly_logDeriv2_mul _ _ z0 (by rw [eval_mul]; exact mul_ne_zero h1ne h2ne) h3ne,
          poly_logDeriv2_mul _ _ z0 h1ne h2ne]
        simp only [Polynomial.derivative_C, Polynomial.derivative_zero, eval_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_self, zero_div, zero_add]
        congr 1
        · rw [poly_logDeriv2_prod _ _ z0 (fun u hu => by
            rw [eval_prod] at h2ne; exact (Finset.prod_ne_zero_iff.mp h2ne) u hu)]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X]
        · split_ifs at h3ne ⊢ with hki
          · rw [poly_logDeriv2_prod _ _ z0 (fun u hu => by
              rw [eval_prod] at h3ne; exact (Finset.prod_ne_zero_iff.mp h3ne) u hu)]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
              Polynomial.derivative_mul]
            ring
          · simp
      have hQ_ld2 :
          ((Q_of z0).derivative.derivative.eval z0 * (Q_of z0).eval z0 - ((Q_of z0).derivative.eval z0) ^ 2) /
            ((Q_of z0).eval z0) ^ 2 =
          (∑ i : Fin c.s,
            (if k ≤ c.m i * n then 0 else
              ∑ u ∈ (Finset.Ico (c.m i * n) k).erase t, -(4 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0) ^ 2)) +
          ∑ j ∈ Finset.range (c.D * n + 1), -(1 : ℚ) / (z0 - (j : ℚ)) ^ 2 := by
        rw [hQ_of_eq] at hQ_ne ⊢
        simp only [eval_mul] at hQ_ne
        have h1ne := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hQ_ne).1).1
        have h2ne := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hQ_ne).1).2
        have h3ne := (mul_ne_zero_iff.mp hQ_ne).2
        rw [poly_logDeriv2_mul _ _ z0 (by rw [eval_mul]; exact mul_ne_zero h1ne h2ne) h3ne,
          poly_logDeriv2_mul _ _ z0 h1ne h2ne]
        simp only [Polynomial.derivative_C, Polynomial.derivative_zero, eval_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_self, zero_div, zero_add]
        congr 1
        · dsimp only [Q_rem] at h2ne ⊢
          rw [poly_logDeriv2_prod _ _ z0 (fun i _ => by
            rw [eval_prod] at h2ne; exact (Finset.prod_ne_zero_iff.mp h2ne) i (Finset.mem_univ i))]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hine : (if k ≤ c.m i * n then (1 : Polynomial ℚ) else
              ∏ u ∈ (Finset.Ico (c.m i * n) k).erase t, (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)).eval z0 ≠ 0 := by
            rw [eval_prod] at h2ne; exact (Finset.prod_ne_zero_iff.mp h2ne) i (Finset.mem_univ i)
          split_ifs at hine ⊢ with hki
          · simp
          · rw [poly_logDeriv2_prod _ _ z0 (fun u hu => by
              rw [eval_prod] at hine; exact (Finset.prod_ne_zero_iff.mp hine) u hu)]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
              Polynomial.derivative_mul]
            ring
        · dsimp only [Q_int] at h3ne ⊢
          rw [poly_logDeriv2_prod _ _ z0 (fun j hj => by
            rw [eval_prod] at h3ne; exact (Finset.prod_ne_zero_iff.mp h3ne) j hj)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Polynomial.derivative_X_sub_C]
      have hW_ld2 :
          (((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).derivative.derivative.eval z0 *
              ((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).eval z0 -
            (((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).derivative.eval z0) ^ 2) /
            (((W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X)).eval z0) ^ 2 =
          match c with
          | .s2 => -(16 : ℚ) / (1 + 4 * ((k : ℚ) - z0)) ^ 2
          | .s3 => (8 * (1 + 2 * ((k : ℚ) - z0) + 4 * ((k : ℚ) - z0) ^ 2) - (2 + 8 * ((k : ℚ) - z0)) ^ 2) /
              (1 + 2 * ((k : ℚ) - z0) + 4 * ((k : ℚ) - z0) ^ 2) ^ 2 := by
        cases c
        · dsimp [W_poly]
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp,
            Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
            Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_zero,
            eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_zero]
          ring
        · dsimp [W_poly]
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
            Polynomial.X_comp, Polynomial.one_comp, Polynomial.derivative_add, Polynomial.derivative_mul,
            Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
            Polynomial.derivative_one, Polynomial.derivative_zero, eval_add, eval_mul, eval_pow, eval_sub,
            eval_C, eval_X, eval_one, eval_zero, eval_natCast, Nat.cast_ofNat]
          ring
      rw [hP_ld2, hQ_ld2, hW_ld2]
      unfold U_logDeriv2
      dsimp only
      have hsub1 :
          (∑ i : Fin c.s,
            ((∑ u ∈ Finset.Icc (c.d i * n + 2) k, -(1 : ℚ) / ((u : ℚ) - z0) ^ 2) +
            (if k ≤ c.m i * n then
              ∑ u ∈ Finset.Ico k (c.m i * n), -(4 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0) ^ 2
            else 0))) -
          (∑ i : Fin c.s,
            (if k ≤ c.m i * n then 0 else
              ∑ u ∈ (Finset.Ico (c.m i * n) k).erase t, -(4 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0) ^ 2)) =
          -(∑ i : Fin c.s,
            ((∑ u ∈ Finset.Icc (c.d i * n + 2) k, (1 : ℚ) / ((u : ℚ) - z0) ^ 2) +
            (if k ≤ c.m i * n then
              ∑ u ∈ Finset.Ico k (c.m i * n), (4 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0) ^ 2
            else
              ∑ u ∈ (Finset.Ico (c.m i * n) k).erase t, (-4 : ℚ) / ((2 * (u : ℚ) + 1) - 2 * z0) ^ 2))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rw [sub_zero, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun u _ => by ring
        · rw [add_zero, sub_eq_add_neg, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun u _ => by ring
      have hsub2 :
          -(∑ j ∈ Finset.range (c.D * n + 1), -(1 : ℚ) / (z0 - (j : ℚ)) ^ 2) =
          ∑ j ∈ Finset.range (c.D * n + 1), (1 : ℚ) / (z0 - (j : ℚ)) ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      dsimp only [z0] at hsub1 hsub2 ⊢
      have hlin : ∀ (w A B C A' C' : ℚ), A - B = -A' → -C = C' → (w + A) - (B + C) = w - A' + C' := by
        intros; linarith
      cases c <;> exact hlin _ _ _ _ _ _ hsub1 hsub2
    -- Finally match localJet top coeff with R_rat c n k t for poleOrder ∈ {1, 2, 3}
    rw [hmt, localJet_top_coeff P (Q_of z0) z0 (poleOrder c n t) hpo1 hpo3]
    unfold R_rat
    have hderiv := deriv_div_eq_logDeriv P (Q_of z0) z0 hP_ne hQ_ne
    dsimp only at hderiv
    rw [hu0_eq, hL1_eq, hL2_eq] at hderiv
    interval_cases hpo : poleOrder c n t
    · dsimp only; rw [hu0_eq]; ring
    · dsimp only; rw [hu0_eq, hderiv.1]; ring
    · dsimp only; rw [hu0_eq, hderiv.2]; ring
  linarith [hmul_fac, hInt_sum, hHalf_sum]

end CatalanIrrationality
