import CatalanIrrationalityLean.Approximants
import CatalanIrrationalityLean.Numerical
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Blueprint §2.3: Analytic bounds, local coefficient estimates, and non-vanishing (`A1`–`A10`)

Covers blueprint IDs: `A1`, `A2`, `A3`, `A4`, `A5`, `A6`, `A7`, `A8`, `A9`, `A10`.
Uses pure real/algebraic local coefficient bounds for `A4` (no complex analysis).
-/

namespace CatalanIrrationality

set_option maxHeartbeats 3000000

open scoped BigOperators Nat

private theorem analytic_log_factorial_error (N : ℕ) :
    0 ≤ Real.log (Nat.factorial N : ℝ) - ((N : ℝ) * Real.log (N : ℝ) - N) ∧
    Real.log (Nat.factorial N : ℝ) - ((N : ℝ) * Real.log (N : ℝ) - N) ≤
      1 + Real.log (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hzero : N = 0
    · subst N
      norm_num
    have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hn1 : (0 : ℝ) < ((N : ℝ) + 1) := by linarith
    have hfac : (Nat.factorial N : ℝ) ≠ 0 := by positivity
    have hquot : (0 : ℝ) < ((N : ℝ) + 1) / N := div_pos hn1 hn
    have hupper := Real.log_le_sub_one_of_pos hquot
    have hlower := Real.one_sub_inv_le_log_of_pos hquot
    rw [Real.log_div hn1.ne' hn.ne'] at hupper hlower
    rw [inv_div] at hlower
    have hdelta_hi : (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log N) ≤ 1 := by
      have hi := mul_le_mul_of_nonneg_left hupper hn.le
      have eq : (N : ℝ) * (((N : ℝ) + 1) / N - 1) = 1 := by
        field_simp
        <;> ring
      rwa [eq] at hi
    have hdelta_lo : (1 : ℝ) ≤
        ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) - Real.log N) := by
      have hi := mul_le_mul_of_nonneg_left hlower hn1.le
      have eq : ((N : ℝ) + 1) * (1 - (N : ℝ) / ((N : ℝ) + 1)) = 1 := by
        field_simp
        <;> ring
      rwa [eq] at hi
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul hn1.ne' hfac]
    constructor <;> nlinarith only [ih.1, ih.2, hdelta_hi, hdelta_lo]

private theorem analytic_half_prod_bounds (N : ℕ) :
    (Nat.factorial N : ℝ) / (2 * (N : ℝ) + 1) ≤
      ∏ v ∈ Finset.Icc 1 N, ((v : ℝ) - 1 / 2) ∧
    (∏ v ∈ Finset.Icc 1 N, ((v : ℝ) - 1 / 2)) ≤ (Nat.factorial N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hd : 0 < (2 * (N : ℝ) + 1) := by positivity
    have hd' : 0 < (2 * ((N : ℝ) + 1) + 1) := by positivity
    have hnonneg : 0 ≤ (N : ℝ) + 1 - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hfact : 0 ≤ (Nat.factorial N : ℝ) := by positivity
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.1 hnonneg)
      have hid : (Nat.factorial N : ℝ) / (2 * (N : ℝ) + 1) * ((N : ℝ) + 1 - 1 / 2) =
          (Nat.factorial N : ℝ) / 2 := by
        field_simp
        <;> ring
      rw [hid, div_le_iff₀ hd']
      nlinarith
    · exact (mul_le_mul_of_nonneg_right ih.2 hnonneg).trans
        (by rw [mul_comm ((N : ℝ) + 1)]; exact mul_le_mul_of_nonneg_left (by linarith) hfact)


/-- Blueprint `A1` (v2, §4 & Lemma 6 before eq. (10)): Half-integer product comparison
and elementary Stirling bound `log(N!) = N log N - N + O(log(N + 2))`. -/
theorem A1_half_factorial_and_stirling :
    (∀ N : ℕ,
      (Nat.factorial N : ℝ) / (2 * (N : ℝ) + 1) ≤
        ∏ v ∈ Finset.Icc 1 N, ((v : ℝ) - 1 / 2) ∧
      ∏ v ∈ Finset.Icc 1 N, ((v : ℝ) - 1 / 2) ≤ (Nat.factorial N : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      |Real.log (Nat.factorial N : ℝ) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))| ≤
        C * Real.log ((N : ℝ) + 2)) := by
  refine ⟨analytic_half_prod_bounds, 3, by norm_num, fun N => ?_⟩
  have he := analytic_log_factorial_error N
  rw [abs_of_nonneg he.1]
  have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hlog₂ := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at hlog₂
  have hlog₂N := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≤ (N : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlogN : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
    by_cases hn : N = 0
    · simp [hn, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  linarith [he.2]

private def analyticTailFactor (m k t : ℕ) : ℚ :=
  if k ≤ m then ∏ u ∈ Finset.Ico k m, (2 * ((u : ℚ) - t))
  else
    (∏ u ∈ (Finset.Ico m k).erase t, (2 * ((u : ℚ) - t))⁻¹) *
      (if m ≤ t ∧ t < k then (-1 / 2 : ℚ) else 1)

private theorem analytic_tail_factor_succ (m k t : ℕ) (ht : t < k) :
    analyticTailFactor m (k + 1) t =
      analyticTailFactor m k t * (2 * ((k : ℚ) - t))⁻¹ := by
  have hL : 2 * ((k : ℚ) - t) ≠ 0 := by
    have h : (t : ℚ) < k := by exact_mod_cast ht
    positivity
  by_cases hkm : k < m
  · rw [analyticTailFactor, analyticTailFactor, if_pos (by omega : k + 1 ≤ m),
      if_pos hkm.le, Finset.prod_eq_prod_Ico_succ_bot hkm]
    have hsub : (k : ℚ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
    field_simp [hsub]
  · have hmk : m ≤ k := by omega
    by_cases heq : k = m
    · subst m
      rw [analyticTailFactor, analyticTailFactor, if_neg (by omega : ¬ k + 1 ≤ k),
        if_pos le_rfl, if_neg (by omega : ¬ (k ≤ t ∧ t < k + 1))]
      rw [Nat.Ico_succ_right_eq_insert_Ico (le_rfl : k ≤ k)]
      have hnot : t ∉ insert k (Finset.Ico k k) := by simp [ht.ne]
      rw [Finset.erase_eq_of_notMem hnot]
      simp
    · have hiff : (m ≤ t ∧ t < k + 1) ↔ (m ≤ t ∧ t < k) := by omega
      rw [analyticTailFactor, analyticTailFactor, if_neg (by omega : ¬ k + 1 ≤ m),
        if_neg (by omega : ¬ k ≤ m), if_congr hiff rfl rfl,
        Nat.Ico_succ_right_eq_insert_Ico hmk,
        Finset.erase_insert_of_ne (Nat.ne_of_lt ht).symm,
        Finset.prod_insert (by simp)]
      ring

private theorem analytic_W_pos (c : Case) {x : ℝ} (hx : 0 ≤ x) :
    0 < W_real c x := by
  cases c <;> simp [W_real] <;> positivity

private theorem analytic_U_rewrite (c : Case) (n k t : ℕ) :
   U_reg c n k t 0 =
    ((2 : ℚ) ^ (c.s * k))⁻¹ * W_rat c ((k : ℚ) - ((t : ℚ) + 1 / 2)) *
    (∏ i : Fin c.s,
      ((Nat.factorial (c.d i * n + 1) : ℚ) *
        (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - ((t : ℚ) + 1 / 2))) *
        analyticTailFactor (c.m i * n) k t)) *
    (∏ j ∈ Finset.range (c.D * n + 1), (((t : ℚ) + 1 / 2) - j)⁻¹) := by
  simp only [U_reg, add_zero, analyticTailFactor]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  split_ifs
  · exact Finset.prod_congr rfl (fun _ _ => by ring)
  all_goals
    congr 1
    exact Finset.prod_congr rfl (fun _ _ => by congr 1 <;> ring)

private theorem analytic_U_succ (c : Case) (n k t : ℕ) (hn : 1 ≤ n)
    (ht : c.m1 * n ≤ t) (htk : t < k) :
    (U_reg c n (k + 1) t 0 : ℝ) * W_real c ((k : ℝ) - t - 1 / 2) =
      (U_reg c n k t 0 : ℝ) * ((4 : ℝ) ^ c.s)⁻¹ *
        (1 + 1 / (2 * ((k : ℝ) - t))) ^ c.s * W_real c ((k : ℝ) - t + 1 / 2) := by
  have hind (i : Fin c.s) : c.d i * n + 2 ≤ k + 1 := by
    have h : c.d i < c.m1 := by cases c <;> fin_cases i <;> decide
    have h' := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < n)
    omega
  have hprod : (∏ i : Fin c.s,
      ((Nat.factorial (c.d i * n + 1) : ℚ) *
        (∏ u ∈ Finset.Icc (c.d i * n + 2) (k + 1), ((u : ℚ) - ((t : ℚ) + 1 / 2))) *
        analyticTailFactor (c.m i * n) (k + 1) t)) =
      (∏ i : Fin c.s,
      ((Nat.factorial (c.d i * n + 1) : ℚ) *
        (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - ((t : ℚ) + 1 / 2))) *
        analyticTailFactor (c.m i * n) k t)) *
        (((k : ℚ) + 1 - ((t : ℚ) + 1 / 2)) * (2 * ((k : ℚ) - t))⁻¹) ^ c.s := by
    have hc (x : ℚ) : (∏ _ : Fin c.s, x) = x ^ c.s := by simp
    rw [← hc, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.prod_Icc_succ_top (hind i), analytic_tail_factor_succ _ _ _ htk,
      Nat.cast_add, Nat.cast_one]
    ring
  have hK : (t : ℝ) < k := by exact_mod_cast htk
  have harg : (k : ℝ) + 1 - ((t : ℝ) + 1 / 2) = (k : ℝ) - t + 1 / 2 := by ring
  have harg' : (k : ℝ) - ((t : ℝ) + 1 / 2) = (k : ℝ) - t - 1 / 2 := by ring
  have hratio : ((k : ℝ) + 1 - ((t : ℝ) + 1 / 2)) * (2 * ((k : ℝ) - t))⁻¹ =
      (2 : ℝ)⁻¹ * (1 + 1 / (2 * ((k : ℝ) - t))) := by
    field_simp
    <;> ring
  rw [analytic_U_rewrite, analytic_U_rewrite, hprod]
  push_cast
  simp only [W_rat_cast, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
  rw [hratio, harg', harg, Nat.mul_succ, pow_add, mul_inv, mul_pow, inv_pow]
  have hfour : (4 : ℝ) ^ c.s = (2 : ℝ) ^ c.s * (2 : ℝ) ^ c.s := by
    rw [← mul_pow]; norm_num
  rw [hfour, mul_inv]
  ring


/-- Blueprint `A2` (v2, Lemma 6, eq. (9)): Telescoping identity for `U_{t+h}(0)` in terms of `U_{t+1}(0)`. -/
theorem A2_U_telescoping (c : Case) (n t h : ℕ) (hn : 1 ≤ n) (ht : c.m1 * n ≤ t) (hh : 1 ≤ h) :
    (U_reg c n (t + h) t 0 : ℝ) =
      (U_reg c n (t + 1) t 0 : ℝ) * ((4 : ℝ) ^ (c.s * (h - 1)))⁻¹ *
        (∏ j ∈ Finset.Ico 1 h, (1 + (1 : ℝ) / (2 * (j : ℝ))) ^ c.s) *
        (W_real c ((h : ℝ) - 1 / 2) / W_real c (1 / 2)) := by
  cases h with
  | zero => omega
  | succ j =>
    have hmain (q : ℕ) :
        (U_reg c n (t + (q + 1)) t 0 : ℝ) =
          (U_reg c n (t + 1) t 0 : ℝ) * ((4 : ℝ) ^ (c.s * q))⁻¹ *
          (∏ l ∈ Finset.Ico 1 (q + 1), (1 + (1 : ℝ) / (2 * (l : ℝ))) ^ c.s) *
          (W_real c ((q : ℝ) + 1 / 2) / W_real c (1 / 2)) := by
      induction q with
      | zero =>
        have hw := (analytic_W_pos c (show (0 : ℝ) ≤ 1 / 2 by norm_num)).ne'
        simp only [Nat.mul_zero, pow_zero, inv_one, mul_one, Nat.zero_add,
          Finset.Ico_self, Finset.prod_empty, Nat.cast_zero, zero_add, div_self hw]
      | succ q ih =>
        have hs := analytic_U_succ c n (t + (q + 1)) t hn ht (by omega)
        have h1 : (t + (q + 1) : ℕ) + 1 = t + (q + 1 + 1) := by omega
        rw [h1] at hs
        push_cast at hs ⊢
        have hw := (analytic_W_pos c (show (0 : ℝ) ≤ (q : ℝ) + 1 / 2 by positivity)).ne'
        have he₁ : (t : ℝ) + ((q : ℝ) + 1) - (t : ℝ) - 1 / 2 = (q : ℝ) + 1 / 2 := by ring
        have he₂ : (t : ℝ) + ((q : ℝ) + 1) - (t : ℝ) + 1 / 2 = (q : ℝ) + 1 + 1 / 2 := by ring
        have he₃ : (t : ℝ) + ((q : ℝ) + 1) - (t : ℝ) = (q : ℝ) + 1 := by ring
        rw [he₁, he₂, he₃, ih] at hs
        rw [Finset.prod_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le q)), Nat.mul_succ, pow_add, mul_inv]
        push_cast
        apply (mul_left_inj' hw).mp
        rw [hs]
        field_simp
        <;> ring
    simpa only [Nat.add_sub_cancel, Nat.cast_succ, show ∀ x : ℝ, x + 1 / 2 = x + 1 - 1 / 2 by
      intro x; ring] using hmain j

private noncomputable def analyticHalfProd (N : ℕ) : ℝ := ∏ v ∈ Finset.Icc 1 N, ((v : ℝ) - 1 / 2)

private theorem analytic_half_prod_pos (N : ℕ) : 0 < analyticHalfProd N := by
  unfold analyticHalfProd
  apply Finset.prod_pos
  intro v hv
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
  linarith

private theorem analytic_half_prod_succ (N : ℕ) :
    analyticHalfProd (N + 1) = analyticHalfProd N * ((N : ℝ) + 1 / 2) := by
  unfold analyticHalfProd
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1), Nat.cast_add, Nat.cast_one]
  ring

private theorem analytic_abs_head_prod (d t : ℕ) (hdt : d < t) :
    (∏ u ∈ Finset.Icc (d + 2) (t + 1), |(u : ℝ) - ((t : ℝ) + 1 / 2)|) =
      analyticHalfProd (t - d - 1) / 2 := by
  rw [Finset.prod_Icc_succ_top (by omega : d + 2 ≤ t + 1)]
  have hlast : |(((t + 1 : ℕ) : ℝ)) - ((t : ℝ) + 1 / 2)| = 1 / 2 := by
    push_cast
    rw [show (t : ℝ) + 1 - ((t : ℝ) + 1 / 2) = 1 / 2 by ring, abs_of_pos (by norm_num)]
  rw [hlast]
  simp only [div_eq_mul_inv, one_mul]
  congr 1
  unfold analyticHalfProd
  apply Finset.prod_bij (fun u _ => t + 1 - u)
  · intro u hu
    simp only [Finset.mem_Icc] at hu ⊢
    omega
  · intro u hu v hv he
    simp only [Finset.mem_Icc] at hu hv
    omega
  · intro v hv
    simp only [Finset.mem_Icc] at hv
    refine ⟨t + 1 - v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro u hu
    have h : (u : ℝ) ≤ t := by exact_mod_cast (Finset.mem_Icc.mp hu).2
    rw [abs_of_nonpos (by linarith)]
    rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hu).2; omega)]
    push_cast
    ring

private theorem analytic_den_prod (D t : ℕ) (hD : D ≤ t) :
    (∏ j ∈ Finset.range (D + 1), ((t : ℝ) + 1 / 2 - (j : ℝ))) =
      analyticHalfProd (t + 1) / analyticHalfProd (t - D) := by
  have heq : (∏ j ∈ Finset.range (D + 1), ((t : ℝ) + 1 / 2 - (j : ℝ))) =
      ∏ v ∈ Finset.Icc (t - D + 1) (t + 1), ((v : ℝ) - 1 / 2) := by
    apply Finset.prod_bij (fun j _ => t + 1 - j)
    · intro j hj
      have := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj i hi he
      have := Finset.mem_range.mp hj
      have := Finset.mem_range.mp hi
      omega
    · intro v hv
      have := Finset.mem_Icc.mp hv
      exact ⟨t + 1 - v, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)]
      push_cast
      ring
  rw [heq, eq_div_iff (analytic_half_prod_pos _).ne', mul_comm]
  unfold analyticHalfProd
  simp only [← Finset.Ico_add_one_right_eq_Icc]
  exact Finset.prod_Ico_consecutive _ (by omega) (by omega)

private theorem analytic_abs_tail (m t : ℕ) :
    |(analyticTailFactor m (t + 1) t : ℝ)| =
      if t < m then (2 : ℝ) ^ (m - t - 1) * (Nat.factorial (m - t - 1) : ℝ)
      else ((2 : ℝ) ^ (t - m + 1) * (Nat.factorial (t - m) : ℝ))⁻¹ := by
  by_cases ht : t < m
  · rw [if_pos ht, analyticTailFactor, if_pos (by omega : t + 1 ≤ m), Rat.cast_prod]
    push_cast
    rw [abs_of_nonneg]
    · rw [Finset.prod_Ico_eq_prod_range]
      have he : m - (t + 1) = m - t - 1 := by omega
      rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
      exact Finset.prod_congr rfl (fun j _ => by push_cast; ring)
    · exact Finset.prod_nonneg fun u hu => by
        have h : (t : ℝ) + 1 ≤ u := by exact_mod_cast (Finset.mem_Ico.mp hu).1
        linarith
  · have hm : m ≤ t := by omega
    rw [if_neg ht, analyticTailFactor, if_neg (by omega : ¬ t + 1 ≤ m),
      if_pos ⟨hm, Nat.lt_succ_self _⟩, Nat.Ico_succ_right_eq_insert_Ico hm,
      Finset.erase_insert (by simp), Rat.cast_mul, Rat.cast_prod, abs_mul, Finset.abs_prod]
    have hfactor (j : ℕ) (hj : j ∈ Finset.Ico m t) :
        |(((2 * ((j : ℚ) - t))⁻¹ : ℚ) : ℝ)| = (2 * ((t : ℝ) - j))⁻¹ := by
      push_cast
      rw [abs_inv, abs_of_neg]
      · congr 1; ring
      · have h : (j : ℝ) < t := by exact_mod_cast (Finset.mem_Ico.mp hj).2
        linarith
    rw [Finset.prod_congr rfl hfactor, Finset.prod_inv_distrib,
      Finset.prod_Ico_eq_prod_range]
    have hcast (j : ℕ) (hj : j ∈ Finset.range (t - m)) :
        2 * ((t : ℝ) - ((m + j : ℕ) : ℝ)) =
          2 * (((t - m - 1 - j : ℕ) : ℝ) + 1) := by
      have hj' := Finset.mem_range.mp hj
      have h1 : ((t - m - 1 - j : ℕ) : ℝ) = (t : ℝ) - m - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hm]
        norm_num
      rw [h1]
      push_cast
      ring
    rw [Finset.prod_congr rfl hcast, Finset.prod_range_reflect (fun v => 2 * ((v : ℝ) + 1)) (t - m),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hfac : (∏ j ∈ Finset.range (t - m), ((j : ℝ) + 1)) =
        (Nat.factorial (t - m) : ℝ) := by
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
      exact Finset.prod_congr rfl (fun j _ => by push_cast; ring)
    rw [hfac, pow_succ (2 : ℝ) (t - m)]
    have he : |((-1 / 2 : ℚ) : ℝ)| = (2 : ℝ)⁻¹ := by norm_num
    rw [he, mul_inv, mul_inv, mul_inv]
    ring

private noncomputable def analyticBaseFactor (d m t : ℕ) : ℝ :=
  (Nat.factorial (d + 1) : ℝ) * (analyticHalfProd (t - d - 1) / 2) *
    |(analyticTailFactor m (t + 1) t : ℝ)|

private theorem analytic_base_factor_pos (d m t : ℕ) : 0 < analyticBaseFactor d m t := by
  unfold analyticBaseFactor
  rw [analytic_abs_tail]
  split_ifs <;> exact mul_pos (mul_pos (by positivity)
    (div_pos (analytic_half_prod_pos _) (by norm_num))) (by positivity)

private theorem analytic_U_base_abs (c : Case) (n t : ℕ) (hn : 1 ≤ n)
    (ht : c.m1 * n ≤ t) :
    |(U_reg c n (t + 1) t 0 : ℝ)| =
      ((2 : ℝ) ^ (c.s * (t + 1)))⁻¹ * 3 *
      (∏ i : Fin c.s, analyticBaseFactor (c.d i * n) (c.m i * n) t) *
      (analyticHalfProd (t + 1) / analyticHalfProd (t - c.D * n))⁻¹ := by
  have hdt : c.D * n ≤ t := by
    have h : c.D ≤ c.m1 := by cases c <;> decide
    exact (Nat.mul_le_mul_right n h).trans ht
  have hd (i : Fin c.s) : c.d i * n < t := by
    have h : c.d i < c.m1 := by cases c <;> fin_cases i <;> decide
    exact (Nat.mul_lt_mul_of_pos_right h (by omega : 0 < n)).trans_le ht
  rw [analytic_U_rewrite]
  push_cast
  simp only [W_rat_cast, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_natCast]
  have hw : W_real c ((t : ℝ) + 1 - ((t : ℝ) + 1 / 2)) = 3 := by
    rw [show (t : ℝ) + 1 - ((t : ℝ) + 1 / 2) = 1 / 2 by ring]
    cases c <;> norm_num [W_real]
  rw [hw, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (c.s * (t + 1)))⁻¹),
    abs_of_pos (by norm_num : (0 : ℝ) < 3), Finset.abs_prod, Finset.abs_prod]
  have hprod :
      (∏ i : Fin c.s, |((Nat.factorial (c.d i * n + 1) : ℝ) *
        (∏ u ∈ Finset.Icc (c.d i * n + 2) (t + 1), ((u : ℝ) - ((t : ℝ) + 1 / 2))) *
        (analyticTailFactor (c.m i * n) (t + 1) t : ℝ))|) =
      ∏ i : Fin c.s, analyticBaseFactor (c.d i * n) (c.m i * n) t := by
    apply Finset.prod_congr rfl
    intro i _
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Nat.factorial (c.d i * n + 1)),
      Finset.abs_prod, analytic_abs_head_prod _ _ (hd i)]
    rfl
  rw [hprod]
  congr 1
  rw [← analytic_den_prod _ _ hdt, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j hj => by
    have hjt : (j : ℝ) ≤ t := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hdt
    rw [abs_of_pos (inv_pos.mpr (by linarith))]

private theorem analytic_U_base_abs_pos (c : Case) (n t : ℕ) (hn : 1 ≤ n)
    (ht : c.m1 * n ≤ t) : 0 < |(U_reg c n (t + 1) t 0 : ℝ)| := by
  rw [analytic_U_base_abs c n t hn ht]
  exact mul_pos (mul_pos (mul_pos (by positivity) (by norm_num))
    (Finset.prod_pos fun _ _ => analytic_base_factor_pos _ _ _)) (inv_pos.mpr (div_pos
      (analytic_half_prod_pos _) (analytic_half_prod_pos _)))

private noncomputable def analyticPhi (x : ℝ) : ℝ := ell x - x

private theorem analytic_phi_neg (x : ℝ) : analyticPhi (-x) = -analyticPhi x := by
  unfold analyticPhi ell
  rw [abs_neg]
  ring

private theorem analytic_phi_scale (a x : ℝ) (ha : 0 < a) :
    analyticPhi (a * x) = a * analyticPhi x + (a * x) * Real.log a := by
  by_cases h : x = 0
  · subst x; simp [analyticPhi, ell]
  unfold analyticPhi ell
  rw [abs_mul, abs_of_pos ha, Real.log_mul ha.ne' (abs_ne_zero.mpr h)]
  ring

private theorem analytic_fact_log (N K : ℕ) (hK : N + 2 ≤ K) :
    |Real.log (Nat.factorial N : ℝ) - analyticPhi N| ≤ 3 * Real.log K := by
  have he := analytic_log_factorial_error N
  have hpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlog : Real.log (2 : ℝ) ≤ Real.log K :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ K by omega))
  have hlog₂ := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at hlog₂
  have hlogN : Real.log (N : ℝ) ≤ Real.log K := by
    by_cases hz : N = 0
    · simp [hz]
      linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
        (by exact_mod_cast (show N ≤ K by omega))
  simp only [analyticPhi, ell, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  rw [abs_of_nonneg he.1]
  linarith [he.2]

private theorem analytic_half_log (N K : ℕ) (hK : 2 * N + 4 ≤ K) :
    |Real.log (analyticHalfProd N) - analyticPhi N| ≤ 4 * Real.log K := by
  have hfac := analytic_fact_log N K (by omega)
  have hnp : (0 : ℝ) < Nat.factorial N := by positivity
  have hdp : 0 < 2 * (N : ℝ) + 1 := by positivity
  have hh := analytic_half_prod_bounds N
  have hlo := Real.log_le_log (div_pos hnp hdp) hh.1
  have hhi := Real.log_le_log (analytic_half_prod_pos N) hh.2
  rw [Real.log_div hnp.ne' hdp.ne'] at hlo
  have hl := Real.log_le_log hdp
    (by exact_mod_cast (show 2 * N + 1 ≤ K by omega) : 2 * (N : ℝ) + 1 ≤ K)
  rw [abs_le] at hfac ⊢
  change _ ≤ Real.log (analyticHalfProd N) at hlo
  change Real.log (analyticHalfProd N) ≤ _ at hhi
  constructor <;> linarith

private theorem analytic_phi_step (N K : ℕ) (hK : N + 3 ≤ K) :
    |analyticPhi ((N + 1 : ℕ) : ℝ) - analyticPhi N| ≤ 7 * Real.log K := by
  have h1 := analytic_fact_log (N + 1) K (by omega)
  have h0 := analytic_fact_log N K (by omega)
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_log hpos (by exact_mod_cast (show N + 1 ≤ K by omega) : ((N + 1 : ℕ) : ℝ) ≤ K)
  have hlog0 := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 1 by omega) : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ))
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hpos.ne' (by positivity)] at h1
  rw [abs_le] at h1 h0 ⊢
  constructor <;> linarith

private theorem analytic_tail_log (m t K : ℕ) (hK : 2 * (m + t) + 4 ≤ K) :
    |Real.log |(analyticTailFactor m (t + 1) t : ℝ)| -
      (analyticPhi ((m : ℝ) - t) + ((m : ℝ) - t) * Real.log 2)| ≤ 11 * Real.log K := by
  have hlog2 := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
    (by exact_mod_cast (show 2 ≤ K by omega) : (2 : ℝ) ≤ K)
  have hlog2' := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  rw [analytic_abs_tail]
  by_cases ht : t < m
  · let j : ℕ := m - t - 1
    have hj : j + 1 = m - t := by dsimp [j]; omega
    have he : (m : ℝ) - t = (j : ℝ) + 1 := by
      rw [← Nat.cast_sub ht.le, ← hj, Nat.cast_add, Nat.cast_one]
    have h1 := analytic_fact_log j K (by dsimp [j]; omega)
    have hs := analytic_phi_step j K (by dsimp [j]; omega)
    rw [Nat.cast_add, Nat.cast_one] at hs
    rw [if_pos ht, he]
    change |Real.log ((2 : ℝ) ^ j * (Nat.factorial j : ℝ)) -
      (analyticPhi ((j : ℝ) + 1) + ((j : ℝ) + 1) * Real.log 2)| ≤ _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, abs_le] 
    rw [abs_le] at h1 hs
    constructor <;> linarith
  · let j : ℕ := t - m
    have hm : m ≤ t := by omega
    have he : (m : ℝ) - t = -(j : ℝ) := by dsimp [j]; rw [Nat.cast_sub hm]; ring
    have h1 := analytic_fact_log j K (by dsimp [j]; omega)
    rw [if_neg ht, he, analytic_phi_neg]
    change |Real.log (((2 : ℝ) ^ (j + 1) * (Nat.factorial j : ℝ))⁻¹) -
      (-analyticPhi j + -(j : ℝ) * Real.log 2)| ≤ _
    rw [Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one,
      abs_le]
    rw [abs_le] at h1
    constructor <;> linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega) : (1 : ℝ) ≤ K)]

private theorem analytic_factor_log (d m t K : ℕ) (hd : d < t)
    (hK : 2 * (d + m + t) + 8 ≤ K) :
    |Real.log (analyticBaseFactor d m t) -
      (analyticPhi d + analyticPhi ((t : ℝ) - d) +
        (analyticPhi ((m : ℝ) - t) + ((m : ℝ) - t) * Real.log 2))| ≤ 29 * Real.log K := by
  have hlog2 := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
    (by exact_mod_cast (show 2 ≤ K by omega) : (2 : ℝ) ≤ K)
  have hlog2' := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hlogK := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega) : (1 : ℝ) ≤ K)
  let j : ℕ := t - d - 1
  have hj : j + 1 = t - d := by dsimp [j]; omega
  have he : (t : ℝ) - d = ((j + 1 : ℕ) : ℝ) := by rw [hj, Nat.cast_sub hd.le]
  have hf := analytic_fact_log d K (by omega)
  have hhalf := analytic_half_log j K (by dsimp [j]; omega)
  have hs := analytic_phi_step j K (by dsimp [j]; omega)
  have ht := analytic_tail_log m t K (by omega)
  have hd' := Real.log_le_log (show (0 : ℝ) < ((d + 1 : ℕ) : ℝ) by positivity)
    (by exact_mod_cast (show d + 1 ≤ K by omega) : ((d + 1 : ℕ) : ℝ) ≤ K)
  have hd0 := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d + 1 by omega) : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ))
  have habs : 0 < |(analyticTailFactor m (t + 1) t : ℝ)| := by
    rw [analytic_abs_tail]; split_ifs <;> positivity
  rw [analyticBaseFactor, Real.log_mul (mul_pos (by positivity)
        (div_pos (analytic_half_prod_pos _) (by norm_num))).ne' habs.ne',
    Real.log_mul (by positivity) (div_pos (analytic_half_prod_pos _) (by norm_num)).ne',
    Real.log_div (analytic_half_prod_pos _).ne' (by norm_num), Nat.factorial_succ, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), he, abs_le]
  rw [abs_le] at hf hhalf hs ht
  change _ at hhalf
  have hh1 := hhalf.1
  have hh2 := hhalf.2
  dsimp [j] at hh1 hh2 hs he
  constructor <;> linarith [hf.1, hf.2, hh1, hh2, hs.1, hs.2, ht.1, ht.2]

private theorem analytic_psi_phi (c : Case) (n t : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Psi c ((t : ℝ) / n) =
      analyticPhi ((c.D : ℝ) * n) - (c.M : ℝ) * analyticPhi n -
      (c.s : ℝ) * t * Real.log 2 +
      (∑ i : Fin c.s, (analyticPhi ((c.d i : ℝ) * n) + analyticPhi ((t : ℝ) - (c.d i : ℝ) * n) +
        (analyticPhi ((c.m i : ℝ) * n - (t : ℝ)) + ((c.m i : ℝ) * n - (t : ℝ)) * Real.log 2))) +
      analyticPhi ((t : ℝ) - (c.D : ℝ) * n) - analyticPhi t := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set w : ℝ := (t : ℝ) / n
  have hw : (n : ℝ) * w = t := by dsimp [w]; field_simp
  have hconst (a : ℝ) : analyticPhi (a * (n : ℝ)) =
      n * analyticPhi a + (n * a) * Real.log n := by
    rw [mul_comm a, analytic_phi_scale _ _ hp]
  have hsub (a : ℝ) : analyticPhi ((t : ℝ) - a * n) =
      n * analyticPhi (w - a) + ((t : ℝ) - a * n) * Real.log n := by
    rw [← hw, mul_comm a, ← mul_sub, analytic_phi_scale _ _ hp]
  have hsub' (a : ℝ) : analyticPhi (a * n - (t : ℝ)) =
      n * analyticPhi (a - w) + (a * n - (t : ℝ)) * Real.log n := by
    rw [← hw, mul_comm a, ← mul_sub, analytic_phi_scale _ _ hp]
  have ht : analyticPhi (t : ℝ) = (n : ℝ) * analyticPhi w + (n * w) * Real.log n := by
    rw [← hw, analytic_phi_scale _ _ hp]
  have hN : analyticPhi (n : ℝ) = (n : ℝ) * (Real.log n - 1) := by
    unfold analyticPhi ell
    rw [abs_of_pos hp]
    ring
  let f (i : Fin c.s) := ell (c.d i : ℝ) - ell ((c.d i : ℝ) - w) +
    ell ((c.m i : ℝ) - w) + ((c.m i : ℝ) - w) * Real.log 2
  let g (i : Fin c.s) := analyticPhi ((c.d i : ℝ) * n) +
    analyticPhi ((t : ℝ) - (c.d i : ℝ) * n) +
    (analyticPhi ((c.m i : ℝ) * n - (t : ℝ)) + ((c.m i : ℝ) * n - (t : ℝ)) * Real.log 2)
  have hneg (x : ℝ) : ell (-x) = -ell x := by unfold ell; rw [abs_neg]; ring
  have hrev (a : ℝ) : ell (w - a) = -ell (a - w) := by rw [← neg_sub a w, hneg]
  have hg (i : Fin c.s) : g i = n * f i + analyticPhi n * (c.m i : ℝ) := by
    dsimp [g, f]
    rw [hsub', hsub, hconst, hN, ← hw]
    simp only [analyticPhi, hrev]
    ring
  have hM : (∑ i : Fin c.s, (c.m i : ℝ)) = (c.M : ℝ) := by
    cases c
    · change (∑ i : Fin 2, (Case.s2.m i : ℝ)) = 11
      rw [Fin.sum_univ_two]; norm_num [Case.m]
    · change (∑ i : Fin 3, (Case.s3.m i : ℝ)) = 42
      rw [Fin.sum_univ_three]; norm_num [Case.m]
  have hs : (∑ i, g i) = (n : ℝ) * (∑ i, f i) + (c.M : ℝ) * analyticPhi n := by
    simp_rw [hg]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM, mul_comm (analyticPhi n)]
  change (n : ℝ) * (ell (c.D : ℝ) + ell (w - (c.D : ℝ)) - ell w -
    (c.s : ℝ) * w * Real.log 2 + (∑ i, f i)) =
      analyticPhi ((c.D : ℝ) * n) - (c.M : ℝ) * analyticPhi n -
      (c.s : ℝ) * t * Real.log 2 + (∑ i, g i) +
      analyticPhi ((t : ℝ) - (c.D : ℝ) * n) - analyticPhi t
  rw [hs, hconst, hsub, ht, ← hw]
  unfold analyticPhi
  ring


/-- Blueprint `A3` (v2, Lemma 6, eq. (10)): Uniform asymptotic size of `(Dn)! |U_{t+1}(0)|`
for all `t ≥ m_1 n`. -/
theorem A3_U_base_size (c : Case) :
    ∃ C : ℝ, 0 < C ∧ ∀ n t : ℕ, 1 ≤ n → c.m1 * n ≤ t →
      |Real.log (((Nat.factorial (c.D * n) : ℝ) * |(U_reg c n (t + 1) t 0 : ℝ)|) /
          ((Nat.factorial n : ℝ) ^ c.M)) -
        (n : ℝ) * Psi c ((t : ℝ) / (n : ℝ))| ≤ C * Real.log ((n : ℝ) + (t : ℝ) + 2) := by
  refine ⟨3600, by norm_num, fun n t hn ht => ?_⟩
  let K : ℕ := 64 * (n + t + 2)
  let L : ℝ := Real.log (K : ℝ)
  have hD : c.D * n ≤ t := by
    have h : c.D ≤ c.m1 := by cases c <;> decide
    exact (Nat.mul_le_mul_right n h).trans ht
  have hd (i : Fin c.s) : c.d i * n < t := by
    have h : c.d i < c.m1 := by cases c <;> fin_cases i <;> decide
    exact (Nat.mul_lt_mul_of_pos_right h (by omega : 0 < n)).trans_le ht
  have hM : (c.M : ℝ) ≤ 42 := by cases c <;> norm_num [Case.M]
  have hs : (c.s : ℝ) ≤ 3 := by cases c <;> norm_num [Case.s]
  have hL : 0 ≤ L := Real.log_nonneg (by dsimp [K]; exact_mod_cast (show 1 ≤ 64 * (n + t + 2) by omega))
  have hlog2 : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) (by dsimp [K]; exact_mod_cast (show 2 ≤ 64 * (n + t + 2) by omega))
  have hlog3 : Real.log 3 ≤ L :=
    Real.log_le_log (by norm_num) (by dsimp [K]; exact_mod_cast (show 3 ≤ 64 * (n + t + 2) by omega))
  have hL' : L ≤ 7 * Real.log ((n : ℝ) + (t : ℝ) + 2) := by
    dsimp [L, K]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) t] :
        (2 : ℝ) ≤ (n : ℝ) + (t : ℝ) + 2)
    norm_num
    linarith
  let f : Fin c.s → ℝ := fun i => analyticBaseFactor (c.d i * n) (c.m i * n) t
  let g : Fin c.s → ℝ := fun i =>
    analyticPhi ((c.d i : ℝ) * n) + analyticPhi ((t : ℝ) - (c.d i : ℝ) * n) +
      (analyticPhi ((c.m i : ℝ) * n - (t : ℝ)) + ((c.m i : ℝ) * n - (t : ℝ)) * Real.log 2)
  have hF (i : Fin c.s) : |Real.log (f i) - g i| ≤ 29 * L := by
    have hk : 2 * (c.d i * n + c.m i * n + t) + 8 ≤ K := by
      dsimp [K]
      cases c <;> fin_cases i <;> simp [Case.d, Case.m] <;> omega
    simpa only [f, g, Nat.cast_mul] using analytic_factor_log _ _ _ _ (hd i) hk
  have hsum : |(∑ i, Real.log (f i)) - ∑ i, g i| ≤ 87 * L := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin c.s, |Real.log (f i) - g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin c.s, 29 * L := Finset.sum_le_sum fun i _ => hF i
      _ ≤ _ := by simp; nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hL]
  have hden₁ := analytic_half_log (t - c.D * n) K (by dsimp [K]; omega)
  have hden₂ := analytic_half_log (t + 1) K (by dsimp [K]; omega)
  have hdst := analytic_phi_step t K (by dsimp [K]; omega)
  have hfact₁ := analytic_fact_log (c.D * n) K (by dsimp [K]; omega)
  have hfact₂ := analytic_fact_log n K (by dsimp [K]; omega)
  have hfact₃ :
      |(c.M : ℝ) * (Real.log (Nat.factorial n : ℝ) - analyticPhi n)| ≤ 126 * L := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c.M)]
    exact (mul_le_mul_of_nonneg_left hfact₂ (by positivity)).trans
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hM) hL])
  have hlogU :
      Real.log |(U_reg c n (t + 1) t 0 : ℝ)| =
        -(c.s : ℝ) * ((t : ℝ) + 1) * Real.log 2 + Real.log 3 +
        (∑ i, Real.log (f i)) + (Real.log (analyticHalfProd (t - c.D * n)) -
          Real.log (analyticHalfProd (t + 1))) := by
    rw [analytic_U_base_abs c n t hn ht]
    have hp : 0 < ∏ i : Fin c.s, f i := Finset.prod_pos fun i _ => analytic_base_factor_pos _ _ _
    rw [Real.log_mul (mul_pos (mul_pos (by positivity) (by norm_num)) hp).ne'
      (inv_pos.mpr (div_pos (analytic_half_prod_pos _) (analytic_half_prod_pos _))).ne',
      Real.log_mul (mul_pos (by positivity) (by norm_num)).ne' hp.ne',
      Real.log_mul (by positivity) (by norm_num), Real.log_inv, Real.log_pow,
      Real.log_inv, Real.log_div (analytic_half_prod_pos _).ne' (analytic_half_prod_pos _).ne',
      Real.log_prod (fun i _ => (analytic_base_factor_pos (c.d i * n) (c.m i * n) t).ne')]
    push_cast
    ring
  rw [Real.log_div (mul_pos (by positivity) (analytic_U_base_abs_pos c n t hn ht)).ne' (by positivity),
    Real.log_mul (by positivity) (analytic_U_base_abs_pos c n t hn ht).ne', Real.log_pow,
    hlogU, analytic_psi_phi c n t hn]
  rw [Nat.cast_sub hD, Nat.cast_mul] at hden₁
  rw [Nat.cast_mul] at hfact₁
  have hlog2s : (c.s : ℝ) * Real.log 2 ≤ 3 * L :=
    (mul_le_mul_of_nonneg_left hlog2 (by positivity)).trans
      (mul_le_mul_of_nonneg_right hs hL)
  change |_ - (_ - _ - _ + (∑ i, g i) + _ - _)| ≤ _
  apply le_trans _ (show 500 * L ≤ 3600 * Real.log ((n : ℝ) + (t : ℝ) + 2) by
    have hh : 0 ≤ Real.log ((n : ℝ) + (t : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) t])
    linarith)
  rw [abs_le] at hsum hden₁ hden₂ hdst hfact₁ hfact₃ ⊢
  constructor <;> linarith [hsum.1, hsum.2, hden₁.1, hden₁.2, hden₂.1, hden₂.2, hdst.1, hdst.2,
    hfact₁.1, hfact₁.2, hfact₃.1, hfact₃.2, hlog2s, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) c.s) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

private noncomputable def analyticHalfStep (j : ℕ) : ℝ := 1 + 1 / (2 * (j : ℝ))

private noncomputable def analyticRate (c : Case) (h : ℕ) : ℝ :=
  ((4 : ℝ) ^ (c.s * h))⁻¹ *
    (∏ j ∈ Finset.range h, (analyticHalfStep (j + 1)) ^ c.s) *
    (W_real c (((h + 1 : ℕ) : ℝ) - 1 / 2) / W_real c (1 / 2))

private theorem analytic_rate_pos (c : Case) (h : ℕ) : 0 < analyticRate c h := by
  unfold analyticRate
  refine mul_pos (mul_pos (by positivity) (Finset.prod_pos fun j _ => ?_)) ?_
  · unfold analyticHalfStep
    positivity
  · exact div_pos (analytic_W_pos c (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) h])) (analytic_W_pos c (by norm_num))

private theorem analytic_telescoping_prod (h : ℕ) :
    (∏ j ∈ Finset.range h, (((j : ℝ) + 2) / ((j : ℝ) + 1))) = (h : ℝ) + 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]
    ring

private theorem analytic_rate_le (c : Case) (h : ℕ) :
    analyticRate c h ≤ 2 * (((h : ℝ) + 1) ^ (c.s + 2) * (((4 : ℝ) ^ c.s)⁻¹) ^ h) := by
  have hprod (j : ℕ) :
      analyticHalfStep (j + 1) ≤ ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
    unfold analyticHalfStep
    push_cast
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hpos]
    field_simp
    <;> nlinarith [sq_nonneg ((j : ℝ) + 1)]
  have hprod' :
      (∏ j ∈ Finset.range h, (analyticHalfStep (j + 1)) ^ c.s) ≤
        ((h : ℝ) + 1) ^ c.s := by
    rw [← analytic_telescoping_prod h, ← Finset.prod_pow]
    exact Finset.prod_le_prod₀
      (fun j _ => by unfold analyticHalfStep; positivity)
      (fun j _ => pow_le_pow_left₀ (by unfold analyticHalfStep; positivity) (hprod j) _)
  have hw : W_real c (((h + 1 : ℕ) : ℝ) - 1 / 2) / W_real c (1 / 2) ≤ 2 * ((h : ℝ) + 1) ^ 2 := by
    push_cast
    have hh : (0 : ℝ) ≤ h := by positivity
    cases c <;> norm_num [W_real] <;> nlinarith
  unfold analyticRate
  rw [pow_add, pow_mul, ← inv_pow]
  have hmul := mul_le_mul hprod' hw (by
    exact (div_pos (analytic_W_pos c (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) h])) (analytic_W_pos c (by norm_num))).le)
    (by positivity : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ c.s)
  calc
    _ = (((4 : ℝ) ^ c.s)⁻¹) ^ h *
      ((∏ j ∈ Finset.range h, (analyticHalfStep (j + 1)) ^ c.s) *
        (W_real c (((h + 1 : ℕ) : ℝ) - 1 / 2) / W_real c (1 / 2))) := by ring
    _ ≤ (((4 : ℝ) ^ c.s)⁻¹) ^ h * (((h : ℝ) + 1) ^ c.s * (2 * ((h : ℝ) + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by ring

private theorem analytic_rate_summable (c : Case) : Summable (analyticRate c) := by
  set r : ℝ := ((4 : ℝ) ^ c.s)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : ‖r‖ < 1 := by cases c <;> norm_num [r, Case.s, Real.norm_eq_abs]
  have hs := summable_pow_mul_geometric_of_norm_lt_one (c.s + 2) hr1
  have hshift := (summable_nat_add_iff 1).2 hs
  refine Summable.of_nonneg_of_le (fun h => (analytic_rate_pos c h).le) (analytic_rate_le c) ?_
  convert hshift.mul_left (2 * r⁻¹) using 1
  ext h
  push_cast
  change (2 : ℝ) * (((h : ℝ) + 1) ^ (c.s + 2) * r ^ h) =
    (2 * r⁻¹) * (((h : ℝ) + 1) ^ (c.s + 2) * r ^ (h + 1))
  rw [pow_succ]
  field_simp
  <;> simp [pow_succ]

private theorem analytic_U_rate (c : Case) (n t : ℕ) (hn : 1 ≤ n)
    (ht : c.m1 * n ≤ t) (h : ℕ) :
    (U_reg c n (t + (h + 1)) t 0 : ℝ) = (U_reg c n (t + 1) t 0 : ℝ) * analyticRate c h := by
  have he := A2_U_telescoping c n t (h + 1) hn ht (by omega)
  rw [Nat.add_sub_cancel] at he
  have hprod : (∏ j ∈ Finset.Ico 1 (h + 1), (1 + (1 : ℝ) / (2 * (j : ℝ))) ^ c.s) =
      ∏ j ∈ Finset.range h, (analyticHalfStep (j + 1)) ^ c.s := by
    clear he
    induction h with
    | zero => simp
    | succ h ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ h + 1), Finset.prod_range_succ, ih]
      rfl
  rw [hprod] at he
  rw [he]
  unfold analyticRate
  ring

private theorem analytic_abs_sum_bound {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (B : ℚ) (hf : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ s, f i| ≤ (s.card : ℚ) * B := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, B := Finset.sum_le_sum hf
    _ = _ := by simp

private theorem analytic_half_distance (u t : ℕ) :
    (1 / 2 : ℚ) ≤ |(u : ℚ) - ((t : ℚ) + 1 / 2)| := by
  by_cases h : u ≤ t
  · have hq : (u : ℚ) ≤ t := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hq : (t : ℚ) + 1 ≤ u := by exact_mod_cast (show t + 1 ≤ u by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem analytic_int_distance (u t : ℕ) (h : u ≠ t) :
    (1 : ℚ) ≤ |2 * (u : ℚ) + 1 - 2 * ((t : ℚ) + 1 / 2)| := by
  by_cases he : u < t
  · have hq : (u : ℚ) + 1 ≤ t := by exact_mod_cast (show u + 1 ≤ t by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hq : (t : ℚ) + 1 ≤ u := by exact_mod_cast (show t + 1 ≤ u by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem analytic_abs_div_le (a d B : ℚ) (hd : 0 < |d|) (ha : |a| ≤ B * |d|) :
    |a / d| ≤ B := by
  rwa [abs_div, div_le_iff₀ hd]

private theorem analytic_half_inv_bound (u t : ℕ) :
    |(-1 : ℚ) / ((u : ℚ) - ((t : ℚ) + 1 / 2))| ≤ 2 ∧
    |(1 : ℚ) / (((u : ℚ) - ((t : ℚ) + 1 / 2)) ^ 2)| ≤ 4 := by
  have hb := analytic_half_distance u t
  constructor
  · apply analytic_abs_div_le _ _ _ (by linarith)
    norm_num
    linarith
  · rw [abs_div, abs_one, abs_pow, div_le_iff₀ (pow_pos (by linarith) _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show (0 : ℚ) ≤ |(u : ℚ) - ((t : ℚ) + 1 / 2)| + 1 / 2 by positivity)]

private theorem analytic_int_inv_bound (u t : ℕ) (h : u ≠ t) :
    |(2 : ℚ) / (2 * (u : ℚ) + 1 - 2 * ((t : ℚ) + 1 / 2))| ≤ 2 ∧
    |(4 : ℚ) / ((2 * (u : ℚ) + 1 - 2 * ((t : ℚ) + 1 / 2)) ^ 2)| ≤ 4 := by
  have hb := analytic_int_distance u t h
  constructor
  · apply analytic_abs_div_le _ _ _ (by linarith)
    norm_num
    linarith
  · rw [abs_div, abs_pow, div_le_iff₀ (pow_pos (by linarith) _)]
    norm_num
    nlinarith [sq_nonneg (|(2 * (u : ℚ) + 1 - 2 * ((t : ℚ) + 1 / 2))| - 1)]

private theorem analytic_head_log_bound (d t k : ℕ) :
    |∑ u ∈ Finset.Icc d k, (-1 : ℚ) / ((u : ℚ) - ((t : ℚ) + 1 / 2))| ≤
      2 * ((k : ℚ) + 1) ∧
    |∑ u ∈ Finset.Icc d k, (1 : ℚ) / ((u : ℚ) - ((t : ℚ) + 1 / 2)) ^ 2| ≤
      4 * ((k : ℚ) + 1) := by
  have hc : ((Finset.Icc d k).card : ℚ) ≤ (k : ℚ) + 1 := by rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le (k+1) d
  exact ⟨(analytic_abs_sum_bound _ _ _ (fun u _ => (analytic_half_inv_bound u t).1)).trans
      (by linarith),
    (analytic_abs_sum_bound _ _ _ (fun u _ => (analytic_half_inv_bound u t).2)).trans
      (by linarith)⟩

private theorem analytic_den_log_bound (D t : ℕ) :
    |∑ j ∈ Finset.range (D + 1), (1 : ℚ) / (((t : ℚ) + 1 / 2) - j)| ≤
      2 * ((D : ℚ) + 1) ∧
    |∑ j ∈ Finset.range (D + 1), (1 : ℚ) / (((t : ℚ) + 1 / 2) - j) ^ 2| ≤
      4 * ((D : ℚ) + 1) := by
  have h1 (u : ℕ) : |(1 : ℚ) / (((t : ℚ) + 1 / 2) - u)| ≤ 2 := by
    rw [← neg_sub, div_neg, ← neg_div]
    exact (analytic_half_inv_bound u t).1
  have h2 (u : ℕ) : |(1 : ℚ) / (((t : ℚ) + 1 / 2) - u) ^ 2| ≤ 4 := by
    rw [← neg_sub, neg_sq]
    exact (analytic_half_inv_bound u t).2
  constructor
  · simpa [mul_comm] using analytic_abs_sum_bound (Finset.range (D + 1)) _ 2 (fun j _ => h1 j)
  · simpa [mul_comm] using analytic_abs_sum_bound (Finset.range (D + 1)) _ 4 (fun j _ => h2 j)

private theorem analytic_tail_logDeriv_bounds (m t k : ℕ) (htk : t < k) :
    |(if k ≤ m then
        ∑ u ∈ Finset.Ico k m, (-2 : ℚ) / (2 * (u : ℚ) + 1 - 2 * ((t : ℚ) + 1 / 2))
      else
        ∑ u ∈ (Finset.Ico m k).erase t, (2 : ℚ) / (2 * (u : ℚ) + 1 - 2 * ((t : ℚ) + 1 / 2)))| ≤
      2 * ((k : ℚ) + m) ∧
    |(if k ≤ m then
        ∑ u ∈ Finset.Ico k m, (4 : ℚ) / (2 * (u : ℚ) + 1 - 2 * ((t : ℚ) + 1 / 2)) ^ 2
      else
        ∑ u ∈ (Finset.Ico m k).erase t, (-4 : ℚ) / (2 * (u : ℚ) + 1 - 2 * ((t : ℚ) + 1 / 2)) ^ 2)| ≤
      4 * ((k : ℚ) + m) := by
  have h₁ : ∀ u ∈ Finset.Ico k m, u ≠ t := by
    intro u hu
    have hku := (Finset.mem_Ico.mp hu).1
    omega
  have h₂ : ∀ u ∈ (Finset.Ico m k).erase t, u ≠ t := fun _ hu => (Finset.mem_erase.mp hu).1
  have hc₁ : (Finset.Ico k m).card ≤ k + m := by rw [Nat.card_Ico]; omega
  have hc₂ : ((Finset.Ico m k).erase t).card ≤ k + m := by
    have h := Finset.card_le_card (Finset.erase_subset t (Finset.Ico m k))
    rw [Nat.card_Ico] at h
    omega
  by_cases h : k ≤ m
  · rw [if_pos h, if_pos h]
    have hc : ((Finset.Ico k m).card : ℚ) ≤ (k : ℚ) + m := by exact_mod_cast hc₁
    constructor
    · refine (analytic_abs_sum_bound _ _ 2 (fun u hu => ?_)).trans (by linarith)
      rw [neg_div, abs_neg]
      exact (analytic_int_inv_bound u t (h₁ u hu)).1
    · exact (analytic_abs_sum_bound _ _ 4 (fun u hu => (analytic_int_inv_bound u t (h₁ u hu)).2)).trans
        (by linarith)
  · rw [if_neg h, if_neg h]
    have hc : (((Finset.Ico m k).erase t).card : ℚ) ≤ (k : ℚ) + m := by exact_mod_cast hc₂
    constructor
    · exact (analytic_abs_sum_bound _ _ 2 (fun u hu => (analytic_int_inv_bound u t (h₂ u hu)).1)).trans
        (by linarith)
    · refine (analytic_abs_sum_bound _ _ 4 (fun u hu => ?_)).trans (by linarith)
      rw [neg_div, abs_neg]
      exact (analytic_int_inv_bound u t (h₂ u hu)).2

private theorem analytic_W_logDeriv_bounds (c : Case) (x Y : ℚ) (hx : 0 ≤ x)
    (hXY : x ≤ Y) (hY : 1 ≤ Y) :
    |(match c with
        | .s2 => -4 / (1 + 4 * x)
        | .s3 => -(2 + 8 * x) / (1 + 2 * x + 4 * x ^ 2))| ≤ 10 * Y ∧
    |(match c with
        | .s2 => -(16 : ℚ) / (1 + 4 * x) ^ 2
        | .s3 => (8 * (1 + 2 * x + 4 * x ^ 2) - (2 + 8 * x) ^ 2) /
          (1 + 2 * x + 4 * x ^ 2) ^ 2)| ≤ 160 * Y ^ 2 := by
  have hYn : 0 ≤ Y := by linarith
  have hy₂ : 1 ≤ Y ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hY) (show 0 ≤ Y + 1 by linarith)]
  cases c
  · simp only
    constructor
    · apply analytic_abs_div_le _ _ _ (by rw [abs_of_pos (by linarith)]; linarith)
      rw [abs_of_pos (by linarith : 0 < (1 : ℚ) + 4 * x)]
      norm_num
      nlinarith [mul_nonneg hx hYn]
    · apply analytic_abs_div_le _ _ _ (by positivity)
      rw [abs_pow, abs_of_pos (by linarith : 0 < (1 : ℚ) + 4 * x)]
      have hb : (1 : ℚ) ≤ (1 + 4 * x) ^ 2 := by nlinarith [sq_nonneg x]
      norm_num
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg Y)]
  · simp only
    set w := (1 : ℚ) + 2 * x + 4 * x ^ 2
    have hw : 1 ≤ w := by dsimp [w]; nlinarith [sq_nonneg x]
    have hwp : 0 < w := by linarith
    have hxs : 2 + 8 * x ≤ 10 * Y := by linarith
    constructor
    · apply analytic_abs_div_le _ _ _ (by positivity)
      rw [abs_of_pos hwp, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) hYn]
    · apply analytic_abs_div_le _ _ _ (by positivity)
      rw [abs_pow, abs_of_pos hwp]
      have hsq : (2 + 8 * x) ^ 2 ≤ 100 * Y ^ 2 := by
        have he := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ 2 + 8 * x) hxs 2
        nlinarith only [he]
      have hw₂ : 1 ≤ w ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) hwp.le]
      have hwl : w ≤ w ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) hwp.le]
      have hB : Y ^ 2 ≤ Y ^ 2 * w ^ 2 := by nlinarith [mul_nonneg (sq_nonneg Y) (sub_nonneg.mpr hw₂)]
      have hB' : w ^ 2 ≤ Y ^ 2 * w ^ 2 := by nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hy₂)]
      have ht := abs_sub_le (8 * w) 0 ((2 + 8 * x) ^ 2)
      simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 8 * w), abs_of_nonneg (sq_nonneg (2 + 8 * x))] at ht
      linarith

private theorem analytic_U_log_bounds (c : Case) (n k t : ℕ) (hn : 1 ≤ n) (htk : t < k) :
    |U_logDeriv1 c n k t| ≤ 200 * ((n : ℚ) + k) ∧
    |U_logDeriv2 c n k t| ≤ 600 * ((n : ℚ) + k) ^ 2 := by
  let Y : ℚ := (n : ℚ) + k
  let z : ℚ := (t : ℚ) + 1 / 2
  let x : ℚ := (k : ℚ) - z
  have hnk : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hY : 1 ≤ Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℚ) k]
  have hx : 0 ≤ x := by
    have h : (t : ℚ) + 1 ≤ k := by exact_mod_cast (show t + 1 ≤ k by omega)
    dsimp [x,z]; linarith
  have hXY : x ≤ Y := by dsimp [x,z,Y]; linarith [Nat.cast_nonneg (α := ℚ) t]
  have hw := analytic_W_logDeriv_bounds c x Y hx hXY hY
  let a₁ (i : Fin c.s) := ∑ u ∈ Finset.Icc (c.d i * n + 2) k, (-1 : ℚ) / ((u : ℚ) - z)
  let a₂ (i : Fin c.s) := ∑ u ∈ Finset.Icc (c.d i * n + 2) k, (1 : ℚ) / ((u : ℚ) - z) ^ 2
  let b₁ (i : Fin c.s) :=
    if k ≤ c.m i*n then
      ∑ u ∈ Finset.Ico k (c.m i*n), (-2 : ℚ) / (2 * (u : ℚ) + 1 - 2*z)
    else
      ∑ u ∈ (Finset.Ico (c.m i*n) k).erase t, (2 : ℚ) / (2 * (u : ℚ) + 1 - 2*z)
  let b₂ (i : Fin c.s) :=
    if k ≤ c.m i*n then
      ∑ u ∈ Finset.Ico k (c.m i*n), (4 : ℚ) / (2 * (u : ℚ) + 1 - 2*z)^2
    else
      ∑ u ∈ (Finset.Ico (c.m i*n) k).erase t, (-4 : ℚ) / (2 * (u : ℚ) + 1 - 2*z)^2
  have hsum₁ : |∑ i : Fin c.s, (a₁ i + b₁ i)| ≤ 102 * Y := by
    have hs (i : Fin c.s) : |a₁ i + b₁ i| ≤ 34 * Y := by
      have ha : |a₁ i| ≤ 2 * ((k : ℚ) + 1) := (analytic_head_log_bound _ _ _).1
      have hb : |b₁ i| ≤ 2 * ((k : ℚ) + ((c.m i*n : ℕ) : ℚ)) :=
        (analytic_tail_logDeriv_bounds _ _ _ htk).1
      have hm : (c.m i : ℚ) ≤ 15 := by cases c <;> fin_cases i <;> norm_num [Case.m]
      have hmul := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℚ) n)
      push_cast at hb
      exact (abs_add_le _ _).trans (by dsimp [Y]; linarith)
    refine (analytic_abs_sum_bound Finset.univ _ _ (fun i _ => hs i)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have hc : (c.s : ℚ) ≤ 3 := by cases c <;> norm_num [Case.s]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ Y by linarith)]
  have hsum₂ : |∑ i : Fin c.s, (a₂ i + b₂ i)| ≤ 204 * Y := by
    have hs (i : Fin c.s) : |a₂ i + b₂ i| ≤ 68 * Y := by
      have ha : |a₂ i| ≤ 4 * ((k : ℚ) + 1) := (analytic_head_log_bound _ _ _).2
      have hb : |b₂ i| ≤ 4 * ((k : ℚ) + ((c.m i*n : ℕ) : ℚ)) :=
        (analytic_tail_logDeriv_bounds _ _ _ htk).2
      have hm : (c.m i : ℚ) ≤ 15 := by cases c <;> fin_cases i <;> norm_num [Case.m]
      have hmul := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℚ) n)
      push_cast at hb
      exact (abs_add_le _ _).trans (by dsimp [Y]; linarith)
    refine (analytic_abs_sum_bound Finset.univ _ _ (fun i _ => hs i)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have hc : (c.s : ℚ) ≤ 3 := by cases c <;> norm_num [Case.s]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ Y by linarith)]
  have hD : (c.D : ℚ) ≤ 12 := by cases c <;> norm_num [Case.D]
  have hmul := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℚ) n)
  obtain ⟨hd₁, hd₂⟩ := analytic_den_log_bound (c.D*n) t
  push_cast at hd₁ hd₂
  constructor
  · change |(match c with | .s2 => _ | .s3 => _) + (∑ i, (a₁ i + b₁ i)) -
      (∑ j ∈ Finset.range (c.D*n+1), (1 : ℚ) / (z - j))| ≤ 200 * Y
    have ha := abs_sub_le
      ((match c with | .s2 => -4/(1+4*x) | .s3 => -(2+8*x)/(1+2*x+4*x^2)) +
        (∑ i : Fin c.s, (a₁ i + b₁ i))) 0
      (∑ j ∈ Finset.range (c.D*n+1), (1 : ℚ) / (z - j))
    simp only [sub_zero, zero_sub, abs_neg] at ha
    refine ha.trans ?_
    have he := abs_add_le
      (match c with | .s2 => -4/(1+4*x) | .s3 => -(2+8*x)/(1+2*x+4*x^2))
      (∑ i, (a₁ i + b₁ i))
    dsimp [Y] at hw hsum₁ ⊢
    linarith [hw.1]
  · change |(match c with | .s2 => _ | .s3 => _) - (∑ i, (a₂ i + b₂ i)) +
      (∑ j ∈ Finset.range (c.D*n+1), (1 : ℚ) / (z - j)^2)| ≤ 600 * Y^2
    refine (abs_add_le _ _).trans ?_
    have he := abs_sub_le
      (match c with | .s2 => -(16 : ℚ)/(1+4*x)^2
                    | .s3 => (8*(1+2*x+4*x^2)-(2+8*x)^2)/(1+2*x+4*x^2)^2)
      0 (∑ i, (a₂ i + b₂ i))
    simp only [sub_zero, zero_sub, abs_neg] at he
    have hY2 : Y ≤ Y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hY) (show 0 ≤ Y by linarith)]
    dsimp [Y] at hw hsum₂ hY2 ⊢
    linarith [hw.2]

private theorem analytic_R_relative (c : Case) (n k t : ℕ) (hn : 1 ≤ n) (ht : t < k) :
    |(R_rat c n k t : ℝ)| ≤
      (Nat.factorial (c.D*n) : ℝ) * |(U_reg c n k t 0 : ℝ)| *
        (50000 * ((n : ℝ) + k)^2) := by
  have h := analytic_U_log_bounds c n k t hn ht
  have h₁ : |(U_logDeriv1 c n k t : ℝ)| ≤ 200 * ((n : ℝ) + k) := by exact_mod_cast h.1
  have h₂ : |(U_logDeriv2 c n k t : ℝ)| ≤ 600 * ((n : ℝ) + k)^2 := by exact_mod_cast h.2
  have hp : (1 : ℝ) ≤ (n : ℝ) + k := by
    linarith [(show (1 : ℝ) ≤ n by exact_mod_cast hn),Nat.cast_nonneg (α := ℝ) k]
  have hl : (n : ℝ) + k ≤ ((n : ℝ) + k)^2 :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ (n : ℝ) + k by positivity)]
  have hs : |(U_logDeriv1 c n k t : ℝ)| ^ 2 ≤ 40000 * ((n : ℝ) + k)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    nlinarith only [hh]
  have hZ : (0 : ℝ) ≤ (Nat.factorial (c.D*n) : ℝ) * |(U_reg c n k t 0 : ℝ)| :=
    mul_nonneg (by positivity) (abs_nonneg _)
  unfold R_rat
  push_cast
  rw [abs_mul, abs_mul]
  norm_num only [abs_neg, abs_one, one_mul, abs_of_nonneg (show (0 : ℝ) ≤ Nat.factorial (c.D*n) by positivity)]
  split
  · calc
      _ = _ * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hZ
  · rw [Rat.cast_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁.trans (by linarith)) hZ
  · rw [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, abs_div, abs_mul, Rat.cast_ofNat,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hZ
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hb := abs_add_le ((U_logDeriv1 c n k t : ℝ)^2) (U_logDeriv2 c n k t : ℝ)
    rw [abs_pow] at hb
    linarith
  · simp [show (0 : ℝ) ≤ (Nat.factorial (c.D*n) : ℝ) * |(U_reg c n k t 0 : ℝ)| *
        (50000 * ((n : ℝ) + k)^2) by positivity]


/-- Blueprint `A4` (v2, Lemma 6(a)): Uniform upper bound on `|R(t + h, t)| / (n!)^M`,
proved via local logarithmic-derivative coefficients (no complex Cauchy integral). -/
theorem A4_residue_upper_bound (c : Case) :
    ∃ C : ℝ, 0 < C ∧ ∀ n t h : ℕ, 1 ≤ n → c.m1 * n ≤ t → 1 ≤ h →
      |(R_rat c n (t + h) t : ℝ)| / ((Nat.factorial n : ℝ) ^ c.M) ≤
        Real.exp ((n : ℝ) * Psi c ((t : ℝ) / (n : ℝ))) *
          ((4 : ℝ) ^ (c.s * (h - 1)))⁻¹ * ((n : ℝ) + (t : ℝ) + (h : ℝ)) ^ C := by
  obtain ⟨C, hC, hbase⟩ := A3_U_base_size c
  refine ⟨2 * C + 25, by linarith, fun n t h hn ht hh => ?_⟩
  let Y : ℝ := (n : ℝ) + t + h
  let X : ℝ := (n : ℝ) + t + 2
  let Z : ℝ := (Nat.factorial n : ℝ) ^ c.M
  let F : ℝ := (Nat.factorial (c.D*n) : ℝ)
  let r : ℝ := ((4 : ℝ) ^ (c.s * (h - 1)))⁻¹
  let E : ℝ := Real.exp ((n : ℝ) * Psi c ((t : ℝ) / n))
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hY : 2 ≤ Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hY0 : 0 < Y := by linarith
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hu := analytic_U_base_abs_pos c n t hn ht
  have hb0 := (abs_le.mp (hbase n t hn ht)).2
  have hb : F * |(U_reg c n (t + 1) t 0 : ℝ)| / Z ≤ E * X^C := by
    have h := add_le_add_right hb0 ((n : ℝ) * Psi c ((t : ℝ)/n))
    rw [add_sub_cancel] at h
    have he := (Real.log_le_iff_le_exp (div_pos (mul_pos hF hu) hZ)).mp h
    rw [Real.exp_add, mul_comm C (Real.log ((n : ℝ)+t+2))] at he
    change _ ≤ E * Real.exp (Real.log X * C) at he
    simpa only [Real.rpow_def_of_pos hX] using he
  have hXy : X ≤ Y^2 := by
    have h1 : X ≤ Y + 1 := by dsimp [X,Y]; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hY) (show 0 ≤ Y + 1 by positivity)]
  have hb' : F * |(U_reg c n (t + 1) t 0 : ℝ)| / Z ≤ E * Y^(2*C) := by
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have he := Real.rpow_le_rpow hX.le hXy hC.le
    rwa [← Real.rpow_natCast Y, ← Real.rpow_mul hY0.le, Nat.cast_ofNat] at he
  have hs : c.s + 2 ≤ 5 := by cases c <;> decide
  have heₕ : h - 1 + 1 = h := by omega
  have hr := analytic_rate_le c (h - 1)
  have hecast : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast heₕ
  rw [inv_pow, ← pow_mul, hecast] at hr
  have hrate : analyticRate c (h - 1) ≤ 2 * (Y^5 * r) := by
    refine hr.trans ?_
    have hyh : (h : ℝ) ≤ Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hr0 : (0 : ℝ) ≤ r := by dsimp [r]; positivity
    have hp : (h : ℝ) ^ (c.s + 2) ≤ Y^5 := by
      refine (pow_le_pow_left₀ (by positivity) hyh _).trans ?_
      exact pow_le_pow_right₀ (by linarith) hs
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hr0)
      (by norm_num)
  have hU : (U_reg c n (t + h) t 0 : ℝ) =
      (U_reg c n (t + 1) t 0 : ℝ) * analyticRate c (h-1) := by
    simpa only [heₕ] using analytic_U_rate c n t hn ht (h-1)
  have hrel := analytic_R_relative c n (t+h) t hn (by omega)
  push_cast at hrel
  rw [← add_assoc] at hrel
  rw [hU, abs_mul, abs_of_pos (analytic_rate_pos _ _)] at hrel
  have hpoly : (100000 : ℝ) * Y^7 ≤ Y^25 := by
    have he : (100000 : ℝ) ≤ Y ^ 18 :=
      (by norm_num : (100000 : ℝ) ≤ 2^18).trans (pow_le_pow_left₀ (by norm_num) hY _)
    have h := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Y^7)
    rwa [← pow_add, show 18 + 7 = (25 : ℕ) by decide] at h
  change |(R_rat c n (t+h) t : ℝ)| / Z ≤ E * r * Y ^ (2*C+25)
  calc
    _ ≤ (F * (|(U_reg c n (t+1) t 0 : ℝ)| * analyticRate c (h-1)) * (50000 * Y^2)) / Z :=
      div_le_div_of_nonneg_right hrel hZ.le
    _ = (F * |(U_reg c n (t+1) t 0 : ℝ)| / Z) * analyticRate c (h-1) * (50000 * Y^2) := by ring
    _ ≤ (E * Y^(2*C)) * (2 * (Y^5 * r)) * (50000 * Y^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hb' hrate (analytic_rate_pos _ _).le
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hY0.le _))
    _ = E * r * Y^(2*C) * (100000 * Y^7) := by
      rw [show 7 = (5 : ℕ) + 2 by decide, pow_add]
      ring
    _ ≤ E * r * Y^(2*C) * Y^25 := by gcongr
    _ = _ := by rw [← Real.rpow_natCast Y, Real.rpow_add hY0]; ring

private theorem analytic_H_pos (c : Case) : 0 < H_const c := by
  change 0 < ∑' h, analyticRate c h
  exact (analytic_rate_summable c).tsum_pos (fun h => (analytic_rate_pos c h).le) 0 (analytic_rate_pos c 0)

private theorem analytic_poleOrder_one (c : Case) (n t : ℕ) (hn : 1 ≤ n)
    (ht : c.m1 * n ≤ t) (ht' : t < c.m2 * n) : poleOrder c n t = 1 := by
  have hfilter : Finset.univ.filter (fun i : Fin c.s => c.m i * n ≤ t) = {⟨0, by cases c <;> decide⟩} := by
    ext i
    cases c <;> fin_cases i <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] <;>
      norm_num [Case.m, Case.m1, Case.m2, Fin.ext_iff] at ht ht' ⊢ <;> omega
  unfold poleOrder
  rw [hfilter, Finset.card_singleton]

private theorem analytic_simple_tail (c : Case) (n t : ℕ) (hn : 1 ≤ n)
    (ht : c.m1 * n ≤ t) (ht' : t < c.m2 * n) (h : ℕ) :
    (R_rat c n (t + (h + 1)) t : ℝ) = analyticRate c h * (R_rat c n (t + 1) t : ℝ) := by
  have hp := analytic_poleOrder_one c n t hn ht ht'
  have he := analytic_U_rate c n t hn ht h
  simp only [R_rat, hp, Rat.cast_mul, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
  rw [he]
  unfold analyticRate
  ring

private theorem analytic_signed_prod (s : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ u ∈ s, f u < 0) : 0 < (-1 : ℚ) ^ s.card * ∏ u ∈ s, f u := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_pos fun u hu => by linarith [hf u hu]

private theorem analytic_head_sign (L t : ℕ) (hL : L ≤ t + 1) :
    0 < (-1 : ℚ) ^ (t + 1 - L) *
      ∏ u ∈ Finset.Icc L (t + 1), ((u : ℚ) - ((t : ℚ) + 1 / 2)) := by
  rw [Finset.prod_Icc_succ_top hL]
  have hprod := analytic_signed_prod (Finset.Icc L t)
    (fun u => (u : ℚ) - ((t : ℚ) + 1 / 2)) (by
      intro u hu
      have h : (u : ℚ) ≤ t := by exact_mod_cast (Finset.mem_Icc.mp hu).2
      linarith)
  rw [Nat.card_Icc] at hprod
  rw [← mul_assoc]
  exact mul_pos hprod (by push_cast; linarith)

private def analyticTailExponent (m t : ℕ) : ℕ := if m ≤ t then t - m + 1 else 0

private theorem analytic_tail_sign (m t : ℕ) :
    0 < (-1 : ℚ) ^ analyticTailExponent m t * analyticTailFactor m (t + 1) t := by
  by_cases hm : m ≤ t
  · rw [analyticTailExponent, if_pos hm, analyticTailFactor, if_neg (by omega : ¬ t + 1 ≤ m),
      if_pos ⟨hm, Nat.lt_succ_self t⟩, Nat.Ico_succ_right_eq_insert_Ico hm]
    have hnot : t ∉ Finset.Ico m t := by simp
    rw [Finset.erase_insert hnot, pow_succ]
    have hprod := analytic_signed_prod (Finset.Ico m t)
      (fun u => (2 * ((u : ℚ) - t))⁻¹) (by
        intro u hu
        have h : (u : ℚ) < t := by exact_mod_cast (Finset.mem_Ico.mp hu).2
        exact inv_lt_zero'.mpr (by linarith))
    rw [Nat.card_Ico] at hprod
    convert mul_pos hprod (show (0 : ℚ) < 1 / 2 by norm_num) using 1 <;> ring
  · rw [analyticTailExponent, if_neg hm, pow_zero, one_mul, analyticTailFactor, if_pos (by omega : t + 1 ≤ m)]
    exact Finset.prod_pos fun u hu => by
      have h : (t : ℚ) + 1 ≤ u := by exact_mod_cast (Finset.mem_Ico.mp hu).1
      linarith

private def analyticSignExponent (c : Case) (n t : ℕ) : ℕ :=
  ∑ i : Fin c.s, ((t + 1 - (c.d i * n + 2)) + analyticTailExponent (c.m i * n) t)

private theorem analytic_U_base_sign (c : Case) (n t : ℕ) (hn : 1 ≤ n)
    (ht : c.m1 * n ≤ t) :
    0 < (-1 : ℚ) ^ analyticSignExponent c n t * U_reg c n (t + 1) t 0 := by
  have hdt : c.D * n ≤ t := by
    have h : c.D ≤ c.m1 := by cases c <;> decide
    exact (Nat.mul_le_mul_right n h).trans ht
  have hd (i : Fin c.s) : c.d i * n + 2 ≤ t + 1 := by
    have h : c.d i < c.m1 := by cases c <;> fin_cases i <;> decide
    have h' := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < n)
    omega
  let z : ℚ := (t : ℚ) + 1 / 2
  have hw : 0 < W_rat c (((t + 1 : ℕ) : ℚ) - z) := by
    have he : (((t + 1 : ℕ) : ℚ) - z) = 1 / 2 := by dsimp [z]; push_cast; ring
    rw [he]
    cases c <;> norm_num [W_rat]
  have hden : 0 < ∏ j ∈ Finset.range (c.D * n + 1), (z - (j : ℚ))⁻¹ := by
    apply Finset.prod_pos
    intro j hj
    have hjt : j ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hdt
    have hjq : (j : ℚ) ≤ t := by exact_mod_cast hjt
    exact inv_pos.mpr (by dsimp [z]; linarith)
  rw [analytic_U_rewrite, analyticSignExponent, ← Finset.prod_pow_eq_pow_sum]
  change 0 < _ * (_ * _ * _ * (∏ j ∈ Finset.range (c.D * n + 1), (z - (j : ℚ))⁻¹))
  rw [show ∀ a b d e f : ℚ, a * (b * d * e * f) = b * d * (a * e) * f by intros; ring,
    ← Finset.prod_mul_distrib]
  refine mul_pos (mul_pos (mul_pos (by positivity) hw) (Finset.prod_pos fun i _ => ?_)) hden
  rw [pow_add]
  have hh := analytic_head_sign (c.d i * n + 2) t (hd i)
  have hh' := analytic_tail_sign (c.m i * n) t
  convert mul_pos (mul_pos (show (0 : ℚ) < Nat.factorial (c.d i * n + 1) by positivity) hh) hh'
    using 1 <;> ring

private theorem analytic_R_base_sign (c : Case) (n t : ℕ) (hn : 1 ≤ n)
    (ht : c.m1 * n ≤ t) (ht' : t < c.m2 * n) :
    (match c with
      | .s2 => 0 < ((-1 : ℝ) ^ t) * (R_rat .s2 n (t + 1) t : ℝ)
      | .s3 => 0 < ((-1 : ℝ) ^ (n + 1)) * (R_rat .s3 n (t + 1) t : ℝ)) := by
  have hp := analytic_poleOrder_one c n t hn ht ht'
  have hu := analytic_U_base_sign c n t hn ht
  have hR (l : ℕ) (hl : (l + 1) % 2 = analyticSignExponent c n t % 2) :
      0 < (-1 : ℝ) ^ l * (R_rat c n (t + 1) t : ℝ) := by
    have he : (-1 : ℚ) ^ (l + 1) = (-1) ^ analyticSignExponent c n t := by
      rw [neg_one_pow_eq_pow_mod_two (R := ℚ) (l + 1),
        neg_one_pow_eq_pow_mod_two (R := ℚ) (analyticSignExponent c n t), hl]
    have he' : 0 < (-1 : ℚ) ^ l * R_rat c n (t + 1) t := by
      simp only [R_rat, hp]
      rw [show ∀ a b d : ℚ, a * (-1 * b * d) = (a * (-1) * d) * b by intros; ring,
        ← pow_succ, he]
      exact mul_pos hu (by positivity)
    exact_mod_cast he'
  cases c
  · apply hR t
    change (t + 1) % 2 = (∑ i : Fin 2, ((t + 1 - (Case.s2.d i * n + 2)) +
      analyticTailExponent (Case.s2.m i * n) t)) % 2
    rw [Fin.sum_univ_two]
    norm_num [Case.d, Case.m, Case.m1, Case.m2] at ht ht' ⊢
    simp only [analyticTailExponent, if_pos ht, if_neg (Nat.not_le.mpr ht')]
    omega
  · apply hR (n + 1)
    change (n + 1 + 1) % 2 = (∑ i : Fin 3, ((t + 1 - (Case.s3.d i * n + 2)) +
      analyticTailExponent (Case.s3.m i * n) t)) % 2
    rw [Fin.sum_univ_three]
    norm_num [Case.d, Case.m, Case.m1, Case.m2] at ht ht' ⊢
    simp only [analyticTailExponent, if_pos ht, if_neg (Nat.not_le.mpr ht'),
      if_neg (by omega : ¬ 15 * n ≤ t)]
    omega


/-- Blueprint `A5` (v2, Lemma 6(b), eq. (8)): Simple-pole telescoping sum
`∑_{h ≥ 1} R(t + h, t) = H_s R(t + 1, t)` with `H_s > 0`, and explicit sign formula
for `m_1 n ≤ t < m_2 n`. -/
theorem A5_simple_pole_sum_and_sign (c : Case) :
    0 < H_const c ∧
    ∀ n t : ℕ, 1 ≤ n → c.m1 * n ≤ t → t < c.m2 * n →
      Summable (fun h : ℕ => (R_rat c n (t + (h + 1)) t : ℝ)) ∧
      (∑' h : ℕ, (R_rat c n (t + (h + 1)) t : ℝ)) =
        H_const c * (R_rat c n (t + 1) t : ℝ) ∧
      (match c with
        | .s2 => 0 < ((-1 : ℝ) ^ t) * (R_rat .s2 n (t + 1) t : ℝ)
        | .s3 => 0 < ((-1 : ℝ) ^ (n + 1)) * (R_rat .s3 n (t + 1) t : ℝ)) := by
  refine ⟨analytic_H_pos c, fun n t hn ht ht' => ?_⟩
  have he := analytic_simple_tail c n t hn ht ht'
  have hs := (analytic_rate_summable c).mul_right (R_rat c n (t + 1) t : ℝ)
  refine ⟨hs.congr (fun h => (he h).symm), ?_, ?_⟩
  · rw [tsum_congr he, tsum_mul_right]
    rfl
  · cases c <;> exact analytic_R_base_sign _ n t hn ht ht'

open Filter in
private theorem analytic_tail_line (c : Case) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, (c.ms : ℝ) + 1 ≤ w →
      Psi c w ≤ Psi c ((c.ms : ℝ) + 1) - δ * (w - ((c.ms : ℝ) + 1)) := by
  obtain ⟨hd, δ, hδ, hnegative⟩ := N3_Psi_deriv_and_tail_decrease c
  let b : ℝ := (c.ms : ℝ) + 1
  have hdiff (x : ℝ) (hx : b < x) :
      HasDerivAt (fun u => Psi c u + δ * u)
        (Real.log (rho c x / (4 : ℝ) ^ c.s) + δ) x := by
    have hm : (c.m1 : ℝ) < b := by cases c <;> norm_num [b, Case.m1, Case.ms]
    have hne (i : Fin c.s) : x ≠ (c.m i : ℝ) := by
      have hi : (c.m i : ℝ) < b := by cases c <;> fin_cases i <;> norm_num [b, Case.m, Case.ms]
      linarith
    exact (hd x (hm.trans hx) hne).add (by simpa using (hasDerivAt_id x).const_mul δ)
  have hanti : AntitoneOn (fun u => Psi c u + δ * u) (Set.Ici b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact ((continuous_Psi c).add (continuous_const.mul continuous_id)).continuousOn
    · intro x hx; rw [interior_Ici] at hx
      exact (hdiff x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx
      rw [(hdiff x hx).deriv]
      linarith [hnegative x hx.le]
  exact ⟨δ, hδ, fun w hw => by
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
    linarith⟩

private def analyticTriangle : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun x := (x.2.val, x.1 - x.2.val)
  invFun x := ⟨x.1 + x.2, ⟨x.1, by omega⟩⟩
  left_inv := by
    rintro ⟨k, j, hj⟩
    have he : j + (k - j) = k := by omega
    exact Sigma.ext he ((Fin.heq_ext_iff (congrArg (· + 1) he)).mpr rfl)
  right_inv := by rintro ⟨i, j⟩; simp

private theorem analytic_exchange (f : ℕ × ℕ → ℝ) (hs : Summable fun p => |f p|) :
    (∑' k : ℕ, ∑ j : Fin (k + 1), f (j.val, k - j.val)) =
      ∑' t : ℕ, ∑' h : ℕ, f (t, h) := by
  have hf : Summable f := hs.of_norm_bounded (fun p => by rw [Real.norm_eq_abs])
  have ht : Summable (f ∘ analyticTriangle) := analyticTriangle.summable_iff.mpr hf
  calc
    _ = ∑' p, (f ∘ analyticTriangle) p := by
      rw [ht.tsum_sigma]
      simp [analyticTriangle, Function.comp_def, tsum_fintype]
    _ = ∑' p, f p := analyticTriangle.tsum_eq f
    _ = _ := hf.tsum_prod

private theorem analytic_B_series (c : Case) (n : ℕ) (hn : 1 ≤ n)
    (hs : Summable fun p : ℕ × ℕ => |(R_rat c n (c.m1 * n + p.1 + (p.2 + 1)) (c.m1 * n + p.1) : ℝ)|) :
    (gcdCoeff c n : ℝ) * L_val c n =
      ∑' t : ℕ, ∑' h : ℕ, (R_rat c n (c.m1 * n + t + (h + 1)) (c.m1 * n + t) : ℝ) := by
  have hB3 := B3_gcd_and_series c n hn
  have hm := (B1_param_identities c n hn).2.1
  let f : ℕ → ℝ := fun k => (cCoeff c n (c.D * n + 1 + k) : ℝ)
  have hs' : Summable f := hB3.2.2.2.1
  have hz : (∑ k ∈ Finset.range n, f k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    dsimp [f]
    rw [B4_pade_vanishing c _ _ hn (by omega) (by rw [hm, Nat.add_mul]; omega), Rat.cast_zero]
  have hshift := hs'.sum_add_tsum_nat_add n
  rw [hz, zero_add] at hshift
  rw [hB3.2.2.2.2]
  change (gcdCoeff c n : ℝ) * ∑' k, f k = _
  rw [← hshift, ← tsum_mul_left, ← analytic_exchange _ hs]
  apply tsum_congr
  intro k
  have he : c.D * n + 1 + (k + n) = c.m1 * n + (k + 1) := by rw [hm, Nat.add_mul]; omega
  dsimp [f]
  rw [he]
  have h := B5_algebraic_residue_sum c n (c.m1 * n + (k + 1)) hn (by omega)
  have hR := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at hR
  rw [hR, Finset.sum_Ico_eq_sum_range, show c.m1*n+(k+1)-c.m1*n=k+1 by omega,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  have hj := j.isLt
  omega

private theorem analytic_shifted_geo (p : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ p * r ^ j) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one p
    (by rwa [Real.norm_eq_abs, abs_of_pos hr] : ‖r‖ < 1)
  have h' := (summable_nat_add_iff 1).2 h
  convert h'.mul_left r⁻¹ using 1
  ext j
  push_cast
  rw [pow_succ]
  field_simp
  <;> simp [pow_succ]

private noncomputable def analyticNormResidue (c : Case) (n t h : ℕ) : ℝ :=
  |(R_rat c n (t + (h + 1)) t : ℝ)| / ((Nat.factorial n : ℝ) ^ c.M)

private theorem analytic_bound_shifted (c : Case) :
    ∃ P : ℕ, ∀ n T : ℕ, 1 ≤ n → c.m1 * n ≤ T → T ≤ c.m2 * n →
      ∀ U : ℝ, (∀ w : ℝ, (T : ℝ) / n ≤ w → Psi c w ≤ U) →
      (∀ t : ℕ, Summable (fun h : ℕ => analyticNormResidue c n (T + t) h)) ∧
      Summable (fun t : ℕ => ∑' h : ℕ, analyticNormResidue c n (T + t) h) ∧
      (∑' t : ℕ, ∑' h : ℕ, analyticNormResidue c n (T + t) h) ≤
        ((n : ℝ) + 2) ^ P * Real.exp ((n : ℝ) * U) := by
  obtain ⟨C, hC, hR⟩ := A4_residue_upper_bound c
  obtain ⟨δ, hδ, hline⟩ := analytic_tail_line c
  obtain ⟨p, hp⟩ := exists_nat_ge C
  let r : ℝ := ((4 : ℝ) ^ c.s)⁻¹
  let q : ℝ := Real.exp (-δ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := by cases c <;> norm_num [r, Case.s]
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let f : ℕ → ℝ := fun u => ((u : ℝ) + 1) ^ p * q ^ u
  let g : ℕ → ℝ := fun h => ((h : ℝ) + 1) ^ p * r ^ h
  have hf : Summable f := analytic_shifted_geo p q hq hq'
  have hg : Summable g := analytic_shifted_geo p r hr hr'
  have hf0 u : 0 ≤ f u := by dsimp [f]; positivity
  have hg0 h : 0 ≤ g h := by dsimp [g]; positivity
  let b : ℕ := c.ms + 1
  let W : ℝ := (b : ℝ) + (c.m2 : ℝ) + 2
  let S : ℝ := W ^ p * ((b : ℝ) + ∑' u, f u) * (∑' h, g h)
  obtain ⟨e, he⟩ := exists_nat_gt S
  have he' : S ≤ (2 : ℝ) ^ e := by
    have hpow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ, pow_succ]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
    exact (le_of_lt he).trans (hpow e)
  refine ⟨p + 1 + e, fun n T hn hTm hmT U hU => ?_⟩
  let N : ℕ := b * n
  let F : ℕ → ℝ := fun t => f (t - N)
  have hF0 t : 0 ≤ F t := hf0 _
  have hF : Summable F := by
    apply (summable_nat_add_iff N).1
    simpa [F] using hf
  have hFsum : (∑' t, F t) = (N : ℝ) + ∑' u, f u := by
    have h := hF.sum_add_tsum_nat_add N
    have hpref : (∑ t ∈ Finset.range N, F t) = N := by
      calc
        _ = ∑ _ ∈ Finset.range N, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro t ht
          change f (t - N) = 1
          rw [Nat.sub_eq_zero_of_le (Finset.mem_range.mp ht).le]
          simp [f]
        _ = _ := by simp
    rw [hpref] at h
    simpa [F] using h.symm
  let E := ((n : ℝ) + 2) ^ p * W ^ p * Real.exp ((n : ℝ) * U)
  have hE : 0 ≤ E := by dsimp [E, W]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb : (b : ℝ) = (c.ms : ℝ) + 1 := by simp [b]
  have hbT : T ≤ N := by
    have h : c.m2 ≤ b := by cases c <;> decide
    exact hmT.trans (Nat.mul_le_mul_right n h)
  have hmajor (t h : ℕ) : analyticNormResidue c n (T + t) h ≤ E * F t * g h := by
    let u := t - N
    have hTt : (T : ℝ) / n ≤ ((T + t : ℕ) : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ hnR.le
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hexp : Real.exp ((n : ℝ) * Psi c (((T + t : ℕ) : ℝ) / n)) ≤
        Real.exp ((n : ℝ) * U) * q ^ u := by
      by_cases ht : t ≤ N
      · rw [show u = 0 by exact Nat.sub_eq_zero_of_le ht, pow_zero, mul_one]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hU _ hTt) hnR.le)
      · have hcut : (T : ℝ) / n ≤ (b : ℝ) := by
          rw [div_le_iff₀ hnR]
          exact_mod_cast hbT
        have hut : (u : ℝ) = (t : ℝ) - (b : ℝ) * n := by
          dsimp [u, N]
          rw [Nat.cast_sub (by omega), Nat.cast_mul]
        have hb' : (b : ℝ) ≤ ((T + t : ℕ) : ℝ) / n := by
          rw [le_div_iff₀ hnR]
          exact_mod_cast (show b*n ≤ T+t by dsimp [N] at ht; omega)
        have hl := hline (((T + t : ℕ) : ℝ) / n) (by rwa [← hb])
        rw [← hb] at hl
        have he : (n : ℝ) * ((((T + t : ℕ) : ℝ) / n) - (b : ℝ)) =
            ((T + t : ℕ) : ℝ) - (b : ℝ) * n := by
          field_simp
          <;> ring
        have hle := mul_le_mul_of_nonneg_left hl hnR.le
        rw [mul_sub, mul_left_comm (n : ℝ) δ, he] at hle
        dsimp [q]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr (hle.trans ?_)
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left (hU _ hcut) hnR.le,
          mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) T)]
    have hT_R : (T : ℝ) ≤ (c.m2 : ℝ) * n := by exact_mod_cast hmT
    have ht_R : (t : ℝ) ≤ (b : ℝ) * n + (u : ℝ) := by
      have ht' : t ≤ b*n+u := by dsimp [u, N]; omega
      exact_mod_cast ht'
    have hscale : (n : ℝ) + ((T + t : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) ≤
        ((n : ℝ) + 2) * W * ((u : ℝ) + 1) * ((h : ℝ) + 1) := by
      have hbase : (n : ℝ) + ((T + t : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) ≤
          ((n : ℝ) + 2) * W + u + h := by
        dsimp [W]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) c.m2]
      refine hbase.trans ?_
      have hW : (1 : ℝ) ≤ ((n : ℝ) + 2) * W := by
        apply one_le_mul_of_one_le_of_one_le
        · linarith
        · dsimp [W]; linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) c.m2]
      have hU : 0 ≤ (u : ℝ) := Nat.cast_nonneg _
      have hH : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
      have huv : (u : ℝ) + h + 1 ≤ ((u : ℝ) + 1) * ((h : ℝ) + 1) := by nlinarith [mul_nonneg hU hH]
      have hmult := mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ ((n : ℝ) + 2) * W)
      have hh := mul_le_mul_of_nonneg_right hW (show 0 ≤ (u : ℝ) + h by positivity)
      linarith
    have hpoly : ((n : ℝ) + ((T + t : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ)) ^ C ≤
          ((n : ℝ) + 2) ^ p * W ^ p * ((u : ℝ) + 1) ^ p * ((h : ℝ) + 1) ^ p := by
      refine (Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) h]) hp).trans ?_
      rw [Real.rpow_natCast, ← mul_pow, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hscale p
    have hterm := hR n (T + t) (h + 1) hn (hTm.trans (Nat.le_add_right T t)) (by omega)
    rw [Nat.add_sub_cancel, pow_mul, ← inv_pow] at hterm
    unfold analyticNormResidue
    refine hterm.trans ?_
    dsimp [E, F, f, g]
    change Real.exp ((n : ℝ) * Psi c (((T + t : ℕ) : ℝ) / n)) * r ^ h *
      ((n : ℝ) + ((T+t : ℕ) : ℝ) + ((h+1 : ℕ) : ℝ)) ^ C ≤ _
    calc
      _ ≤ (Real.exp ((n : ℝ) * U) * q ^ u) * r ^ h *
          (((n : ℝ) + 2) ^ p * W ^ p * ((u : ℝ) + 1) ^ p * ((h : ℝ) + 1) ^ p) := by
        gcongr
      _ = _ := by ring
  have hrows (t : ℕ) : Summable (fun h : ℕ => analyticNormResidue c n (T+t) h) :=
    Summable.of_nonneg_of_le (fun _ => by unfold analyticNormResidue; positivity) (hmajor t)
      (hg.mul_left (E * F t))
  have hrw (t : ℕ) :
      (∑' h, analyticNormResidue c n (T + t) h) ≤ E * F t * (∑' h, g h) := by
    have hle := (hrows t).tsum_le_tsum (hmajor t) (hg.mul_left (E * F t))
    rwa [tsum_mul_left] at hle
  have hbig : Summable (fun t : ℕ => E * F t * (∑' h, g h)) :=
    (hF.mul_left E).mul_right _
  have houter : Summable (fun t : ℕ => ∑' h, analyticNormResidue c n (T + t) h) :=
    Summable.of_nonneg_of_le (fun t => tsum_nonneg fun _ => by unfold analyticNormResidue; positivity)
      hrw hbig
  refine ⟨hrows, houter, (houter.tsum_le_tsum hrw hbig).trans ?_⟩
  rw [tsum_mul_right, tsum_mul_left, hFsum, Nat.cast_mul]
  have hf_sum : 0 ≤ ∑' u, f u := tsum_nonneg hf0
  have hg_sum : 0 ≤ ∑' h, g h := tsum_nonneg hg0
  have hS : (b : ℝ) * n + ∑' u, f u ≤ ((n : ℝ) + 2) * ((b : ℝ) + ∑' u, f u) := by
    nlinarith [mul_nonneg hnR.le hf_sum, Nat.cast_nonneg (α := ℝ) b]
  calc
    _ ≤ E * (((n : ℝ) + 2) * ((b : ℝ) + ∑' u, f u)) * (∑' h, g h) := by gcongr
    _ = ((n : ℝ) + 2) ^ (p+1) * S * Real.exp ((n : ℝ) * U) := by dsimp [E, S]; rw [pow_succ]; ring
    _ ≤ ((n : ℝ) + 2) ^ (p+1) * ((n : ℝ) + 2) ^ e * Real.exp ((n : ℝ) * U) := by
      gcongr
      exact he'.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    _ = _ := by rw [← pow_add]


/-- Blueprint `A6` (v2, Proposition 7): Absolute convergence, order exchange
`g_n L_n = ∑_{t ≥ m_1 n} ∑_{h ≥ 1} R(t + h, t)`, and upper bounds for `T = m_1 n, m_2 n`. -/
theorem A6_double_sum_upper_and_exchange (c : Case) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ t : ℕ, c.m1 * n ≤ t → Summable (fun h : ℕ => |(R_rat c n (t + (h + 1)) t : ℝ)|)) ∧
      Summable (fun t : ℕ => ∑' h : ℕ, |(R_rat c n (c.m1 * n + t + (h + 1)) (c.m1 * n + t) : ℝ)|) ∧
      (gcdCoeff c n : ℝ) * L_val c n =
        ∑' t : ℕ, ∑' h : ℕ, (R_rat c n (c.m1 * n + t + (h + 1)) (c.m1 * n + t) : ℝ) ∧
      |(gcdCoeff c n : ℝ) * L_val c n| / ((Nat.factorial n : ℝ) ^ c.M) ≤
        ((n : ℝ) + 2) ^ C * Real.exp ((n : ℝ) * A_const c) ∧
      (∑' t : ℕ, ∑' h : ℕ, |(R_rat c n (c.m2 * n + t + (h + 1)) (c.m2 * n + t) : ℝ)|) /
          ((Nat.factorial n : ℝ) ^ c.M) ≤
        ((n : ℝ) + 2) ^ C * Real.exp ((n : ℝ) * Bstar_const c) := by
  obtain ⟨P, hP⟩ := analytic_bound_shifted c
  refine ⟨(P : ℝ) + 1, by positivity, fun n hn => ?_⟩
  have h12 : c.m1 * n ≤ c.m2 * n := Nat.mul_le_mul_right n (by cases c <;> decide)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hA, hB, _, _, _⟩ := N4_Psi_sup_and_endpoint_bounds c
  have hsupA : ∀ w : ℝ, ((c.m1*n : ℕ) : ℝ) / n ≤ w → Psi c w ≤ A_const c := by
    intro w hw
    have he : ((c.m1*n : ℕ) : ℝ) / n = (c.m1 : ℝ) := by push_cast; field_simp
    rw [he] at hw
    unfold A_const
    exact le_csSup ⟨(A_bound c : ℝ), by rintro _ ⟨v, hv, rfl⟩; exact hA v hv⟩ ⟨w, hw, rfl⟩
  have hsupB : ∀ w : ℝ, ((c.m2*n : ℕ) : ℝ) / n ≤ w → Psi c w ≤ Bstar_const c := by
    intro w hw
    have he : ((c.m2*n : ℕ) : ℝ) / n = (c.m2 : ℝ) := by push_cast; field_simp
    rw [he] at hw
    unfold Bstar_const
    exact le_csSup ⟨(Bstar_bound c : ℝ), by rintro _ ⟨v, hv, rfl⟩; exact hB v hv⟩ ⟨w, hw, rfl⟩
  obtain ⟨haRows, haOuter, ha⟩ := hP n (c.m1*n) hn le_rfl h12 (A_const c) hsupA
  obtain ⟨_, _, hb⟩ := hP n (c.m2*n) hn h12 le_rfl (Bstar_const c) hsupB
  let Z : ℝ := (Nat.factorial n : ℝ) ^ c.M
  have hZ : 0 < Z := by dsimp [Z]; positivity
  let f : ℕ × ℕ → ℝ := fun p =>
    (R_rat c n (c.m1*n + p.1 + (p.2 + 1)) (c.m1*n + p.1) : ℝ)
  have hrows : ∀ t : ℕ, Summable (fun h : ℕ => |f (t,h)|) := by
    intro t
    exact ((haRows t).mul_right Z).congr (fun h => by
      change analyticNormResidue c n (c.m1*n+t) h * Z = _
      rw [analyticNormResidue]
      exact div_mul_cancel₀ _ hZ.ne')
  have hsumRow (T t : ℕ) :
      (∑' h, analyticNormResidue c n (T + t) h) =
        (∑' h : ℕ, |(R_rat c n (T+t+(h+1)) (T+t) : ℝ)|) / Z := by
    simp only [analyticNormResidue, Z, div_eq_mul_inv, tsum_mul_right]
  have houter : Summable (fun t : ℕ => ∑' h : ℕ, |f (t,h)|) := by
    exact (haOuter.mul_right Z).congr (fun t => by
      rw [hsumRow, div_mul_cancel₀ _ hZ.ne'])
  have hsum : Summable (fun p : ℕ × ℕ => |f p|) :=
    (summable_prod_of_nonneg (f := fun p => |f p|) (fun _ => abs_nonneg _)).mpr ⟨hrows, houter⟩
  have heq := analytic_B_series c n hn hsum
  have habs : |(gcdCoeff c n : ℝ) * L_val c n| ≤ ∑' t, ∑' h, |f (t,h)| := by
    rw [heq]
    change |∑' t, ∑' h, f (t,h)| ≤ _
    have hrow (t : ℕ) : |∑' h, f (t,h)| ≤ ∑' h, |f (t,h)| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun h => f (t,h)) (by simpa only [Real.norm_eq_abs] using hrows t)
    have hs : Summable (fun t => |∑' h, f (t,h)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hrow houter
    have hh : |∑' t, ∑' h, f (t,h)| ≤ ∑' t, |∑' h, f (t,h)| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun t => ∑' h, f (t,h)) (by simpa only [Real.norm_eq_abs] using hs)
    exact hh.trans (hs.tsum_le_tsum hrow houter)
  have hpow : ((n : ℝ) + 2) ^ P ≤ ((n : ℝ) + 2) ^ ((P : ℝ) + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  simp_rw [hsumRow, div_eq_mul_inv, tsum_mul_right] at ha hb
  rw [← div_eq_mul_inv] at ha hb
  refine ⟨?_, houter, heq, ?_, ?_⟩
  · intro t ht
    simpa [f, Nat.add_sub_cancel' ht] using hrows (t - c.m1*n)
  · exact ((div_le_div_of_nonneg_right habs hZ.le).trans ha).trans
      (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
  · exact hb.trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)

private noncomputable def analyticBand (c : Case) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (R_rat c n (c.m1*n+j+1) (c.m1*n+j) : ℝ)

private theorem analytic_band_dominance (c : Case) (L K : ℝ) (hgap : Bstar_const c < L) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp ((n : ℝ) * L) ≤ ((n : ℝ) + 2)^K *
        (|analyticBand c n| / ((Nat.factorial n : ℝ) ^ c.M)) → L_val c n ≠ 0 := by
  obtain ⟨C, _, hC⟩ := A6_double_sum_upper_and_exchange c
  have hH := (A5_simple_pole_sum_and_sign c).1
  let δ := L - Bstar_const c
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hlim : Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) + 2)^(C+K) * Real.exp (-(n : ℝ)*δ))
          Filter.atTop (nhds 0) := by
    have hN : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (C+K) δ hδ).comp hN
    have he := h0.const_mul (Real.exp (2*δ))
    rw [mul_zero] at he
    refine he.congr (fun n => ?_)
    change Real.exp (2*δ) * (((n : ℝ)+2)^(C+K) * Real.exp (-δ*((n : ℝ)+2))) = _
    rw [← mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hev := hlim.eventually (Iio_mem_nhds hH)
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℕ)] with n hsmall hn hband hzero
  obtain ⟨hrows, houter, hseries, _, htail⟩ := hC n hn
  let a : ℕ := c.m1*n
  let b : ℕ := c.m2*n
  let F : ℕ → ℕ → ℝ := fun t h => (R_rat c n (a+t+(h+1)) (a+t) : ℝ)
  let G : ℕ → ℕ → ℝ := fun t h => (R_rat c n (b+t+(h+1)) (b+t) : ℝ)
  let Z : ℝ := (Nat.factorial n : ℝ)^c.M
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hb : b = a+n := by cases c <;> simp [a,b,Case.m1,Case.m2] <;> omega
  have hrow (t : ℕ) : |∑' h, F t h| ≤ ∑' h, |F t h| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := F t)
      (by simpa only [F, a, Real.norm_eq_abs] using hrows (a+t) (by dsimp [a]; omega))
  have hsum : Summable (fun t => |∑' h, F t h|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hrow houter
  have hsum' : Summable (fun t => ∑' h, F t h) :=
    hsum.of_norm_bounded (fun t => by rw [Real.norm_eq_abs])
  have hsplit := hsum'.sum_add_tsum_nat_add n
  change (gcdCoeff c n : ℝ) * L_val c n = ∑' t, ∑' h, F t h at hseries
  have hsplit' : (∑ j ∈ Finset.range n, ∑' h, F j h) = H_const c * analyticBand c n := by
    rw [analyticBand, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hh : a+j < b := by have := Finset.mem_range.mp hj; omega
    exact ((A5_simple_pole_sum_and_sign c).2 n (a+j) hn (by dsimp [a]; omega) hh).2.1
  have hshift (t h : ℕ) : F (t+n) h = G t h := by
    dsimp [F,G]
    rw [hb]
    congr 2 <;> omega
  simp_rw [hshift] at hsplit
  rw [hsplit', ← hseries, hzero, mul_zero] at hsplit
  have hG_abs : |∑' t, ∑' h, G t h| ≤ ∑' t, ∑' h, |G t h| := by
    have hout : Summable (fun t => ∑' h, |G t h|) := by
      have hh := (summable_nat_add_iff n).2 houter
      exact hh.congr (fun t => tsum_congr (fun h => congrArg abs (hshift t h)))
    have hs : Summable (fun t => |∑' h, G t h|) := by
      have hh := (summable_nat_add_iff n).2 hsum
      exact hh.congr (fun t => congrArg abs (tsum_congr (hshift t)))
    have ht : |∑' t, ∑' h, G t h| ≤ ∑' t, |∑' h, G t h| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun t => ∑' h, G t h) (by simpa only [Real.norm_eq_abs] using hs)
    refine ht.trans (hs.tsum_le_tsum (fun t => ?_) hout)
    simpa only [hshift] using hrow (t+n)
  have he : H_const c * (|analyticBand c n| / Z) ≤ ((n : ℝ)+2)^C * Real.exp ((n : ℝ)*Bstar_const c) := by
    have h := congrArg abs (eq_neg_of_add_eq_zero_left hsplit)
    rw [abs_mul, abs_of_pos hH, abs_neg] at h
    rw [← mul_div_assoc, h]
    exact (div_le_div_of_nonneg_right hG_abs hZ.le).trans htail
  change Real.exp ((n : ℝ)*L) ≤ ((n : ℝ)+2)^K * (|analyticBand c n| / Z) at hband
  have h₁ := mul_le_mul_of_nonneg_left hband hH.le
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ ((n : ℝ)+2)^K by positivity)
  have h₃ : H_const c * Real.exp ((n : ℝ)*L) ≤
      ((n : ℝ)+2)^(C+K) * Real.exp ((n : ℝ)*Bstar_const c) := by
    rw [Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ)+2)]
    linarith only [h₁, h₂]
  have h := (le_div_iff₀ (Real.exp_pos ((n : ℝ)*L))).2 h₃
  rw [mul_div_assoc, ← Real.exp_sub] at h
  have h' : (n : ℝ)*Bstar_const c - (n : ℝ)*L = -(n : ℝ)*δ := by dsimp [δ]; ring
  rw [h'] at h
  exact not_le_of_gt hsmall h

private theorem analytic_R_base_lower (c : Case) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      Real.exp ((n : ℝ) * Psi c (c.m1 : ℝ)) ≤ ((n : ℝ) + 2)^K *
      (|(R_rat c n (c.m1*n+1) (c.m1*n) : ℝ)| / ((Nat.factorial n : ℝ)^c.M)) := by
  obtain ⟨C, hC, hC'⟩ := A3_U_base_size c
  refine ⟨5*C, by linarith, fun n hn => ?_⟩
  let t := c.m1*n
  let Z : ℝ := (Nat.factorial n : ℝ)^c.M
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : poleOrder c n t = 1 :=
    analytic_poleOrder_one c n t hn le_rfl (Nat.mul_lt_mul_of_pos_right (by cases c <;> decide) (by omega))
  have heR : |(R_rat c n (t+1) t : ℝ)| =
      (Nat.factorial (c.D*n) : ℝ) * |(U_reg c n (t+1) t 0 : ℝ)| := by
    simp [R_rat, hp, Rat.cast_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ Nat.factorial (c.D*n) by positivity)]
  have hw : (t : ℝ) / n = (c.m1 : ℝ) := by dsimp [t]; push_cast; field_simp
  have h := (abs_le.mp (hC' n t hn le_rfl)).1
  rw [hw, ← heR] at h
  have hm : (c.m1 : ℝ) ≤ 13 := by cases c <;> norm_num [Case.m1]
  have htR : (t : ℝ) ≤ 13 * (n : ℝ) := by
    dsimp [t]
    push_cast
    exact mul_le_mul_of_nonneg_right hm hnR.le
  have hl : Real.log ((n : ℝ) + (t : ℝ) + 2) ≤ 5 * Real.log ((n : ℝ) + 2) := by
    refine (Real.log_le_log (by positivity) (show (n : ℝ)+t+2 ≤ 16*((n : ℝ)+2) by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num,
      Real.log_pow]
    have h2 := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
      (show (2 : ℝ) ≤ (n : ℝ)+2 by linarith)
    norm_num
    linarith
  have ha : (n : ℝ)*Psi c c.m1 ≤ Real.log (|(R_rat c n (t+1) t : ℝ)| / Z) +
      Real.log ((n : ℝ)+2)*(5*C) := by
    nlinarith only [h, mul_le_mul_of_nonneg_left hl hC.le]
  have hpos : 0 < |(R_rat c n (t+1) t : ℝ)| / Z :=
    div_pos (heR ▸ mul_pos (by positivity) (analytic_U_base_abs_pos c n t hn le_rfl)) hZ
  have hle := Real.exp_le_exp.mpr ha
  rw [Real.exp_add, Real.exp_log hpos, ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ)+2),
    mul_comm (|(R_rat c n (t+1) t : ℝ)| / Z)] at hle
  exact hle


/-- Blueprint `A7` (v2, Proposition 8, `s = 3`): Leading band lower bound with exponent
`Ψ_3(13) > B_3*` for all sufficiently large `n`. -/
theorem A7_leading_band_s3 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → L_val .s3 n ≠ 0 := by
  obtain ⟨K, _, hK⟩ := analytic_R_base_lower .s3
  have hgap : Bstar_const .s3 < Psi .s3 13 := (N5_key_inequalities .s3).2
  have hev := analytic_band_dominance .s3 (Psi .s3 13) K hgap
  apply Filter.eventually_atTop.mp
  change ∀ᶠ n : ℕ in Filter.atTop, L_val .s3 n ≠ 0
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℕ)] with n hEv hn
  apply hEv
  refine (hK n hn).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  let f : ℕ → ℝ := fun j => (R_rat .s3 n (13*n+j+1) (13*n+j) : ℝ)
  let v : ℝ := (-1)^ (n+1)
  have hv : |v| = 1 := by simp [v, abs_pow]
  have hp (j : ℕ) (hj : j ∈ Finset.range n) : 0 ≤ v * f j := by
    have h := (Finset.mem_range.mp hj)
    exact ((A5_simple_pole_sum_and_sign .s3).2 n (13*n+j) hn
      (by dsimp [Case.m1]; omega) (by dsimp [Case.m2]; omega)).2.2.le
  have hz : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h0 : |f 0| = v * f 0 := by
    rw [← abs_of_nonneg (hp 0 hz), abs_mul, hv, one_mul]
  have hsum : |∑ j ∈ Finset.range n, f j| = ∑ j ∈ Finset.range n, v * f j := by
    calc
      _ = |v * ∑ j ∈ Finset.range n, f j| := by rw [abs_mul, hv, one_mul]
      _ = |∑ j ∈ Finset.range n, v * f j| := by rw [Finset.mul_sum]
      _ = _ := abs_of_nonneg (Finset.sum_nonneg hp)
  change |f 0| ≤ |∑ j ∈ Finset.range n, f j|
  rw [h0, hsum]
  exact Finset.single_le_sum hp hz

/-- The real Beta integral with nonnegative first exponent and natural second exponent. -/
private noncomputable def analyticBeta (p : ℝ) (q : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ q

private theorem analytic_beta_continuous (p : ℝ) (q : ℕ) (hp : 0 ≤ p) :
    Continuous (fun x : ℝ => x ^ p * (1 - x) ^ q) :=
  (Real.continuous_rpow_const hp).mul ((continuous_const.sub continuous_id).pow q)

private theorem analytic_beta_pos (p : ℝ) (q : ℕ) (hp : 0 ≤ p) : 0 < analyticBeta p q := by
  apply intervalIntegral.integral_pos zero_lt_one (analytic_beta_continuous p q hp).continuousOn
  · intro x hx
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  · refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos (by norm_num) _)

private theorem analytic_beta_by_parts (p : ℝ) (q : ℕ) (hp : 0 ≤ p) :
    (p + 1) * analyticBeta p (q + 1) = ((q : ℝ) + 1) * analyticBeta (p + 1) q := by
  let f : ℝ → ℝ := fun x => x ^ (p + 1) * (1 - x) ^ (q + 1)
  let f' : ℝ → ℝ := fun x =>
    (p + 1) * (x ^ p * (1 - x) ^ (q + 1)) - ((q : ℝ) + 1) * (x ^ (p + 1) * (1 - x) ^ q)
  have hc : Continuous f := analytic_beta_continuous _ _ (by linarith)
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt f (f' x) x := by
    have hl : HasDerivAt (fun y : ℝ => y ^ (p + 1)) ((p + 1) * x ^ p) x := by
      convert (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hx.1.ne')) using 2
      ring_nf
    have hr₀ : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hr := hr₀.pow (q + 1)
    convert hl.mul hr using 1
    simp only [f', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply]
    ring
  have hf' : Continuous f' :=
    ((analytic_beta_continuous p (q + 1) hp).const_mul (p + 1)).sub
      ((analytic_beta_continuous (p + 1) q (by linarith)).const_mul ((q : ℝ) + 1))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd
    (hf'.intervalIntegrable 0 1)
  have hz : f 0 = 0 := by simp [f, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  have ho : f 1 = 0 := by simp [f]
  rw [ho, hz, sub_self] at he
  change (∫ x in (0 : ℝ)..1, (p + 1) * (x ^ p * (1 - x) ^ (q + 1)) -
    ((q : ℝ) + 1) * (x ^ (p + 1) * (1 - x) ^ q)) = 0 at he
  rw [intervalIntegral.integral_sub
    (((analytic_beta_continuous p (q + 1) hp).const_mul _).intervalIntegrable 0 1)
    (((analytic_beta_continuous (p + 1) q (by linarith)).const_mul _).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  exact sub_eq_zero.mp he

private theorem analytic_beta_split (p : ℝ) (q : ℕ) (hp : 0 ≤ p) :
    analyticBeta p q = analyticBeta (p + 1) q + analyticBeta p (q + 1) := by
  unfold analyticBeta
  rw [← intervalIntegral.integral_add ((analytic_beta_continuous (p + 1) q (by linarith)).intervalIntegrable 0 1)
    ((analytic_beta_continuous p (q + 1) hp).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro x hx
  change x ^ p * (1 - x) ^ q = x ^ (p + 1) * (1 - x) ^ q + x ^ p * (1 - x) ^ (q + 1)
  by_cases hz : x = 0
  · subst x
    rw [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    simp
  · rw [Real.rpow_add_one hz, pow_succ]
    ring

private theorem analytic_beta_raise (p : ℝ) (q : ℕ) (hp : 0 ≤ p) :
    analyticBeta (p + 1) q = analyticBeta p q * ((p + 1) / (p + (q : ℝ) + 2)) := by
  have hb := analytic_beta_by_parts p q hp
  have hs := analytic_beta_split p q hp
  have hd : 0 < p + (q : ℝ) + 2 := by positivity
  rw [← mul_div_assoc, eq_div_iff hd.ne']
  linear_combination -hb - (p + 1) * hs

private theorem analytic_betaZ_succ (n j : ℕ) (hn : 3 ≤ n) :
    betaZ_num n (j + 1) =
      betaZ_num n j * (((n : ℝ) + (j : ℝ) + 1 / 2) / (5 * (n : ℝ) + (j : ℝ) + 3 / 2)) := by
  let p : ℝ := (n : ℝ) - 1 / 2 + (j : ℝ)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have h1 : betaZ_num n (j + 1) = analyticBeta (p + 1) (4 * n) := by
    unfold betaZ_num analyticBeta p
    congr 1
    funext z
    push_cast
    ring_nf
  change _ = analyticBeta p (4 * n) * _
  rw [h1, analytic_beta_raise p _ hp]
  congr 1
  dsimp [p]
  push_cast
  ring_nf

private theorem analytic_betaV_succ (n j : ℕ) (hn : 3 ≤ n) (hj : j + 1 < n) :
    betaV_num n (j + 1) =
      betaV_num n j * ((2 * (n : ℝ) + (j : ℝ) - 1 / 2) / ((n : ℝ) - (j : ℝ) - 1)) := by
  let p : ℝ := 2 * (n : ℝ) - 3 / 2 + (j : ℝ)
  let q : ℕ := n - 1 - (j + 1)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hq : n - 1 - j = q + 1 := by dsimp [q]; omega
  have h1 : betaV_num n (j + 1) = analyticBeta (p + 1) q := by
    unfold betaV_num analyticBeta p q
    congr 1
    funext v
    push_cast
    ring_nf
  have h0 : betaV_num n j = analyticBeta p (q + 1) := by
    unfold betaV_num analyticBeta
    rw [← hq]
  have hqr : (q : ℝ) + 1 = (n : ℝ) - (j : ℝ) - 1 := by
    have he := congrArg (fun k : ℕ => (k : ℝ)) hq
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : j ≤ n - 1)] at he
    linarith
  rw [h1, h0, ← hqr, ← mul_div_assoc, eq_div_iff (by positivity : (q : ℝ) + 1 ≠ 0)]
  have hb := analytic_beta_by_parts p q hp
  dsimp [p] at hb
  linear_combination -hb

private theorem analytic_T_moment_succ (n j : ℕ) (hn : 3 ≤ n) (hj : j + 1 < n) :
    T_moment n (j + 1) = T_moment n j *
      (((n : ℝ) + j + 1 / 2) / (5 * (n : ℝ) + j + 3 / 2)) *
      ((2 * (n : ℝ) + j - 1 / 2) / ((n : ℝ) - j - 1)) / 16 := by
  rw [T_moment, T_moment, analytic_betaZ_succ n j hn, analytic_betaV_succ n j hn hj,
    pow_succ, mul_inv]
  ring

private theorem analytic_T_moment_zero (n : ℕ) (hn : 3 ≤ n) : T_moment n 0 = 1 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 < betaZ_num n 0 := analytic_beta_pos _ _
    (by push_cast; linarith : 0 ≤ (n : ℝ) - 1 / 2 + ((0 : ℕ) : ℝ))
  have hv : 0 < betaV_num n 0 := analytic_beta_pos _ _
    (by push_cast; linarith : 0 ≤ 2 * (n : ℝ) - 3 / 2 + ((0 : ℕ) : ℝ))
  simp only [T_moment, pow_zero, inv_one, div_self hz.ne', div_self hv.ne', mul_one]

private theorem analytic_beta_mean_bound :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      |((n : ℝ) - 1 / 2) * T_moment n 1 - (n : ℝ) / 40| ≤ C := by
  refine ⟨1, fun n hn => ?_⟩
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := analytic_T_moment_succ n 0 hn (by omega)
  rw [Nat.zero_add] at h
  rw [h, analytic_T_moment_zero n hn]
  push_cast
  have hd : 0 < 5 * (n : ℝ) + 3 / 2 := by linarith
  have hd' : 0 < (n : ℝ) - 1 := by linarith
  have he : (((n : ℝ) - 1 / 2) * (1 * (((n : ℝ) + 0 + 1 / 2) / (5*(n : ℝ)+0+3/2)) *
      ((2*(n : ℝ)+0-1/2)/((n : ℝ)-0-1))/16) - (n : ℝ) / 40) =
      ((9 : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) + 5/4) /
      (160 * (5*(n : ℝ)+3/2) * ((n : ℝ)-1)) := by
    field_simp [hd.ne', hd'.ne', show (-1 : ℝ) + n ≠ 0 by linarith]
    <;> ring
  rw [he, abs_of_nonneg (div_nonneg (by positivity) (by positivity)), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) - 3)]

private noncomputable def analyticAbsBandTwo (n j : ℕ) : ℝ :=
  |(R_rat .s2 n (5 * n + j + 1) (5 * n + j) : ℝ)|

private theorem analytic_abs_band_two (n j : ℕ) (hn : 3 ≤ n) (hj : j < n) :
    analyticAbsBandTwo n j =
      (Nat.factorial (4 * n) : ℝ) *
      (((2 : ℝ) ^ (2 * (5 * n + j + 1)))⁻¹ * 3 *
        ((Nat.factorial (4 * n + 1) : ℝ) * (analyticHalfProd (n + j - 1) / 2) *
          ((2 : ℝ) ^ (j + 1) * (Nat.factorial j : ℝ))⁻¹ *
        ((Nat.factorial (3 * n + 1) : ℝ) * (analyticHalfProd (2 * n + j - 1) / 2) *
          ((2 : ℝ) ^ (n - j - 1) * (Nat.factorial (n - j - 1) : ℝ)))) *
        (analyticHalfProd (5 * n + j + 1) / analyticHalfProd (n + j))⁻¹) := by
  have hp := analytic_poleOrder_one .s2 n (5 * n + j) (by omega) (by simp [Case.m1])
    (by dsimp [Case.m2]; omega)
  unfold analyticAbsBandTwo
  simp only [R_rat, hp, Rat.cast_mul, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
    Case.D, neg_mul, one_mul, abs_neg, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Nat.factorial (4 * n))]
  rw [analytic_U_base_abs .s2 n (5 * n + j) (by omega) (by simp [Case.m1])]
  have hprod (f : Fin Case.s2.s → ℝ) : (∏ i, f i) = f ⟨0, by decide⟩ * f ⟨1, by decide⟩ := Fin.prod_univ_two f
  rw [hprod]
  norm_num [Case.s, Case.D, Case.d, Case.m, analyticBaseFactor]
  rw [analytic_abs_tail, analytic_abs_tail, if_neg (by omega : ¬ 5*n+j < 5*n),
    if_pos (by omega : 5*n+j < 6*n)]
  rw [show 5*n+j-4*n-1 = n+j-1 by omega, show 5*n+j-3*n-1 = 2*n+j-1 by omega,
    show 5*n+j-5*n = j by omega, show 6*n-(5*n+j)-1 = n-j-1 by omega,
    show 5*n+j-4*n = n+j by omega]
  simp only [Nat.factorial_ne_zero, or_false, mul_inv, mul_comm (2 ^ (j+1) : ℝ)⁻¹]

private theorem analytic_band_two_pos (n j : ℕ) (hn : 3 ≤ n) (hj : j < n) :
    0 < analyticAbsBandTwo n j := by
  unfold analyticAbsBandTwo
  have hs := analytic_R_base_sign .s2 n (5 * n + j) (by omega) (by simp [Case.m1])
    (by dsimp [Case.m2]; omega)
  change 0 < (-1 : ℝ) ^ (5 * n + j) * (R_rat .s2 n (5 * n + j + 1) (5 * n + j) : ℝ) at hs
  exact abs_pos.mpr (right_ne_zero_of_mul hs.ne')

private theorem analytic_band_two_succ (n j : ℕ) (hn : 3 ≤ n) (hj : j + 1 < n) :
    analyticAbsBandTwo n (j + 1) = analyticAbsBandTwo n j *
      (((n : ℝ) + j - 1 / 2) * ((n : ℝ) + j + 1 / 2) * (2 * (n : ℝ) + j - 1 / 2) /
        (16 * ((j : ℝ) + 1) * (5 * (n : ℝ) + j + 3 / 2) * ((n : ℝ) - j - 1))) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hjR : (j : ℝ) + 1 < n := by exact_mod_cast hj
  have h1 : n + (j + 1) - 1 = (n + j - 1) + 1 := by omega
  have h2 : 2*n + (j + 1) - 1 = (2*n + j - 1) + 1 := by omega
  have hq : n - j - 1 = (n - (j + 1) - 1) + 1 := by omega
  have hterm : (((n - (j + 1) - 1 : ℕ) : ℝ) + 1) = (n : ℝ) - j - 1 := by
    have he : ((n - (j + 1) - 1 + 1 : ℕ) : ℝ) = (n : ℝ) - j - 1 := by
      rw [← hq, Nat.cast_sub (by omega : 1 ≤ n - j), Nat.cast_sub (by omega : j ≤ n), Nat.cast_one]
    simpa only [Nat.cast_add, Nat.cast_one] using he
  have hmainpow : (2 : ℝ) ^ (2 * (5 * n + (j + 1) + 1)) =
      (2 : ℝ) ^ (2 * (5 * n + j + 1)) * 4 := by
    rw [show 2*(5*n+(j+1)+1) = 2*(5*n+j+1)+2 by omega, pow_add]; norm_num
  have ha1 : ((n + j - 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + j - 1 / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n+j), Nat.cast_add, Nat.cast_one]; ring
  have ha2 : ((2 * n + j - 1 : ℕ) : ℝ) + 1 / 2 = 2 * (n : ℝ) + j - 1 / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n+j)]; push_cast; ring
  rw [analytic_abs_band_two n (j + 1) hn hj, analytic_abs_band_two n j hn (by omega),
    h1, h2, show 5*n+(j+1)+1 = (5*n+j+1)+1 by omega, show n+(j+1)=n+j+1 by omega,
    analytic_half_prod_succ (n+j-1), analytic_half_prod_succ (2*n+j-1),
    analytic_half_prod_succ (5*n+j+1), analytic_half_prod_succ (n+j), ha1, ha2]
  have hpow : (2 : ℝ) ^ (2 * (5 * n + j + 1 + 1)) =
      (2 : ℝ) ^ (2 * (5 * n + j + 1)) * 4 := by simpa [Nat.add_assoc] using hmainpow
  rw [hpow, pow_succ (2 : ℝ) (j+1), Nat.factorial_succ j, Nat.cast_mul, hq,
    pow_succ (2 : ℝ) (n-(j+1)-1), Nat.factorial_succ (n-(j+1)-1), Nat.cast_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  rw [hterm]
  have hnj : (n : ℝ) + j + 1 / 2 ≠ 0 := by positivity
  have h5 : 5 * (n : ℝ) + j + 1 + 1 / 2 ≠ 0 := by positivity
  have h5' : 5 * (n : ℝ) + j + 3 / 2 ≠ 0 := by positivity
  have hsub : (n : ℝ) - j - 1 ≠ 0 := by linarith
  field_simp [(analytic_half_prod_pos _).ne', hnj, h5, h5', hsub]
  <;> ring


/-- Blueprint `A8` (v2, Proposition 8, eq. (11), `s = 2`): Beta-moment representation
`R_j / R_0 = ((a)_j / j!) ⟨T^j⟩` for `0 ≤ j < n` (`n ≥ 3`), and `a ⟨T⟩ = n / 40 + O(1)`. -/
theorem A8_beta_moment_identity_s2 :
    (∀ n j : ℕ, 3 ≤ n → j < n →
      |(R_rat .s2 n (5 * n + j + 1) (5 * n + j) : ℝ)| /
        |(R_rat .s2 n (5 * n + 1) (5 * n) : ℝ)| =
        ((∏ r ∈ Finset.range j, ((n : ℝ) - 1 / 2 + (r : ℝ))) / (Nat.factorial j : ℝ)) *
          T_moment n j) ∧
    (∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      |((n : ℝ) - 1 / 2) * T_moment n 1 - (n : ℝ) / 40| ≤ C) := by
  refine ⟨fun n j hn hj => ?_, analytic_beta_mean_bound⟩
  change analyticAbsBandTwo n j / analyticAbsBandTwo n 0 = _
  have hR := (analytic_band_two_pos n 0 hn (by omega)).ne'
  induction j with
  | zero => simp [div_self hR, analytic_T_moment_zero n hn]
  | succ j ih =>
    have hprev : j < n := by omega
    rw [analytic_band_two_succ n j hn hj, mul_comm (analyticAbsBandTwo n j), mul_div_assoc, ih hprev,
      Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
      analytic_T_moment_succ n j hn hj]
    push_cast
    field_simp
    <;> ring

private noncomputable def analyticBinCoeff (a : ℝ) (j : ℕ) : ℝ :=
  (∏ r ∈ Finset.range j, (a + (r : ℝ))) / (Nat.factorial j : ℝ)

private theorem analytic_pow_deriv (p x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun y : ℝ => (1+y)^p) (p*(1+x)^(p-1)) x := by
  have h : 0 < 1+x := by linarith
  have hl : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id x).const_add 1
  simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_rpow_const (p := p) (Or.inl h.ne')).comp x hl

private theorem analytic_pow_smooth (p x : ℝ) (k : ℕ) (hx : -1 < x) :
    ContDiffAt ℝ k (fun y : ℝ => (1+y)^p) x := by
  have h : 0 < 1+x := by linarith
  exact (Real.contDiffAt_rpow_const_of_ne (n := (k : WithTop ℕ∞)) (p := p) h.ne').comp x
    (by fun_prop : ContDiffAt ℝ k (fun y : ℝ => 1+y) x)

private theorem analytic_pow_iterated (a : ℝ) (j : ℕ) (x : ℝ) (hx : -1 < x) :
    iteratedDeriv j (fun y : ℝ => (1+y)^(-a)) x =
      (-1 : ℝ)^j * (∏ r ∈ Finset.range j, (a+(r:ℝ))) * (1+x)^(-a-(j:ℝ)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j (fun y : ℝ => (1+y)^(-a)) =ᶠ[nhds x]
        (fun y : ℝ => (-1 : ℝ)^j*(∏ r ∈ Finset.range j, (a+(r:ℝ)))*(1+y)^(-a-(j:ℝ))) :=
      by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih y hy
    rw [he.deriv_eq,
      ((analytic_pow_deriv (-a-(j:ℝ)) x hx).const_mul
        ((-1 : ℝ)^j*(∏ r ∈ Finset.range j, (a+(r:ℝ))))).deriv,
      Finset.prod_range_succ, pow_succ (-1 : ℝ) j, Nat.cast_succ]
    rw [show -a - (j : ℝ) - 1 = -a - ((j : ℝ)+1) by ring]
    ring

private theorem analytic_taylor_even (a x : ℝ) (n : ℕ) (ha : 0 < a) (hx : 0 ≤ x)
    (ho : Odd n) :
    (1+x)^(-a) ≤ ∑ j ∈ Finset.range n, (-1 : ℝ)^j * analyticBinCoeff a j * x^j := by
  by_cases hz : x = 0
  · subst x
    have hn : 0 < n := ho.pos
    cases n with
    | zero => omega
    | succ k =>
      rw [Finset.sum_range_succ']
      simp [analyticBinCoeff]
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have hn : 0 < n := ho.pos
  let k := n - 1
  have hk : k+1 = n := by dsimp [k]; omega
  let f : ℝ → ℝ := fun y => (1+y)^(-a)
  have hs : ContDiffOn ℝ (k+1) f (Set.uIcc 0 x) := by
    intro y hy
    rw [Set.uIcc_of_le hx] at hy
    exact (analytic_pow_smooth (-a) y (k+1) (by linarith [hy.1])).contDiffWithinAt
  obtain ⟨y, hy, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hz) hs
  rw [Set.uIoo_of_le hx] at hy
  have hneg : iteratedDeriv (k+1) f y ≤ 0 := by
    dsimp [f]
    rw [hk, analytic_pow_iterated _ _ _ (by linarith [hy.1]), ho.neg_one_pow]
    have hp : 0 ≤ ∏ r ∈ Finset.range n, (a + (r : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (by linarith [hy.1]) _)
  have ht : f x ≤ taylorWithinEval f k (Set.uIcc 0 x) 0 x := by
    have hb : iteratedDeriv (k+1) f y * (x-0)^(k+1) / (Nat.factorial (k+1) : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg (by simpa using pow_nonneg hx _))
        (by positivity)
    linarith
  refine ht.trans_eq ?_
  rw [taylor_within_apply, hk]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hz))
    (analytic_pow_smooth (-a) 0 j (by norm_num)) (by simp)]
  dsimp [f]
  rw [analytic_pow_iterated _ _ _ (by norm_num)]
  simp only [zero_add, add_zero, Real.one_rpow, mul_one, sub_zero, smul_eq_mul, analyticBinCoeff, div_eq_mul_inv]
  ring

private theorem analytic_pow_convex (a : ℝ) (ha : 0 < a) :
    ConvexOn ℝ (Set.Ioi (-1)) (fun x : ℝ => (1+x)^(-a)) := by
  let f : ℝ → ℝ := fun x => (1+x)^(-a)
  have hd (x : ℝ) (hx : -1 < x) : HasDerivAt f (-a*(1+x)^(-a-1)) x :=
    analytic_pow_deriv _ _ hx
  have hd' (x : ℝ) (hx : -1 < x) :
      HasDerivAt (deriv f) ((-a)*(-a-1)*(1+x)^(-a-1-1)) x := by
    have he : deriv f =ᶠ[nhds x] (fun y : ℝ => (-a)*(1+y)^(-a-1)) :=
      by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hd y hy).deriv
    simpa only [mul_assoc] using ((analytic_pow_deriv (-a-1) x hx).const_mul (-a)).congr_of_eventuallyEq he
  apply convexOn_of_deriv2_nonneg' (convex_Ioi (-1 : ℝ))
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd' x hx).differentiableAt.differentiableWithinAt)
  intro x hx
  change 0 ≤ deriv (deriv f) x
  rw [(hd' x hx).deriv]
  apply mul_nonneg _ (Real.rpow_nonneg (by linarith [show -1 < x from hx]) _)
  nlinarith

private theorem analytic_tangent (a m x : ℝ) (ha : 0 < a) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    (1+m)^(-a) + (-a*(1+m)^(-a-1))*(x-m) ≤ (1+x)^(-a) := by
  have h := analytic_pow_convex a ha
  have hm' : m ∈ Set.Ioi (-1 : ℝ) := by change -1 < m; linarith
  have hx' : x ∈ Set.Ioi (-1 : ℝ) := by change -1 < x; linarith
  have hd := analytic_pow_deriv (-a) m hm'
  rcases lt_trichotomy m x with hlt | heq | hgt
  · have hh := h.le_slope_of_hasDerivAt hm' hx' hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hh
    linarith
  · simp [heq]
  · have hh := h.slope_le_of_hasDerivAt hx' hm' hgt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hh
    linarith


private noncomputable def analyticZWeight (n j : ℕ) (z : ℝ) : ℝ :=
  z ^ ((n : ℝ) - 1 / 2 + (j : ℝ)) * (1 - z) ^ (4 * n)

private noncomputable def analyticVWeight (n j : ℕ) (v : ℝ) : ℝ :=
  v ^ (2 * (n : ℝ) - 3 / 2 + (j : ℝ)) * (1 - v) ^ (n - 1 - j)

private theorem analytic_Z_cont (n j : ℕ) (hn : 3 ≤ n) : Continuous (analyticZWeight n j) :=
  analytic_beta_continuous _ _ (by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) j])

private theorem analytic_V_cont (n j : ℕ) (hn : 3 ≤ n) : Continuous (analyticVWeight n j) :=
  analytic_beta_continuous _ _ (by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) j])

private theorem analytic_integrate_linear (s : Finset ℕ)
    (f₀ f₁ : ℝ → ℝ) (b : ℕ → ℝ → ℝ) (a₀ a₁ : ℝ) (a : ℕ → ℝ)
    (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hb : ∀ j ∈ s, Continuous (b j))
    (hle : ∀ x ∈ Set.Ioo (0 : ℝ) 1, a₀ * f₀ x + a₁ * f₁ x ≤ ∑ j ∈ s, a j * b j x) :
    a₀ * (∫ x in (0 : ℝ)..1, f₀ x) + a₁ * (∫ x in (0 : ℝ)..1, f₁ x) ≤
      ∑ j ∈ s, a j * (∫ x in (0 : ℝ)..1, b j x) := by
  have hl₀ := (hf₀.const_mul a₀).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hl₁ := (hf₁.const_mul a₁).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hbs (j : ℕ) (hj : j ∈ s) :=
    ((hb j hj).const_mul (a j)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hr : IntervalIntegrable (fun x => ∑ j ∈ s, a j * b j x) MeasureTheory.volume 0 1 :=
    (continuous_finsetSum s fun j hj => (hb j hj).const_mul (a j)).intervalIntegrable 0 1
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hl₀.add hl₁) hr hle
  rw [intervalIntegral.integral_add hl₀ hl₁, intervalIntegral.integral_finsetSum hbs] at h
  simpa only [intervalIntegral.integral_const_mul] using h

private theorem analytic_Z_monomial (n j : ℕ) (z : ℝ) (hz : 0 < z) :
    analyticZWeight n 0 z * z^j = analyticZWeight n j z := by
  unfold analyticZWeight
  simp only [Nat.cast_zero, add_zero]
  rw [← Real.rpow_natCast z j, mul_right_comm, ← Real.rpow_add hz]

private theorem analytic_V_monomial (n j : ℕ) (hj : j < n) (v : ℝ)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    analyticVWeight n 0 v * (v / (1-v))^j = analyticVWeight n j v := by
  have hq : n-1 = (n-1-j)+j := by omega
  have hd : (0 : ℝ) < 1-v := sub_pos.mpr hv.2
  unfold analyticVWeight
  simp only [Nat.cast_zero, add_zero, Nat.sub_zero]
  rw [div_pow, ← Real.rpow_natCast v j]
  have he : (1-v) ^ (n-1) = (1-v) ^ (n-1-j) * (1-v)^j := by
    nth_rw 1 [hq]
    rw [pow_add]
  rw [he, Real.rpow_add hv.1]
  field_simp [pow_ne_zero j hd.ne']
  <;> ring

private theorem analytic_affine_moments (n : ℕ) (hn : 3 ≤ n) (a : ℕ → ℝ)
    (a₀ a₁ : ℝ)
    (hle : ∀ x : ℝ, 0 ≤ x → a₀ + a₁*x ≤ ∑ j ∈ Finset.range n, a j * x^j) :
    a₀ + a₁ * T_moment n 1 ≤ ∑ j ∈ Finset.range n, a j * T_moment n j := by
  have hV (z : ℝ) (hz : 0 ≤ z) :
      a₀ * betaV_num n 0 + (a₁*(z/16)) * betaV_num n 1 ≤
        ∑ j ∈ Finset.range n, (a j * (z/16)^j) * betaV_num n j := by
    apply analytic_integrate_linear _ _ _ _ _ _ _
      (analytic_V_cont n 0 hn) (analytic_V_cont n 1 hn) (fun j _ => analytic_V_cont n j hn)
    intro v hv
    have hV0 : 0 ≤ analyticVWeight n 0 v := by
      unfold analyticVWeight
      exact mul_nonneg (Real.rpow_nonneg hv.1.le _) (pow_nonneg (sub_pos.mpr hv.2).le _)
    let r := v/(1-v)
    have hr : 0 ≤ r := div_nonneg hv.1.le (sub_pos.mpr hv.2).le
    have he := mul_le_mul_of_nonneg_left (hle ((z/16)*r) (by positivity)) hV0
    rw [mul_add, Finset.mul_sum] at he
    convert he using 1
    · rw [← analytic_V_monomial n 1 (by omega) v hv, pow_one]
      dsimp [r]; ring
    · apply Finset.sum_congr rfl
      intro j hj
      rw [← analytic_V_monomial n j (Finset.mem_range.mp hj) v hv, mul_pow]
      dsimp [r]
      ring
  have hZ :
      (a₀ * betaV_num n 0) * betaZ_num n 0 + (a₁/16 * betaV_num n 1) * betaZ_num n 1 ≤
        ∑ j ∈ Finset.range n, (a j / 16^j * betaV_num n j) * betaZ_num n j := by
    apply analytic_integrate_linear _ _ _ _ _ _ _
      (analytic_Z_cont n 0 hn) (analytic_Z_cont n 1 hn) (fun j _ => analytic_Z_cont n j hn)
    intro z hz
    have hZ0 : 0 ≤ analyticZWeight n 0 z := by
      unfold analyticZWeight
      exact mul_nonneg (Real.rpow_nonneg hz.1.le _) (pow_nonneg (sub_pos.mpr hz.2).le _)
    have he := mul_le_mul_of_nonneg_left (hV z hz.1.le) hZ0
    rw [mul_add, Finset.mul_sum] at he
    convert he using 1
    · rw [← analytic_Z_monomial n 1 z hz.1, pow_one]
      ring
    · apply Finset.sum_congr rfl
      intro j _
      rw [← analytic_Z_monomial n j z hz.1, div_pow]
      ring
  let z := betaZ_num n 0
  let v := betaV_num n 0
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 < z := analytic_beta_pos _ _ (by push_cast; linarith :
    0 ≤ (n : ℝ) - 1 / 2 + ((0 : ℕ) : ℝ))
  have hv : 0 < v := analytic_beta_pos _ _ (by push_cast; linarith :
    0 ≤ 2 * (n : ℝ) - 3 / 2 + ((0 : ℕ) : ℝ))
  have h := div_le_div_of_nonneg_right hZ (mul_pos hz hv).le
  rw [Finset.sum_div] at h
  convert h using 1
  · change a₀ + a₁ * (((16 : ℝ)^1)⁻¹ * (betaZ_num n 1 / z) * (betaV_num n 1 / v)) =
      (a₀*v*z + a₁/16 * betaV_num n 1 * betaZ_num n 1)/(z*v)
    simp only [pow_one]
    field_simp [hz.ne', hv.ne']
    <;> ring
  · apply Finset.sum_congr rfl
    intro j _
    change a j * (((16 : ℝ)^j)⁻¹ * (betaZ_num n j / z) * (betaV_num n j / v)) =
      (a j / 16^j * betaV_num n j * betaZ_num n j) / (z*v)
    field_simp [hz.ne', hv.ne']
    <;> ring

private theorem analytic_alt_lower (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    Real.exp (-((n : ℝ) - 1 / 2) * T_moment n 1) ≤
      ∑ j ∈ Finset.range n, (-1 : ℝ)^j * (analyticAbsBandTwo n j / analyticAbsBandTwo n 0) := by
  let a : ℝ := (n : ℝ) - 1 / 2
  let m : ℝ := T_moment n 1
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have hZ (j : ℕ) : 0 < betaZ_num n j := analytic_beta_pos _ _ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hV (j : ℕ) : 0 < betaV_num n j := analytic_beta_pos _ _ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hm : 0 ≤ m :=
    mul_nonneg (mul_nonneg (by positivity) (div_pos (hZ 1) (hZ 0)).le)
      (div_pos (hV 1) (hV 0)).le
  let d : ℝ := -a*(1+m)^(-a-1)
  let p (j : ℕ) := (-1 : ℝ)^j * analyticBinCoeff a j
  have hl (x : ℝ) (hx : 0 ≤ x) :
      (1+m)^(-a) - d*m + d*x ≤ ∑ j ∈ Finset.range n, p j * x^j := by
    have hh := (analytic_tangent a m x ha hm hx).trans (analytic_taylor_even a x n ha hx ho)
    convert hh using 1
    dsimp [d]
    ring
  have he := analytic_affine_moments n hn p ((1+m)^(-a) - d*m) d hl
  change (1+m)^(-a) - d*m + d*m ≤ _ at he
  rw [sub_add_cancel] at he
  have hlower : Real.exp (-a*m) ≤ (1+m)^(-a) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 1+m)]
    apply Real.exp_le_exp.mpr
    have hg := Real.log_le_sub_one_of_pos (show 0 < 1+m by linarith)
    have := mul_le_mul_of_nonpos_left hg (show -a ≤ 0 by linarith)
    nlinarith
  refine hlower.trans (he.trans_eq ?_)
  apply Finset.sum_congr rfl
  intro j hj
  have h := A8_beta_moment_identity_s2.1 n j hn (Finset.mem_range.mp hj)
  change analyticAbsBandTwo n j / analyticAbsBandTwo n 0 = analyticBinCoeff a j * T_moment n j at h
  rw [h]
  dsimp [p]
  ring

private theorem analytic_abs_band_alt (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    |analyticBand .s2 n| =
      analyticAbsBandTwo n 0 *
      (∑ j ∈ Finset.range n, (-1 : ℝ)^j * (analyticAbsBandTwo n j / analyticAbsBandTwo n 0)) := by
  let v : ℝ := (-1)^(5*n)
  have hv : |v| = 1 := by simp [v, abs_pow]
  let f : ℕ → ℝ := fun j => (R_rat .s2 n (5*n+j+1) (5*n+j) : ℝ)
  have he (j : ℕ) (hj : j ∈ Finset.range n) : v * f j = (-1 : ℝ)^j * analyticAbsBandTwo n j := by
    have hj' := Finset.mem_range.mp hj
    have hp : 0 < (-1 : ℝ)^(5*n+j) * f j := by
      exact ((A5_simple_pole_sum_and_sign .s2).2 n (5*n+j) (by omega)
        (by dsimp [Case.m1]; omega) (by dsimp [Case.m2]; omega)).2.2
    have habs : analyticAbsBandTwo n j = (-1 : ℝ)^(5*n+j) * f j := by
      change |f j| = _
      rw [← abs_of_pos hp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [habs, pow_add]
    dsimp [v]
    have he : (-1 : ℝ)^j * (-1)^j = 1 := by
      rw [← mul_pow]; norm_num
    calc
      _ = ((-1 : ℝ)^j * (-1)^j) * ((-1)^(5*n)*f j) := by rw [he, one_mul]
      _ = _ := by ring
  have hzero := (analytic_band_two_pos n 0 hn (by omega)).ne'
  have hs : v * analyticBand .s2 n =
      analyticAbsBandTwo n 0 *
        (∑ j ∈ Finset.range n, (-1 : ℝ)^j * (analyticAbsBandTwo n j / analyticAbsBandTwo n 0)) := by
    rw [analyticBand, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      change v * f j = _
      rw [he j hj]
      field_simp [hzero]
  have hnz : 0 < ∑ j ∈ Finset.range n, (-1 : ℝ)^j * (analyticAbsBandTwo n j / analyticAbsBandTwo n 0) :=
    (Real.exp_pos _).trans_le (analytic_alt_lower n hn ho)
  have hpos : 0 ≤ v * analyticBand .s2 n := by
    rw [hs]
    exact (mul_pos (analytic_band_two_pos n 0 hn (by omega)) hnz).le
  calc
    _ = |v * analyticBand .s2 n| := by rw [abs_mul, hv, one_mul]
    _ = _ := by rw [abs_of_nonneg hpos, hs]


/-- Blueprint `A9` (v2, Proposition 8, `s = 2`, odd `n ≥ 3`): Lower bound on the alternating
leading band via even-order Taylor and convexity, yielding `L_n ≠ 0` for large odd `n`. -/
theorem A9_leading_band_s2_odd :
    (∀ n : ℕ, 3 ≤ n → Odd n →
      Real.exp (-((n : ℝ) - 1 / 2) * T_moment n 1) ≤
        ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ j *
            (|(R_rat .s2 n (5 * n + j + 1) (5 * n + j) : ℝ)| /
              |(R_rat .s2 n (5 * n + 1) (5 * n) : ℝ)|)) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n → L_val .s2 n ≠ 0) := by
  refine ⟨analytic_alt_lower, ?_⟩
  obtain ⟨K, hK, hlower⟩ := analytic_R_base_lower .s2
  obtain ⟨C, hC⟩ := A8_beta_moment_identity_s2.2
  let D := max 0 C
  let L := Psi .s2 5 - 1/40
  let E := D / Real.log 2
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := le_max_left _ _
  have hE : 0 ≤ E := div_nonneg hD hlog2.le
  have hgap : Bstar_const .s2 < L := (N5_key_inequalities .s2).2
  have hev := analytic_band_dominance .s2 L (K+E) hgap
  apply Filter.eventually_atTop.mp
  change ∀ᶠ n : ℕ in Filter.atTop, Odd n → L_val .s2 n ≠ 0
  filter_upwards [hev, Filter.eventually_ge_atTop (3 : ℕ)] with n hEv hn ho
  apply hEv
  let Z : ℝ := (Nat.factorial n : ℝ)^Case.s2.M
  let a : ℝ := (n : ℝ)-1/2
  let m := T_moment n 1
  let S := ∑ j ∈ Finset.range n, (-1 : ℝ)^j * (analyticAbsBandTwo n j / analyticAbsBandTwo n 0)
  have hS : Real.exp (-a*m) ≤ S := analytic_alt_lower n hn ho
  have hS0 : 0 ≤ S := (Real.exp_pos _).le.trans hS
  have hcm : a*m ≤ (n : ℝ)/40 + D := by have h := (abs_le.mp (hC n hn)).2; dsimp [a,m]; linarith [le_max_right 0 C]
  have hb : Real.exp (-((n : ℝ)/40)) ≤ Real.exp D * S := by
    have he := (Real.exp_le_exp.mpr (show -(n : ℝ)/40 - D ≤ -a*m by linarith)).trans hS
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos D), mul_comm S] at he
    simpa [neg_div] using he
  have hP : Real.exp D ≤ ((n : ℝ)+2)^E := by
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log 2 ≤ Real.log ((n : ℝ)+2) :=
      Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h := mul_le_mul_of_nonneg_right hlog hE
    have he : Real.log 2 * E = D := by dsimp [E]; field_simp
    rwa [he] at h
  have hL : Real.exp ((n : ℝ)*Psi .s2 5) ≤ ((n : ℝ)+2)^K * (analyticAbsBandTwo n 0 / Z) := by
    simpa [analyticAbsBandTwo, Z, Case.m1] using hlower n (by omega)
  change Real.exp ((n : ℝ)*L) ≤ ((n : ℝ)+2)^(K+E) * (|analyticBand .s2 n| / Z)
  rw [analytic_abs_band_alt n hn ho, Real.rpow_add (by positivity)]
  have hex : Real.exp ((n : ℝ)*L) =
      Real.exp ((n : ℝ)*Psi .s2 5) * Real.exp (-((n : ℝ)/40)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [L]
    ring
  rw [hex]
  calc
    _ ≤ (((n : ℝ)+2)^K * (analyticAbsBandTwo n 0 / Z)) * (((n : ℝ)+2)^E * S) :=
      mul_le_mul hL (hb.trans (mul_le_mul_of_nonneg_right hP hS0)) (Real.exp_pos _).le
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (div_nonneg (analytic_band_two_pos n 0 hn (by omega)).le (by dsimp [Z]; positivity)))
    _ = _ := by dsimp [S]; ring

/-- Blueprint `A10` (v2, Propositions 7–8 combined): For all sufficiently large odd `n`,
`L_n(4⁻ˢ) ≠ 0` and `|g_n L_n(4⁻ˢ)| / (n!)^M ≤ (n + 2)^C e^{n A_s}`. -/
theorem A10_nonzero_and_analytic_upper (c : Case) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      L_val c n ≠ 0 ∧
      |(gcdCoeff c n : ℝ) * L_val c n| / ((Nat.factorial n : ℝ) ^ c.M) ≤
        ((n : ℝ) + 2) ^ C * Real.exp ((n : ℝ) * A_const c) := by
  obtain ⟨C, hC, hupper⟩ := A6_double_sum_upper_and_exchange c
  cases c
  · obtain ⟨N, hnz⟩ := A9_leading_band_s2_odd.2
    refine ⟨C, hC, max 1 N, fun n hn ho => ?_⟩
    exact ⟨hnz n (by omega) ho, (hupper n (by omega)).2.2.2.1⟩
  · obtain ⟨N, hnz⟩ := A7_leading_band_s3
    refine ⟨C, hC, max 1 N, fun n hn _ => ?_⟩
    exact ⟨hnz n (by omega), (hupper n (by omega)).2.2.2.1⟩

end CatalanIrrationality
