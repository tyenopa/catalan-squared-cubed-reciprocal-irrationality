import CatalanIrrationalityLean.Arithmetic
import CatalanIrrationalityLean.Analytic

/-!
# Blueprint §2.4: Assembly and main irrationality proof (`T1`–`T3`, v2 §6)
-/

namespace CatalanIrrationality

open scoped BigOperators Nat

/-- Blueprint `T1` (v2, §6 display identity): Integer linear form factorization
`q_n^{lin} ξ_s - p_n^{lin} = e^{-n E_s(n)} (g_n L_n(4⁻ˢ) / (n!)^M)`. -/
theorem T1_integer_linear_form_factorization (c : Case) (n : ℕ) (hn : 1 ≤ n) :
    (qLin c n : ℝ) * xi_sum c - (pLin c n : ℝ) =
      Real.exp (-(n : ℝ) * E_arith c n) *
        ((gcdCoeff c n : ℝ) * L_val c n / ((Nat.factorial n : ℝ) ^ c.M)) := by
  have hD4 := D4_denominators_integral c n hn
  have hcast : ∀ q : ℚ, q.den = 1 → (q.num : ℝ) = (q : ℝ) := by
    intro q hden
    rw [Rat.cast_def, hden]
    simp
  have hq : (qLin c n : ℝ) = (D_den c n : ℝ) * (Q_eval c n : ℝ) := by
    unfold qLin
    rw [hcast _ hD4.1]
    push_cast
    rfl
  have hp : (pLin c n : ℝ) = (D_den c n : ℝ) * (P_eval c n : ℝ) := by
    unfold pLin
    rw [hcast _ hD4.2]
    push_cast
    rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hg_pos : (0 : ℝ) < (gcdCoeff c n : ℝ) := by exact_mod_cast (B3_gcd_and_series c n hn).1
  have hD_pos : (0 : ℝ) < (D_den c n : ℝ) := by exact_mod_cast D_den_pos c n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) ^ c.M := by positivity
  have harg_pos : (0 : ℝ) < (gcdCoeff c n : ℝ) / (((Nat.factorial n : ℝ) ^ c.M) * (D_den c n : ℝ)) :=
    div_pos hg_pos (mul_pos hfac_pos hD_pos)
  have hexp : Real.exp (-(n : ℝ) * E_arith c n) =
      (((Nat.factorial n : ℝ) ^ c.M) * (D_den c n : ℝ)) / (gcdCoeff c n : ℝ) := by
    unfold E_arith
    have hmul : -(n : ℝ) * ((n : ℝ)⁻¹ *
        Real.log ((gcdCoeff c n : ℝ) / (((Nat.factorial n : ℝ) ^ c.M) * (D_den c n : ℝ)))) =
        -Real.log ((gcdCoeff c n : ℝ) / (((Nat.factorial n : ℝ) ^ c.M) * (D_den c n : ℝ))) := by
      rw [neg_mul, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [hmul, Real.exp_neg, Real.exp_log harg_pos, inv_div]
  rw [hq, hp, hexp]
  unfold L_val
  field_simp [hg_pos.ne', hfac_pos.ne']

/-- Blueprint `T2` (v2, §6 & Remark 6.1): Along an unbounded sequence of odd `n`,
the integer linear form `q_n^{lin} ξ_s - p_n^{lin}` is nonzero and exponentially small. -/
theorem T2_unbounded_odd_exponential_decay (c : Case) :
    ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 1 ≤ n ∧ Odd n ∧
      (qLin c n : ℝ) * xi_sum c - (pLin c n : ℝ) ≠ 0 ∧
      |(qLin c n : ℝ) * xi_sum c - (pLin c n : ℝ)| < δ := by
  intro δ hδ
  obtain ⟨C, hC, N1, hA10⟩ := A10_nonzero_and_analytic_upper c
  obtain ⟨ε, hε, hV8⟩ := V8_AVG_infinitely_many_good_odd c
  have hlim : Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) + 2) ^ C * Real.exp (-(n : ℝ) * ε))
      Filter.atTop (nhds 0) := by
    have hN : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C ε hε).comp hN
    have he := h0.const_mul (Real.exp (2 * ε))
    rw [mul_zero] at he
    refine he.congr fun n => ?_
    change Real.exp (2 * ε) * (((n : ℝ) + 2) ^ C * Real.exp (-ε * ((n : ℝ) + 2))) = _
    rw [← mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hev := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hδ))
  obtain ⟨N2, hN2⟩ := hev
  obtain ⟨n, hn_ge, hodd, hE_gt⟩ := hV8 (max 1 (max N1 N2))
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
  obtain ⟨hL_ne, hL_ub⟩ := hA10 n hnN1 hodd
  have hT1 := T1_integer_linear_form_factorization c n hn1
  have hg_pos : (0 : ℝ) < (gcdCoeff c n : ℝ) := by exact_mod_cast (B3_gcd_and_series c n hn1).1
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) ^ c.M := by positivity
  refine ⟨n, hn1, hodd, ?_, ?_⟩
  · rw [hT1]
    exact mul_ne_zero (Real.exp_pos _).ne' (div_ne_zero (mul_ne_zero hg_pos.ne' hL_ne) hfac_pos.ne')
  · rw [hT1, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hfac_pos]
    have hstep1 : Real.exp (-(n : ℝ) * E_arith c n) *
        (|(gcdCoeff c n : ℝ) * L_val c n| / (Nat.factorial n : ℝ) ^ c.M) ≤
        Real.exp (-(n : ℝ) * E_arith c n) * (((n : ℝ) + 2) ^ C * Real.exp ((n : ℝ) * A_const c)) :=
      mul_le_mul_of_nonneg_left hL_ub (Real.exp_pos _).le
    have hstep2 : Real.exp (-(n : ℝ) * E_arith c n) * (((n : ℝ) + 2) ^ C * Real.exp ((n : ℝ) * A_const c)) =
        ((n : ℝ) + 2) ^ C * Real.exp ((n : ℝ) * (A_const c - E_arith c n)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have hstep3 : ((n : ℝ) + 2) ^ C * Real.exp ((n : ℝ) * (A_const c - E_arith c n)) ≤
        ((n : ℝ) + 2) ^ C * Real.exp (-(n : ℝ) * ε) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact lt_of_le_of_lt (hstep1.trans (hstep2 ▸ hstep3)) (hN2 n hnN2)

/-- Blueprint `T3` (v2, Theorem 1): Irrationality of `ξ_s` and `S_s` for both `s = 2, 3`. -/
theorem T3_irrational_xi_and_S (c : Case) :
    Irrational (xi_sum c) ∧ Irrational (S_sum c) := by
  have hxi : Irrational (xi_sum c) := by
    rintro ⟨r, hr⟩
    have hd_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
    obtain ⟨n, _, _, hne, hlt⟩ :=
      T2_unbounded_odd_exponential_decay c ((r.den : ℝ)⁻¹) (inv_pos.mpr hd_pos)
    let k : ℤ := qLin c n * r.num - pLin c n * (r.den : ℤ)
    have hmul : (r.den : ℝ) * ((qLin c n : ℝ) * xi_sum c - (pLin c n : ℝ)) = (k : ℝ) := by
      rw [← hr, Rat.cast_def]
      dsimp only [k]
      push_cast
      field_simp [hd_pos.ne']
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hmul
      exact (mul_ne_zero hd_pos.ne' hne) hmul
    have hk_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have h1 : (1 : ℕ) ≤ k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk_ne)
      have h2 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using h2
    have hk_lt1 : |(k : ℝ)| < 1 := by
      rw [← hmul, abs_mul, abs_of_pos hd_pos]
      have := mul_lt_mul_of_pos_left hlt hd_pos
      rwa [mul_inv_cancel₀ hd_pos.ne'] at this
    linarith
  refine ⟨hxi, ?_⟩
  have hred := (B2_summable_and_reduction c).2.2
  cases c
  · rintro ⟨r, hr⟩
    apply hxi
    refine ⟨(15 * r - 4) / 12, ?_⟩
    push_cast
    rw [hr]
    linarith
  · rintro ⟨r, hr⟩
    apply hxi
    refine ⟨(63 * r + 8) / 72, ?_⟩
    push_cast
    rw [hr]
    linarith

end CatalanIrrationality
