import CatalanIrrationalityLean.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blueprint Appendix A: Elementary Chebyshev, Mertens, and odd logarithmic average (`M1`–`M3`)

Pure Mathlib path avoiding the Prime Number Theorem (`M4` is in `Arithmetic.lean`
after `V6`, `V7`, and `N5`).
-/

namespace CatalanIrrationality

open scoped BigOperators Nat

lemma theta_eq_sum_range_primes (x : ℝ) :
    Chebyshev.theta x =
      ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold Chebyshev.theta
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨Nat.lt_succ_of_le hle, hp⟩
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, Nat.lt_succ_iff.mp hlt⟩, hp⟩

/-- Blueprint `M1` (Appendix A): Elementary Chebyshev upper bound `ϑ(x) = O(x)`. -/
theorem M1_chebyshev_theta_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x ≤ C * x :=
  ⟨Real.log 4, Real.log_pos (by norm_num), fun x hx => Chebyshev.theta_le_log4_mul_x (by linarith)⟩

lemma log_eq_sum_multiplicity (M : ℕ) :
    ∀ m : ℕ, 0 < m → (∀ p : ℕ, Nat.Prime p → p ∣ m → p ≤ M) →
      Real.log (m : ℝ) =
        ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, (multiplicity p m : ℝ) * Real.log (p : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hfac
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.cast_one, Real.log_one]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have : Fact (Nat.Prime p) := ⟨hpr⟩
      have : multiplicity p 1 = 0 := multiplicity_eq_zero_of_not_dvd (by
        intro h; have := Nat.le_of_dvd one_pos h; have := hpr.two_le; omega)
      simp [this]
    · set q := m.minFac
      have hq : Nat.Prime q := Nat.minFac_prime hm1
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq_le : q ≤ M := hfac q hq hq_dvd
      set m' := m / q
      have hm_eq : q * m' = m := Nat.mul_div_cancel' hq_dvd
      have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hm_eq; omega
      have hm'_lt : m' < m := by
        have h2 := hq.two_le
        nlinarith
      have hfac' : ∀ p : ℕ, Nat.Prime p → p ∣ m' → p ≤ M := fun p hp hdvd =>
        hfac p hp (dvd_trans hdvd (by rw [← hm_eq]; exact dvd_mul_left m' q))
      have hih := ih m' hm'_lt hm'_pos hfac'
      have hlog : Real.log (m : ℝ) = Real.log (q : ℝ) + Real.log (m' : ℝ) := by
        rw [← hm_eq, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hq.pos.ne')
          (Nat.cast_ne_zero.mpr hm'_pos.ne')]
      rw [hlog, hih]
      have hq_mem : q ∈ (Finset.range (M + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le), hq⟩
      have hq_sum : Real.log (q : ℝ) =
          ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, (multiplicity p q : ℝ) * Real.log (p : ℝ) := by
        rw [Finset.sum_eq_single q]
        · have : Fact (Nat.Prime q) := ⟨hq⟩
          simp
        · intro p hp hpq
          have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have : Fact (Nat.Prime p) := ⟨hpr⟩
          have : Fact (Nat.Prime q) := ⟨hq⟩
          rw [multiplicity_primes hpq]; simp
        · intro h; exact absurd hq_mem h
      rw [hq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have : Fact (Nat.Prime p) := ⟨hpr⟩
      rw [← hm_eq, Nat.multiplicity_mul hq.pos.ne' hm'_pos.ne', Nat.cast_add, add_mul]

lemma log_factorial_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log (Nat.factorial N : ℝ) ∧
      Real.log (Nat.factorial N : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h0 : N = 0
    · subst h0; simp
    · have hN1 : 1 ≤ N := by omega
      obtain ⟨hlo, hhi⟩ := ih hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hfac_eq : Real.log (Nat.factorial (N + 1) : ℝ) =
          Real.log ((N + 1 : ℕ) : ℝ) + Real.log (Nat.factorial N : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hN1pos.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]
      have hstep_log : (N : ℝ) * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ)) ≤ 1 := by
        rw [← Real.log_div hN1pos.ne' hNpos.ne']
        have h1 : Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ ((N + 1 : ℕ) : ℝ) / (N : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hN1pos hNpos)
        have h2 : (N : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ) - 1) = 1 := by
          push_cast; field_simp; ring
        nlinarith
      have hlog_mono : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
        Real.log_le_log hNpos (by push_cast; linarith)
      constructor
      · rw [hfac_eq]
        push_cast at hstep_log ⊢
        linarith
      · rw [hfac_eq]
        push_cast at hlog_mono ⊢
        nlinarith

lemma geom_tail_le (p K : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.Ico 2 (K + 1), ((p : ℝ) ^ k)⁻¹ ≤ ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have htel : ∀ M : ℕ, 2 ≤ M →
      ((p : ℝ) - 1) * ∑ k ∈ Finset.Ico 2 M, ((p : ℝ) ^ k)⁻¹ =
        (p : ℝ)⁻¹ - ((p : ℝ) ^ (M - 1))⁻¹ := by
    intro M hM
    induction M with
    | zero => omega
    | succ M ih =>
      by_cases h2 : M = 1
      · subst h2; simp
      · have hM2 : 2 ≤ M := by omega
        rw [Finset.sum_Ico_succ_top hM2, mul_add, ih hM2]
        have hMsub : M = (M - 1) + 1 := by omega
        conv_rhs => rw [Nat.add_sub_cancel]
        rw [show ((p : ℝ) ^ M)⁻¹ = ((p : ℝ) ^ (M - 1) * (p : ℝ))⁻¹ by rw [← pow_succ, ← hMsub]]
        field_simp
        ring
  by_cases hK : K + 1 < 2
  · have : Finset.Ico 2 (K + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity
  · push Not at hK
    have h1 := htel (K + 1) hK
    have h2 : (0 : ℝ) ≤ ((p : ℝ) ^ (K + 1 - 1))⁻¹ := by positivity
    have h3 : ((p : ℝ) - 1) * ∑ k ∈ Finset.Ico 2 (K + 1), ((p : ℝ) ^ k)⁻¹ ≤ (p : ℝ)⁻¹ := by linarith
    have h4 : (p : ℝ) * (((p : ℝ) - 1) * ∑ k ∈ Finset.Ico 2 (K + 1), ((p : ℝ) ^ k)⁻¹) ≤ 1 := by
      calc (p : ℝ) * (((p : ℝ) - 1) * ∑ k ∈ Finset.Ico 2 (K + 1), ((p : ℝ) ^ k)⁻¹)
          ≤ (p : ℝ) * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h3 hp_pos.le
        _ = 1 := mul_inv_cancel₀ hp_pos.ne'
    rw [← one_div, le_div_iff₀ (mul_pos hp_pos hp1_pos)]
    linarith

lemma log_le_two_mul_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h1
  linarith

lemma summable_log_div_mul_pred :
    Summable (fun n : ℕ => if 2 ≤ n then Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) else 0) := by
  have hbase : Summable (fun n : ℕ => (4 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
  · split_ifs with hn
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_nonneg (Real.log_nonneg h1) (mul_nonneg (by linarith) (by linarith))
    · exact le_rfl
  · split_ifs with hn
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := log_le_two_mul_sqrt (n : ℝ) hn_pos
      have hpred : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
      have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
      rw [hrpow]
      have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos (by linarith)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      rw [div_le_iff₀ hden_pos]
      have hkey : 2 * Real.sqrt (n : ℝ) ≤ 4 * ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * ((n : ℝ) - 1)) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hstep : 4 * ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * ((n : ℝ) - 1)) =
            4 * ((n : ℝ) - 1) / Real.sqrt (n : ℝ) := by field_simp
        rw [hstep, le_div_iff₀ hsq_pos]
        nlinarith [hsq, hpred]
      linarith
    · positivity

lemma sum_log_div_p_mul_pred_bdd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ C := by
  refine ⟨∑' n : ℕ, (if 2 ≤ n then Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) else 0),
    tsum_nonneg (fun n => by
      split_ifs with hn
      · have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
      · exact le_rfl),
    fun N => ?_⟩
  calc ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      = ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          (if 2 ≤ p then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have h2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
        simp [h2]
    _ ≤ ∑' n : ℕ, (if 2 ≤ n then Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) else 0) :=
        Summable.sum_le_tsum _ (fun n _ => by
          split_ifs with hn
          · have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
          · exact le_rfl) summable_log_div_mul_pred

lemma sum_log_div_p_sq_bdd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) ^ 2) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := sum_log_div_p_mul_pred_bdd
  refine ⟨C, hC0, fun N => le_trans ?_ (hC N)⟩
  refine Finset.sum_le_sum fun p hp => ?_
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hden : (p : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left hlog (mul_pos (by linarith) (by linarith)) hden

/-- Blueprint `M2` (Appendix A, eq. (A.1)): Mertens' first estimate
`∑_{p ≤ x} (log p) / p = log x + O(1)` proved directly from Legendre's formula. -/
theorem M2_mertens_first :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
        Real.log x| ≤ C := by
  obtain ⟨C2, hC2_nn, hC2⟩ := sum_log_div_p_mul_pred_bdd
  refine ⟨2 + Real.log 4 + C2, fun x hx => ?_⟩
  set N : ℕ := Nat.floor x
  have hN2 : 2 ≤ N := (Nat.le_floor_iff (by linarith)).mpr hx
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  -- Step 1: |log x - log N| ≤ 1
  have hlog_x_N : |Real.log x - Real.log (N : ℝ)| ≤ 1 := by
    have hge : 0 ≤ Real.log x - Real.log (N : ℝ) := sub_nonneg.mpr (Real.log_le_log hN_pos hN_le_x)
    rw [abs_of_nonneg hge, ← Real.log_div (by linarith) hN_pos.ne']
    have h1 : Real.log (x / (N : ℝ)) ≤ x / (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hN_pos)
    have h2 : x / (N : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hN_pos]
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    linarith
  -- Step 2: Expand log(N!) via Legendre
  have hlog_fac : Real.log (Nat.factorial N : ℝ) =
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (multiplicity p (Nat.factorial N) : ℝ) * Real.log (p : ℝ) :=
    log_eq_sum_multiplicity N (Nat.factorial N) (Nat.factorial_pos N)
      (fun p hp hdvd => hp.dvd_factorial.mp hdvd)
  -- Split multiplicity p (N!) = N / p + higher powers
  have hsplit : ∀ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (multiplicity p (Nat.factorial N) : ℝ) =
        ((N / p : ℕ) : ℝ) + ∑ k ∈ Finset.Ico 2 (Nat.log p N + 1), ((N / p ^ k : ℕ) : ℝ) := by
    intro p hp
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_le_N : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    have : Fact (Nat.Prime p) := ⟨hpr⟩
    rw [multiplicity_factorial (b := Nat.log p N + 1) (Nat.lt_succ_self _)]
    have h1_le : 1 ≤ Nat.log p N := Nat.le_log_of_pow_le hpr.one_lt (by simpa using hp_le_N)
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < Nat.log p N + 1)]
    push_cast
    simp
  have hmain_sum : (N : ℝ) * (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
      Real.log (Nat.factorial N : ℝ) =
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        ((N : ℝ) / (p : ℝ) - ((N / p : ℕ) : ℝ)) * Real.log (p : ℝ)) -
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (∑ k ∈ Finset.Ico 2 (Nat.log p N + 1), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ)) := by
    rw [hlog_fac, Finset.mul_sum]
    have h1 : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (multiplicity p (Nat.factorial N) : ℝ) * Real.log (p : ℝ) =
        (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          (∑ k ∈ Finset.Ico 2 (Nat.log p N + 1), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hsplit p hp, add_mul]
    rw [h1, ← sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  -- Bound the two error sums
  have herr1_nn : 0 ≤ ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      ((N : ℝ) / (p : ℝ) - ((N / p : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hle : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self N p
    exact mul_nonneg (by linarith) (Real.log_nonneg (by exact_mod_cast hpr.one_le))
  have herr1_le : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      ((N : ℝ) / (p : ℝ) - ((N / p : ℕ) : ℝ)) * Real.log (p : ℝ) ≤ Real.log 4 * (N : ℝ) := by
    calc ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
            ((N : ℝ) / (p : ℝ) - ((N / p : ℕ) : ℝ)) * Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hlt : (N : ℝ) / (p : ℝ) - ((N / p : ℕ) : ℝ) ≤ 1 := by
            have h1 : N < (N / p + 1) * p := by
              have := Nat.lt_div_mul_add (a := N) hpr.pos; linarith
            have h2 : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast h1
            have h3 : (N : ℝ) / (p : ℝ) < ((N / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hp_pos).mpr h2
            linarith
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
          nlinarith
      _ = Chebyshev.theta (N : ℝ) := by rw [theta_eq_sum_range_primes, Nat.floor_natCast]
      _ ≤ Real.log 4 * (N : ℝ) := Chebyshev.theta_le_log4_mul_x hN_pos.le
  have herr2_nn : 0 ≤ ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (∑ k ∈ Finset.Ico 2 (Nat.log p N + 1), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
  have herr2_le : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (∑ k ∈ Finset.Ico 2 (Nat.log p N + 1), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
      (N : ℝ) * C2 := by
    calc ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
            (∑ k ∈ Finset.Ico 2 (Nat.log p N + 1), ((N / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
            ((N : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))⁻¹) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
          refine mul_le_mul_of_nonneg_right ?_ hlog_nn
          calc ∑ k ∈ Finset.Ico 2 (Nat.log p N + 1), ((N / p ^ k : ℕ) : ℝ)
              ≤ ∑ k ∈ Finset.Ico 2 (Nat.log p N + 1), (N : ℝ) * ((p : ℝ) ^ k)⁻¹ := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hpk : (0 : ℝ) < (p : ℝ) ^ k := by have := hpr.pos; positivity
                rw [← div_eq_mul_inv, le_div_iff₀ hpk]
                exact_mod_cast Nat.div_mul_le_self N (p ^ k)
            _ = (N : ℝ) * ∑ k ∈ Finset.Ico 2 (Nat.log p N + 1), ((p : ℝ) ^ k)⁻¹ := by
                rw [← Finset.mul_sum]
            _ ≤ (N : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))⁻¹ :=
                mul_le_mul_of_nonneg_left (geom_tail_le p (Nat.log p N) hpr.two_le) hN_pos.le
      _ = (N : ℝ) * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (N : ℝ) * C2 := mul_le_mul_of_nonneg_left (hC2 N) hN_pos.le
  -- Combine with Stirling bounds for log(N!)
  obtain ⟨hstir_lo, hstir_hi⟩ := log_factorial_bounds N (by omega)
  have hS_bound : |(∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
      Real.log (N : ℝ)| ≤ 1 + Real.log 4 + C2 := by
    rw [abs_le]
    have hmul_lo : -((1 + Real.log 4 + C2) * (N : ℝ)) ≤
        (N : ℝ) * ((∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
          Real.log (N : ℝ)) := by
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
    have hmul_hi : (N : ℝ) * ((∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
          Real.log (N : ℝ)) ≤ (1 + Real.log 4 + C2) * (N : ℝ) := by
      nlinarith
    constructor <;> nlinarith
  have htri : |(∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤
      |(∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)| +
        |Real.log x - Real.log (N : ℝ)| := by
    have h := abs_sub_le
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ))
      (Real.log (N : ℝ)) (Real.log x)
    rw [abs_sub_comm (Real.log (N : ℝ)) (Real.log x)] at h
    exact h
  linarith

/-! ### Helper lemmas for `M3_odd_logarithmic_average` -/

noncomputable def oddLogAvg (B : ℝ) (f : ℝ → ℝ) (X : ℕ) : ℝ :=
  (2 / Real.log (X : ℝ)) *
    ∑ n ∈ (Finset.Icc 1 X).filter Odd,
      ((n : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
          f ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)

noncomputable def indOpen (a b : ℝ) (x : ℝ) : ℝ :=
  if a < x ∧ x < b then 1 else 0

noncomputable def indPt (x0 : ℝ) (x : ℝ) : ℝ :=
  if x = x0 then 1 else 0

lemma oddLogAvg_add (B : ℝ) (f g : ℝ → ℝ) (X : ℕ) :
    oddLogAvg B (fun x => f x + g x) X = oddLogAvg B f X + oddLogAvg B g X := by
  unfold oddLogAvg
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => by ring

lemma oddLogAvg_smul (B c : ℝ) (f : ℝ → ℝ) (X : ℕ) :
    oddLogAvg B (fun x => c * f x) X = c * oddLogAvg B f X := by
  unfold oddLogAvg
  have h1 : ∀ n : ℕ, ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
      c * f ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) =
      c * ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
        f ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) := fun n => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  simp_rw [h1]
  have h2 : ∑ n ∈ (Finset.Icc 1 X).filter Odd,
      ((n : ℝ) ^ 2)⁻¹ * (c * ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
        f ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)) =
      c * ∑ n ∈ (Finset.Icc 1 X).filter Odd,
        ((n : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
          f ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  rw [h2]; ring

lemma oddLogAvg_sum {ι : Type*} (s : Finset ι) (B : ℝ) (F : ι → ℝ → ℝ) (X : ℕ) :
    oddLogAvg B (fun x => ∑ i ∈ s, F i x) X = ∑ i ∈ s, oddLogAvg B (F i) X := by
  classical
  induction s using Finset.induction with
  | empty => simp [oddLogAvg]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [oddLogAvg_add, ih]

lemma oddLogAvg_congr (B : ℝ) (f g : ℝ → ℝ) (X : ℕ)
    (hfg : ∀ x : ℝ, 0 < x → x ≤ B → f x = g x) :
    oddLogAvg B f X = oddLogAvg B g X := by
  unfold oddLogAvg
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hp_le : p ≤ Nat.floor (B * (n : ℝ)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hpn_pos : 0 < (p : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast hpr.pos) hn_pos
  have hpn_le : (p : ℝ) / (n : ℝ) ≤ B := by
    rw [div_le_iff₀ hn_pos]
    by_cases hBn : 0 ≤ B * (n : ℝ)
    · exact le_trans (by exact_mod_cast hp_le) (Nat.floor_le hBn)
    · have : Nat.floor (B * (n : ℝ)) = 0 := Nat.floor_of_nonpos (le_of_not_ge hBn)
      have := hpr.two_le; omega
  rw [hfg _ hpn_pos hpn_le]

lemma harmonic_sum_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, ((n : ℝ))⁻¹ ≤ Real.log (X : ℝ) + 1 := by
  induction X with
  | zero => omega
  | succ X ih =>
    by_cases h0 : X = 0
    · subst h0; simp
    · have hX1 : 1 ≤ X := by omega
      have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
      have hX1pos : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ X + 1)]
      have hstep : (((X + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((X + 1 : ℕ) : ℝ) - Real.log (X : ℝ) := by
        have h1 : Real.log ((X : ℝ) / ((X + 1 : ℕ) : ℝ)) ≤ (X : ℝ) / ((X + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hXpos hX1pos)
        rw [Real.log_div hXpos.ne' hX1pos.ne'] at h1
        have h2 : (X : ℝ) / ((X + 1 : ℕ) : ℝ) - 1 = -(((X + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hX1]

lemma odd_inv_sq_telescope (K1 K2 : ℕ) (h1 : 1 ≤ K1) (h12 : K1 ≤ K2) :
    ((2 * (K1 : ℝ) + 2)⁻¹ - (2 * (K2 : ℝ) + 2)⁻¹) / 2 ≤
      ∑ k ∈ Finset.Ico K1 K2, ((2 * (k : ℝ) + 1) ^ 2)⁻¹ ∧
    ∑ k ∈ Finset.Ico K1 K2, ((2 * (k : ℝ) + 1) ^ 2)⁻¹ ≤
      ((2 * (K1 : ℝ))⁻¹ - (2 * (K2 : ℝ))⁻¹) / 2 := by
  have hlo : ∑ k ∈ Finset.Ico K1 K2, (((2 * (k : ℝ) + 2)⁻¹ - (2 * ((k + 1 : ℕ) : ℝ) + 2)⁻¹) / 2) ≤
      ∑ k ∈ Finset.Ico K1 K2, ((2 * (k : ℝ) + 1) ^ 2)⁻¹ := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiff : ((2 * (k : ℝ) + 2)⁻¹ - (2 * ((k + 1 : ℕ) : ℝ) + 2)⁻¹) / 2 =
        ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 4))⁻¹ := by
      push_cast; field_simp; ring
    rw [hdiff]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hhi : ∑ k ∈ Finset.Ico K1 K2, ((2 * (k : ℝ) + 1) ^ 2)⁻¹ ≤
      ∑ k ∈ Finset.Ico K1 K2, (((2 * (k : ℝ))⁻¹ - (2 * ((k + 1 : ℕ) : ℝ))⁻¹) / 2) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans h1 (Finset.mem_Ico.mp hk).1
    have hdiff : ((2 * (k : ℝ))⁻¹ - (2 * ((k + 1 : ℕ) : ℝ))⁻¹) / 2 =
        ((2 * (k : ℝ)) * (2 * (k : ℝ) + 2))⁻¹ := by
      push_cast; field_simp; ring
    rw [hdiff]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have htel_gen : ∀ (f : ℕ → ℝ) (m : ℕ), K1 ≤ m →
      ∑ k ∈ Finset.Ico K1 m, (f k - f (k + 1)) = f K1 - f m := by
    intro f m hm
    induction m with
    | zero =>
      have : K1 = 0 := by omega
      subst this; simp
    | succ m ih =>
      by_cases hKm : K1 = m + 1
      · subst hKm; simp
      · have hle : K1 ≤ m := by omega
        rw [Finset.sum_Ico_succ_top hle, ih hle]; ring
  have htel1 : ∑ k ∈ Finset.Ico K1 K2, (((2 * (k : ℝ) + 2)⁻¹ - (2 * ((k + 1 : ℕ) : ℝ) + 2)⁻¹) / 2) =
      ((2 * (K1 : ℝ) + 2)⁻¹ - (2 * (K2 : ℝ) + 2)⁻¹) / 2 := by
    rw [← Finset.sum_div, htel_gen (fun k : ℕ => (2 * (k : ℝ) + 2)⁻¹) K2 h12]
  have htel2 : ∑ k ∈ Finset.Ico K1 K2, (((2 * (k : ℝ))⁻¹ - (2 * ((k + 1 : ℕ) : ℝ))⁻¹) / 2) =
      ((2 * (K1 : ℝ))⁻¹ - (2 * (K2 : ℝ))⁻¹) / 2 := by
    rw [← Finset.sum_div, htel_gen (fun k : ℕ => (2 * (k : ℝ))⁻¹) K2 h12]
  rw [htel1] at hlo
  rw [htel2] at hhi
  exact ⟨hlo, hhi⟩

open Classical in
lemma odd_sum_Ioo_eq_Ico (u v : ℝ) (hu : 3 ≤ u) (X : ℕ) (hvX : v ≤ (X : ℝ)) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Odd n ∧ u < (n : ℝ) ∧ (n : ℝ) < v), ((n : ℝ) ^ 2)⁻¹ =
      ∑ k ∈ Finset.Ico (Nat.floor ((u - 1) / 2) + 1) (Nat.ceil ((v - 1) / 2)),
        ((2 * (k : ℝ) + 1) ^ 2)⁻¹ := by
  symm
  refine Finset.sum_bij (fun k _ => 2 * k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    have h1 : (u - 1) / 2 < (k : ℝ) := (Nat.floor_lt (by linarith)).mp (Nat.lt_of_succ_le hk.1)
    have h2 : (k : ℝ) < (v - 1) / 2 := Nat.lt_ceil.mp hk.2
    have hn_gt_u : u < ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hn_lt_v : ((2 * k + 1 : ℕ) : ℝ) < v := by push_cast; linarith
    have hn_le_X : 2 * k + 1 ≤ X := by
      have : ((2 * k + 1 : ℕ) : ℝ) < (X : ℝ) := lt_of_lt_of_le hn_lt_v hvX
      exact le_of_lt (by exact_mod_cast this)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn_le_X⟩, ⟨k, rfl⟩, hn_gt_u, hn_lt_v⟩
  · intro k1 _ k2 _ heq; omega
  · intro n hn
    obtain ⟨_, ⟨k, rfl⟩, hu_lt, hv_lt⟩ := Finset.mem_filter.mp hn
    refine ⟨k, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
    · apply Nat.succ_le_of_lt
      exact (Nat.floor_lt (by linarith)).mpr (by push_cast at hu_lt; linarith)
    · exact Nat.lt_ceil.mpr (by push_cast at hv_lt; linarith)
  · intro k _; push_cast; rfl

open Classical in
lemma odd_sum_Ioo_approx (u v : ℝ) (hu : 3 ≤ u) (huv : u ≤ v) (X : ℕ) (hvX : v ≤ (X : ℝ)) :
    |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Odd n ∧ u < (n : ℝ) ∧ (n : ℝ) < v), ((n : ℝ) ^ 2)⁻¹) -
      (1 / 2) * (u⁻¹ - v⁻¹)| ≤ 5 / u ^ 2 := by
  rw [odd_sum_Ioo_eq_Ico u v hu X hvX]
  set K1 : ℕ := Nat.floor ((u - 1) / 2) + 1
  set K2 : ℕ := Nat.ceil ((v - 1) / 2)
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hK1_ge : 1 ≤ K1 := by omega
  have h2K1_lo : u - 1 < 2 * (K1 : ℝ) := by
    have : (u - 1) / 2 < (K1 : ℝ) := by
      have := Nat.lt_floor_add_one ((u - 1) / 2)
      simpa [K1, Nat.cast_add, Nat.cast_one] using this
    linarith
  have h2K1_hi : 2 * (K1 : ℝ) ≤ u + 1 := by
    have : (Nat.floor ((u - 1) / 2) : ℝ) ≤ (u - 1) / 2 := Nat.floor_le (by linarith)
    simp only [K1, Nat.cast_add, Nat.cast_one]
    linarith
  have h2K2_lo : v - 1 ≤ 2 * (K2 : ℝ) := by
    have : (v - 1) / 2 ≤ (K2 : ℝ) := Nat.le_ceil _
    linarith
  have h2K2_hi : 2 * (K2 : ℝ) < v + 1 := by
    have : (K2 : ℝ) < (v - 1) / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  by_cases h12 : K1 ≤ K2
  · obtain ⟨hlo, hhi⟩ := odd_inv_sq_telescope K1 K2 hK1_ge h12
    have hK1_pos : 0 < 2 * (K1 : ℝ) := by linarith
    have hK2_pos : 0 < 2 * (K2 : ℝ) := by linarith
    have hu1_ne : u - 1 ≠ 0 := by linarith
    have hu3_ne : u + 3 ≠ 0 := by linarith
    have hv1_ne : v - 1 ≠ 0 := by linarith
    have hv3_ne : v + 3 ≠ 0 := by linarith
    have h1a : (2 * (K1 : ℝ))⁻¹ - u⁻¹ ≤ 2 / u ^ 2 := by
      have : (2 * (K1 : ℝ))⁻¹ ≤ (u - 1)⁻¹ := inv_anti₀ (by linarith) h2K1_lo.le
      have hdiff : (u - 1)⁻¹ - u⁻¹ = 1 / (u * (u - 1)) := by field_simp; ring
      have hbound : 1 / (u * (u - 1)) ≤ 2 / u ^ 2 := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
      linarith
    have h1b : u⁻¹ - (2 * (K1 : ℝ) + 2)⁻¹ ≤ 3 / u ^ 2 := by
      have : (u + 3)⁻¹ ≤ (2 * (K1 : ℝ) + 2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      have hdiff : u⁻¹ - (u + 3)⁻¹ = 3 / (u * (u + 3)) := by field_simp; ring
      have hbound : 3 / (u * (u + 3)) ≤ 3 / u ^ 2 := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
      linarith
    have h2a : (2 * (K2 : ℝ))⁻¹ - v⁻¹ ≤ 2 / u ^ 2 := by
      have : (2 * (K2 : ℝ))⁻¹ ≤ (v - 1)⁻¹ := inv_anti₀ (by linarith) h2K2_lo
      have hdiff : (v - 1)⁻¹ - v⁻¹ = 1 / (v * (v - 1)) := by field_simp; ring
      have hbound : 1 / (v * (v - 1)) ≤ 2 / u ^ 2 := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
      linarith
    have h2b : v⁻¹ - (2 * (K2 : ℝ) + 2)⁻¹ ≤ 3 / u ^ 2 := by
      have : (v + 3)⁻¹ ≤ (2 * (K2 : ℝ) + 2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      have hdiff : v⁻¹ - (v + 3)⁻¹ = 3 / (v * (v + 3)) := by field_simp; ring
      have hbound : 3 / (v * (v + 3)) ≤ 3 / u ^ 2 := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
      linarith
    have h23 : 2 / u ^ 2 + 3 / u ^ 2 = 5 / u ^ 2 := by ring
    have h5nn : 0 ≤ 5 / u ^ 2 := by positivity
    have h2_mono : (2 * (K2 : ℝ) + 2)⁻¹ ≤ (2 * (K2 : ℝ))⁻¹ := inv_anti₀ hK2_pos (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · push Not at h12
    have hempty : Finset.Ico K1 K2 = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, zero_sub, abs_neg]
    have hvu : v - u < 2 := by
      have : (K2 : ℝ) + 1 ≤ (K1 : ℝ) := by exact_mod_cast h12
      linarith
    have hdiff : (1 / 2) * (u⁻¹ - v⁻¹) = (v - u) / (2 * u * v) := by field_simp
    rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma odd_inv_sq_all_le_two (X : ℕ) :
    ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ) ^ 2)⁻¹ ≤ 2 := by
  calc ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ) ^ 2)⁻¹
      ≤ ∑ n ∈ Finset.Icc 1 X, ((n : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 2 := by
        induction X with
        | zero => simp
        | succ X ih =>
          by_cases h0 : X = 0
          · subst h0; norm_num
          · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ X + 1)]
            -- Prove stronger bound ∑_{n=1}^X 1/n^2 ≤ 2 - 1/X
            have hstrong : ∀ m : ℕ, 1 ≤ m → ∑ n ∈ Finset.Icc 1 m, ((n : ℝ) ^ 2)⁻¹ ≤ 2 - ((m : ℝ))⁻¹ := by
              intro m hm
              induction m with
              | zero => omega
              | succ m ihm =>
                by_cases hm0 : m = 0
                · subst hm0; norm_num
                · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
                  have hm1 : 1 ≤ m := by omega
                  have h1 := ihm hm1
                  have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((m : ℝ))⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
                    have hpos1 : (0 : ℝ) < (m : ℝ) := by positivity
                    have hpos2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
                    have heq : ((m : ℝ))⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ = ((m : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ := by
                      push_cast; field_simp; ring
                    rw [heq]
                    exact inv_anti₀ (mul_pos hpos1 hpos2) (by push_cast; nlinarith)
                  linarith
            have := hstrong (X + 1) (by omega)
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ X + 1)] at this
            have : (0 : ℝ) ≤ ((X + 1 : ℕ) : ℝ)⁻¹ := by positivity
            linarith

open Classical in
lemma oddLogAvg_indOpen_tendsto (a b B : ℝ) (ha : 0 < a) (hab : a < b) (hbB : b ≤ B) :
    Filter.Tendsto (oddLogAvg B (indOpen a b)) Filter.atTop (nhds (b - a)) := by
  have hb : 0 < b := lt_trans ha hab
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  obtain ⟨CM, hCM⟩ := M2_mertens_first
  obtain ⟨Csq, hCsq_nn, hCsq⟩ := sum_log_div_p_sq_bdd
  set P0 : ℝ := max (3 * b) 2
  set C_small : ℝ := 2 * Chebyshev.theta P0
  set K_err : ℝ := 2 * (C_small + 5 * b ^ 2 * Csq + (b - a) / 2 * (|Real.log a| + 2 * |CM| +
    ∑ p ∈ (Finset.range (Nat.floor P0 + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
    (b / 2) * (Real.log (b / a) + 2 * |CM|) + 5 * b ^ 2 * Csq)
  have hlog_atTop : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv_zero : Filter.Tendsto (fun X : ℕ => K_err / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  rw [Metric.tendsto_atTop] at hdiv_zero ⊢
  intro ε hε
  obtain ⟨X1, hX1⟩ := hdiv_zero ε hε
  set X0 : ℕ := max X1 (max 3 (Nat.ceil (P0 / a) + 1))
  refine ⟨X0, fun X hX => ?_⟩
  have hX_ge_X1 : X1 ≤ X := by omega
  have hX_ge_3 : 3 ≤ X := by omega
  have hX_ge_P0a : P0 / a < (X : ℝ) := by
    have h1 : Nat.ceil (P0 / a) + 1 ≤ X := by omega
    have h2 : P0 / a ≤ (Nat.ceil (P0 / a) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (P0 / a) : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
    linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hP0_lt_aX : P0 < a * (X : ℝ) := by linarith [(div_lt_iff₀ ha).mp hX_ge_P0a]
  have h2_le_aX : 2 ≤ a * (X : ℝ) := le_trans (le_max_right _ _) hP0_lt_aX.le
  have h2_le_bX : 2 ≤ b * (X : ℝ) := le_trans h2_le_aX (by nlinarith)
  -- Swap the double sum
  have hswap :
      ∑ n ∈ (Finset.Icc 1 X).filter Odd,
        ((n : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
            indOpen a b ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) =
      ∑ p ∈ (Finset.range (Nat.floor (b * (X : ℝ)) + 1)).filter Nat.Prime,
        Real.log (p : ℝ) *
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Odd n ∧ (p : ℝ) / b < (n : ℝ) ∧ (n : ℝ) < (p : ℝ) / a),
            ((n : ℝ) ^ 2)⁻¹ := by
    have hLHS : ∑ n ∈ (Finset.Icc 1 X).filter Odd,
        ((n : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
            indOpen a b ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) =
        ∑ n ∈ (Finset.Icc 1 X).filter Odd,
          ∑ p ∈ (Finset.range (Nat.floor (b * (X : ℝ)) + 1)).filter Nat.Prime,
            if (p : ℝ) / b < (n : ℝ) ∧ (n : ℝ) < (p : ℝ) / a then
              ((n : ℝ) ^ 2)⁻¹ * Real.log (p : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [Finset.mul_sum]
      have hsub : ∀ p : ℕ, Nat.Prime p → a < (p : ℝ) / (n : ℝ) ∧ (p : ℝ) / (n : ℝ) < b →
          p ≤ Nat.floor (B * (n : ℝ)) ∧ p ≤ Nat.floor (b * (X : ℝ)) := by
        intro p _ ⟨_, hlt⟩
        have hp_lt_bn : (p : ℝ) < b * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlt
        have hp_lt_Bn : (p : ℝ) ≤ B * (n : ℝ) := le_trans hp_lt_bn.le (mul_le_mul_of_nonneg_right hbB hn_pos.le)
        have hp_lt_bX : (p : ℝ) ≤ b * (X : ℝ) := le_trans hp_lt_bn.le
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hnX) (by linarith))
        exact ⟨(Nat.le_floor_iff (by positivity)).mpr hp_lt_Bn,
          (Nat.le_floor_iff (by positivity)).mpr hp_lt_bX⟩
      have hiff : ∀ p : ℕ, (a < (p : ℝ) / (n : ℝ) ∧ (p : ℝ) / (n : ℝ) < b) ↔
          ((p : ℝ) / b < (n : ℝ) ∧ (n : ℝ) < (p : ℝ) / a) := fun p => by
        rw [lt_div_iff₀ hn_pos, div_lt_iff₀ hn_pos, div_lt_iff₀ hb, lt_div_iff₀ ha]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [Finset.sum_subset (s₂ := (Finset.range (max (Nat.floor (B * (n : ℝ))) (Nat.floor (b * (X : ℝ))) + 1)).filter Nat.Prime)]
      · symm
        rw [Finset.sum_subset (s₂ := (Finset.range (max (Nat.floor (B * (n : ℝ))) (Nat.floor (b * (X : ℝ))) + 1)).filter Nat.Prime)]
        · refine Finset.sum_congr rfl fun p _ => ?_
          unfold indOpen
          by_cases hc : a < (p : ℝ) / (n : ℝ) ∧ (p : ℝ) / (n : ℝ) < b
          · have hc' := (hiff p).mp hc
            simp [hc, hc']
          · have hc' : ¬((p : ℝ) / b < (n : ℝ) ∧ (n : ℝ) < (p : ℝ) / a) := mt (hiff p).mpr hc
            simp [hc, hc']
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
        · intro p hp hnot
          have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
          split_ifs with hcond
          · exfalso; apply hnot
            rw [← hiff p] at hcond
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub p hpr hcond).2), hpr⟩
          · rfl
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      · intro p hp hnot
        have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
        unfold indOpen
        split_ifs with hcond
        · exfalso; apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub p hpr hcond).1), hpr⟩
        · ring
    rw [hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : Odd n <;> by_cases h2 : (p : ℝ) / b < (n : ℝ) ∧ (n : ℝ) < (p : ℝ) / a <;> simp [h1, h2, mul_comm]
  -- Split the prime sum into 3 ranges: p ≤ P0, P0 < p ≤ aX, aX < p ≤ bX
  set S_all := (Finset.range (Nat.floor (b * (X : ℝ)) + 1)).filter Nat.Prime
  set S_small := (Finset.range (Nat.floor P0 + 1)).filter Nat.Prime
  set S_mid := ((Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime).filter (fun p => Nat.floor P0 < p)
  set S_hi := S_all.filter (fun p => Nat.floor (a * (X : ℝ)) < p)
  have hP0_le_aX_fl : Nat.floor P0 ≤ Nat.floor (a * (X : ℝ)) := Nat.floor_mono hP0_lt_aX.le
  have haX_le_bX_fl : Nat.floor (a * (X : ℝ)) ≤ Nat.floor (b * (X : ℝ)) := Nat.floor_mono (by nlinarith)
  have hpart : ∀ f : ℕ → ℝ, ∑ p ∈ S_all, f p =
      (∑ p ∈ S_small, f p) + (∑ p ∈ S_mid, f p) + (∑ p ∈ S_hi, f p) := by
    intro f
    have h1 : ∑ p ∈ S_all, f p =
        (∑ p ∈ S_all.filter (fun p => p ≤ Nat.floor (a * (X : ℝ))), f p) + (∑ p ∈ S_hi, f p) := by
      rw [← Finset.sum_filter_add_sum_filter_not S_all (fun p => p ≤ Nat.floor (a * (X : ℝ)))]
      congr 2; ext p; simp [S_hi]
    have h2 : S_all.filter (fun p => p ≤ Nat.floor (a * (X : ℝ))) =
        (Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime := by
      ext p; simp only [S_all, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hle⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hlt, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have h3 : ∑ p ∈ (Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime, f p =
        (∑ p ∈ S_small, f p) + (∑ p ∈ S_mid, f p) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        ((Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime) (fun p => p ≤ Nat.floor P0)]
      congr 1
      · congr 1; ext p; simp only [S_small, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, hp⟩, hle⟩; exact ⟨by omega, hp⟩
        · rintro ⟨hlt, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
      · congr 1; ext p; simp only [S_mid, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hlt, hp⟩, hnot⟩; exact ⟨⟨hlt, hp⟩, by omega⟩
        · rintro ⟨⟨hlt, hp⟩, hgt⟩; exact ⟨⟨hlt, hp⟩, by omega⟩
    rw [h1, h2, h3]
  set innerSum : ℕ → ℝ := fun p =>
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Odd n ∧ (p : ℝ) / b < (n : ℝ) ∧ (n : ℝ) < (p : ℝ) / a),
      ((n : ℝ) ^ 2)⁻¹
  -- Bound 1: S_small
  have hsmall_nn : 0 ≤ ∑ p ∈ S_small, Real.log (p : ℝ) * innerSum p :=
    Finset.sum_nonneg fun p hp => mul_nonneg
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hsmall_le : ∑ p ∈ S_small, Real.log (p : ℝ) * innerSum p ≤ C_small := by
    calc ∑ p ∈ S_small, Real.log (p : ℝ) * innerSum p
        ≤ ∑ p ∈ S_small, Real.log (p : ℝ) * 2 := by
          refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_
            (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
          calc innerSum p
              ≤ ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ) ^ 2)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
                  simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩) (fun _ _ _ => by positivity)
            _ ≤ 2 := odd_inv_sq_all_le_two X
      _ = 2 * ∑ p ∈ S_small, Real.log (p : ℝ) := by rw [← Finset.sum_mul, mul_comm]
      _ = C_small := by dsimp [C_small, S_small]; rw [theta_eq_sum_range_primes]
  -- Bound 2: S_mid main term + error
  have hmid_approx : |(∑ p ∈ S_mid, Real.log (p : ℝ) * innerSum p) -
      ((b - a) / 2) * (∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ))| ≤ 5 * b ^ 2 * Csq := by
    have hrew : ((b - a) / 2) * (∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ)) =
        ∑ p ∈ S_mid, Real.log (p : ℝ) * ((1 / 2) * (((p : ℝ) / b)⁻¹ - ((p : ℝ) / a)⁻¹)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
      field_simp
    rw [hrew, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ S_mid, (Real.log (p : ℝ) * innerSum p -
            Real.log (p : ℝ) * ((1 / 2) * (((p : ℝ) / b)⁻¹ - ((p : ℝ) / a)⁻¹)))|
        ≤ ∑ p ∈ S_mid, |Real.log (p : ℝ) * (innerSum p - (1 / 2) * (((p : ℝ) / b)⁻¹ - ((p : ℝ) / a)⁻¹))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
          rw [← mul_sub]
      _ ≤ ∑ p ∈ S_mid, Real.log (p : ℝ) * (5 * b ^ 2 / (p : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmem1 := Finset.mem_filter.mp hp
          have hmem0 := Finset.mem_filter.mp hmem1.1
          have hpr : Nat.Prime p := hmem0.2
          have hp_gt_P0 : P0 < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hmem1.2
          have hp_le_aX : (p : ℝ) ≤ a * (X : ℝ) :=
            le_trans (by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem0.1)))
              (Nat.floor_le (by positivity))
          have hu : 3 ≤ (p : ℝ) / b := by
            rw [le_div_iff₀ (by linarith)]
            have : 3 * b ≤ P0 := le_max_left _ _
            linarith
          have huv : (p : ℝ) / b ≤ (p : ℝ) / a :=
            div_le_div_of_nonneg_left (by exact_mod_cast hpr.pos.le) ha hab.le
          have hvX : (p : ℝ) / a ≤ (X : ℝ) := (div_le_iff₀ ha).mpr (by linarith)
          have happrox := odd_sum_Ioo_approx ((p : ℝ) / b) ((p : ℝ) / a) hu huv X hvX
          rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le))]
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by exact_mod_cast hpr.one_le))
          have h5 : 5 / ((p : ℝ) / b) ^ 2 = 5 * b ^ 2 / (p : ℝ) ^ 2 := by
            have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
            field_simp
          rw [← h5]
          exact happrox
      _ = 5 * b ^ 2 * ∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 5 * b ^ 2 * Csq := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ) ^ 2
              ≤ ∑ p ∈ (Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime,
                  Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun p hp _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (by positivity))
            _ ≤ Csq := hCsq _
  -- Bound 2b: ∑_{p ∈ S_mid} (log p) / p vs log X
  have hmid_mertens : |(∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ)) - Real.log (X : ℝ)| ≤
      |Real.log a| + 2 * |CM| + ∑ p ∈ S_small, Real.log (p : ℝ) / (p : ℝ) := by
    have hsum_eq : ∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ (Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
        (∑ p ∈ S_small, Real.log (p : ℝ) / (p : ℝ)) := by
      have h3 := Finset.sum_filter_add_sum_filter_not
        ((Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime) (fun p => p ≤ Nat.floor P0)
        (fun p => Real.log (p : ℝ) / (p : ℝ))
      have hs1 : ((Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime).filter (fun p => p ≤ Nat.floor P0) = S_small := by
        ext p; simp only [S_small, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, hp⟩, hle⟩; exact ⟨by omega, hp⟩
        · rintro ⟨hlt, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
      have hs2 : ((Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime).filter (fun p => ¬p ≤ Nat.floor P0) = S_mid := by
        ext p; simp only [S_mid, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hlt, hp⟩, hnot⟩; exact ⟨⟨hlt, hp⟩, by omega⟩
        · rintro ⟨⟨hlt, hp⟩, hgt⟩; exact ⟨⟨hlt, hp⟩, by omega⟩
      rw [hs1, hs2] at h3; linarith
    have hM := hCM (a * (X : ℝ)) h2_le_aX
    rw [Real.log_mul ha.ne' (by positivity)] at hM
    have hsm_nn : 0 ≤ ∑ p ∈ S_small, Real.log (p : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun p hp => div_nonneg
        (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (by positivity)
    rw [hsum_eq, abs_le]
    rw [abs_le] at hM
    have hCM_le : CM ≤ |CM| := le_abs_self CM
    have hloga_lo : -|Real.log a| ≤ Real.log a := neg_abs_le _
    have hloga_hi : Real.log a ≤ |Real.log a| := le_abs_self _
    have hCM_nn : 0 ≤ |CM| := abs_nonneg CM
    constructor <;> linarith
  -- Bound 3: S_hi
  have hhi_nn : 0 ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) * innerSum p :=
    Finset.sum_nonneg fun p hp => mul_nonneg
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hhi_le : ∑ p ∈ S_hi, Real.log (p : ℝ) * innerSum p ≤
      (b / 2) * (Real.log (b / a) + 2 * |CM|) + 5 * b ^ 2 * Csq := by
    have hinner_hi : ∀ p ∈ S_hi, innerSum p ≤ (b / 2) / (p : ℝ) + 5 * b ^ 2 / (p : ℝ) ^ 2 := by
      intro p hp
      have hmem1 := Finset.mem_filter.mp hp
      have hmem0 := Finset.mem_filter.mp hmem1.1
      have hpr : Nat.Prime p := hmem0.2
      have hp_gt_aX : a * (X : ℝ) < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hmem1.2
      have hp_gt_P0 : P0 < (p : ℝ) := lt_trans hP0_lt_aX hp_gt_aX
      have hp_le_bX : (p : ℝ) ≤ b * (X : ℝ) :=
        le_trans (by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem0.1)))
          (Nat.floor_le (by positivity))
      have hu : 3 ≤ (p : ℝ) / b := by
        rw [le_div_iff₀ (by linarith)]
        have : 3 * b ≤ P0 := le_max_left _ _
        linarith
      have hpb_le_X : (p : ℝ) / b ≤ (X : ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hsub_sum : innerSum p ≤
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Odd n ∧ (p : ℝ) / b < (n : ℝ) ∧ (n : ℝ) < (X : ℝ) + 1),
            ((n : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        refine ⟨hn.1, hn.2.1, hn.2.2.1, ?_⟩
        have : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hn.1.2
        linarith
      -- Actually even simpler: bound innerSum p by odd_sum_Ioo_approx with v = X + 1 and X' = X + 1!
      have hsub2 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Odd n ∧ (p : ℝ) / b < (n : ℝ) ∧ (n : ℝ) < (X : ℝ) + 1),
            ((n : ℝ) ^ 2)⁻¹ ≤
          ∑ n ∈ (Finset.Icc 1 (X + 1)).filter (fun n : ℕ => Odd n ∧ (p : ℝ) / b < (n : ℝ) ∧ (n : ℝ) < (X : ℝ) + 1),
            ((n : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩)
          (fun _ _ _ => by positivity)
      have happrox := odd_sum_Ioo_approx ((p : ℝ) / b) ((X : ℝ) + 1) hu (by linarith) (X + 1) (by push_cast; rfl)
      rw [abs_le] at happrox
      have h5 : 5 / ((p : ℝ) / b) ^ 2 = 5 * b ^ 2 / (p : ℝ) ^ 2 := by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        field_simp
      have hinv_le : (1 / 2) * (((p : ℝ) / b)⁻¹ - ((X : ℝ) + 1)⁻¹) ≤ (b / 2) / (p : ℝ) := by
        have : 0 ≤ ((X : ℝ) + 1)⁻¹ := by positivity
        have : (1 / 2) * ((p : ℝ) / b)⁻¹ = (b / 2) / (p : ℝ) := by field_simp
        linarith
      linarith
    have hhi_mertens : ∑ p ∈ S_hi, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (b / a) + 2 * |CM| := by
      have hsum_eq : ∑ p ∈ S_hi, Real.log (p : ℝ) / (p : ℝ) =
          (∑ p ∈ (Finset.range (Nat.floor (b * (X : ℝ)) + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
          (∑ p ∈ (Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) := by
        have h1 := Finset.sum_filter_add_sum_filter_not S_all (fun p => p ≤ Nat.floor (a * (X : ℝ)))
          (fun p => Real.log (p : ℝ) / (p : ℝ))
        have hs1 : S_all.filter (fun p => p ≤ Nat.floor (a * (X : ℝ))) =
            (Finset.range (Nat.floor (a * (X : ℝ)) + 1)).filter Nat.Prime := by
          ext p; simp only [S_all, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨⟨_, hp⟩, hle⟩; exact ⟨by omega, hp⟩
          · rintro ⟨hlt, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
        have hs2 : S_all.filter (fun p => ¬p ≤ Nat.floor (a * (X : ℝ))) = S_hi := by
          ext p; simp only [S_hi, Finset.mem_filter]
          constructor
          · rintro ⟨hm, hnot⟩; exact ⟨hm, by omega⟩
          · rintro ⟨hm, hgt⟩; exact ⟨hm, by omega⟩
        rw [hs1, hs2] at h1; linarith
      have hMb := hCM (b * (X : ℝ)) h2_le_bX
      have hMa := hCM (a * (X : ℝ)) h2_le_aX
      rw [abs_le] at hMb hMa
      rw [hsum_eq, Real.log_div (by linarith) ha.ne']
      rw [Real.log_mul (by linarith) (by positivity)] at hMb
      rw [Real.log_mul ha.ne' (by positivity)] at hMa
      have : CM ≤ |CM| := le_abs_self CM
      linarith
    calc ∑ p ∈ S_hi, Real.log (p : ℝ) * innerSum p
        ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) * ((b / 2) / (p : ℝ) + 5 * b ^ 2 / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hinner_hi p hp)
            (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le))
      _ = (b / 2) * (∑ p ∈ S_hi, Real.log (p : ℝ) / (p : ℝ)) +
          5 * b ^ 2 * (∑ p ∈ S_hi, Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (b / 2) * (Real.log (b / a) + 2 * |CM|) + 5 * b ^ 2 * Csq := by
          refine add_le_add (mul_le_mul_of_nonneg_left hhi_mertens (by linarith)) ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ p ∈ S_hi, Real.log (p : ℝ) / (p : ℝ) ^ 2
              ≤ ∑ p ∈ S_all, Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun p hp _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (by positivity))
            _ ≤ Csq := hCsq _
  -- Assemble final bound |oddLogAvg B (indOpen a b) X - (b - a)| ≤ K_err / log X < ε
  have hfinal : |oddLogAvg B (indOpen a b) X - (b - a)| ≤ K_err / Real.log (X : ℝ) := by
    unfold oddLogAvg
    rw [hswap, hpart (fun p => Real.log (p : ℝ) * innerSum p)]
    have hrew : (2 / Real.log (X : ℝ)) *
        ((∑ p ∈ S_small, Real.log (p : ℝ) * innerSum p) +
         (∑ p ∈ S_mid, Real.log (p : ℝ) * innerSum p) +
         (∑ p ∈ S_hi, Real.log (p : ℝ) * innerSum p)) - (b - a) =
        (2 / Real.log (X : ℝ)) *
          ((∑ p ∈ S_small, Real.log (p : ℝ) * innerSum p) +
           ((∑ p ∈ S_mid, Real.log (p : ℝ) * innerSum p) - ((b - a) / 2) * (∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ))) +
           ((b - a) / 2) * ((∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ)) - Real.log (X : ℝ)) +
           (∑ p ∈ S_hi, Real.log (p : ℝ) * innerSum p)) := by
      field_simp; ring
    rw [hrew, abs_mul, abs_of_pos (div_pos (by norm_num) hlogX_pos)]
    have htri : |(∑ p ∈ S_small, Real.log (p : ℝ) * innerSum p) +
         ((∑ p ∈ S_mid, Real.log (p : ℝ) * innerSum p) - ((b - a) / 2) * (∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ))) +
         ((b - a) / 2) * ((∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ)) - Real.log (X : ℝ)) +
         (∑ p ∈ S_hi, Real.log (p : ℝ) * innerSum p)| ≤ K_err / 2 := by
      have h1 : |∑ p ∈ S_small, Real.log (p : ℝ) * innerSum p| ≤ C_small := by
        rw [abs_of_nonneg hsmall_nn]; exact hsmall_le
      have h2 : |((b - a) / 2) * ((∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ)) - Real.log (X : ℝ))| ≤
          ((b - a) / 2) * (|Real.log a| + 2 * |CM| + ∑ p ∈ S_small, Real.log (p : ℝ) / (p : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hmid_mertens (by linarith)
      have h3 : |∑ p ∈ S_hi, Real.log (p : ℝ) * innerSum p| ≤
          (b / 2) * (Real.log (b / a) + 2 * |CM|) + 5 * b ^ 2 * Csq := by
        rw [abs_of_nonneg hhi_nn]; exact hhi_le
      have h4 := abs_add_le ((∑ p ∈ S_small, Real.log (p : ℝ) * innerSum p) +
         ((∑ p ∈ S_mid, Real.log (p : ℝ) * innerSum p) - ((b - a) / 2) * (∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ))) +
         ((b - a) / 2) * ((∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ)) - Real.log (X : ℝ)))
         (∑ p ∈ S_hi, Real.log (p : ℝ) * innerSum p)
      have h5 := abs_add_le ((∑ p ∈ S_small, Real.log (p : ℝ) * innerSum p) +
         ((∑ p ∈ S_mid, Real.log (p : ℝ) * innerSum p) - ((b - a) / 2) * (∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ))))
         (((b - a) / 2) * ((∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ)) - Real.log (X : ℝ)))
      have h6 := abs_add_le (∑ p ∈ S_small, Real.log (p : ℝ) * innerSum p)
         ((∑ p ∈ S_mid, Real.log (p : ℝ) * innerSum p) - ((b - a) / 2) * (∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ)))
      have hK_def : K_err / 2 = C_small + 5 * b ^ 2 * Csq + (b - a) / 2 * (|Real.log a| + 2 * |CM| +
        ∑ p ∈ S_small, Real.log (p : ℝ) / (p : ℝ)) +
        (b / 2) * (Real.log (b / a) + 2 * |CM|) + 5 * b ^ 2 * Csq := by ring
      linarith
    calc (2 / Real.log (X : ℝ)) * _ ≤ (2 / Real.log (X : ℝ)) * (K_err / 2) :=
          mul_le_mul_of_nonneg_left htri (div_nonneg (by norm_num) hlogX_pos.le)
      _ = K_err / Real.log (X : ℝ) := by ring
  have hX1_bound := hX1 X hX_ge_X1
  rw [Real.dist_eq, sub_zero] at hX1_bound
  rw [Real.dist_eq]
  have hK_nn : 0 ≤ K_err / Real.log (X : ℝ) := le_trans (abs_nonneg _) hfinal
  rw [abs_of_nonneg hK_nn] at hX1_bound
  linarith

open Classical in
lemma oddLogAvg_indPt_tendsto (x0 B : ℝ) (hx0 : 0 < x0) (hB : 0 < B) :
    Filter.Tendsto (oddLogAvg B (indPt x0)) Filter.atTop (nhds 0) := by
  obtain ⟨Csq, hCsq_nn, hCsq⟩ := sum_log_div_p_sq_bdd
  have hlog_atTop : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv_zero : Filter.Tendsto (fun X : ℕ => (2 * x0 ^ 2 * Csq) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  rw [Metric.tendsto_atTop] at hdiv_zero ⊢
  intro ε hε
  obtain ⟨X1, hX1⟩ := hdiv_zero ε hε
  refine ⟨max X1 3, fun X hX => ?_⟩
  have hX_ge_X1 : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge_3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hsum_nn : 0 ≤ oddLogAvg B (indPt x0) X := by
    unfold oddLogAvg indPt
    refine mul_nonneg (div_nonneg (by norm_num) hlogX_pos.le) (Finset.sum_nonneg fun n _ => ?_)
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => ?_)
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    split_ifs <;> positivity
  have hsum_le : oddLogAvg B (indPt x0) X ≤ (2 * x0 ^ 2 * Csq) / Real.log (X : ℝ) := by
    unfold oddLogAvg
    have hdouble :
        ∑ n ∈ (Finset.Icc 1 X).filter Odd,
          ((n : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
              indPt x0 ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) ≤
        x0 ^ 2 * Csq := by
      have hle1 : ∑ n ∈ (Finset.Icc 1 X).filter Odd,
          ((n : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
              indPt x0 ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) ≤
          ∑ n ∈ (Finset.Icc 1 X).filter Odd,
            ∑ p ∈ (Finset.range (Nat.floor (B * (X : ℝ)) + 1)).filter Nat.Prime,
              if (p : ℝ) / (n : ℝ) = x0 then x0 ^ 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) else 0 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [Finset.mul_sum]
        calc ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
                ((n : ℝ) ^ 2)⁻¹ * (indPt x0 ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ))
            ≤ ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
                if (p : ℝ) / (n : ℝ) = x0 then x0 ^ 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) else 0 := by
              refine Finset.sum_le_sum fun p hp => ?_
              unfold indPt
              split_ifs with heq
              · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
                have hn_eq : (n : ℝ) = (p : ℝ) / x0 := by
                  rw [eq_div_iff hx0.ne']; linarith [(div_eq_iff hn_pos.ne').mp heq]
                exact le_of_eq (by rw [hn_eq, div_pow, inv_div]; ring)
              · simp
          _ ≤ ∑ p ∈ (Finset.range (Nat.floor (B * (X : ℝ)) + 1)).filter Nat.Prime,
                if (p : ℝ) / (n : ℝ) = x0 then x0 ^ 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
              · intro p hp
                simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
                have : Nat.floor (B * (n : ℝ)) ≤ Nat.floor (B * (X : ℝ)) :=
                  Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hnX) hB.le)
                exact ⟨by omega, hp.2⟩
              · have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
                split_ifs <;> positivity
      rw [Finset.sum_comm] at hle1
      calc _ ≤ ∑ p ∈ (Finset.range (Nat.floor (B * (X : ℝ)) + 1)).filter Nat.Prime,
              ∑ n ∈ (Finset.Icc 1 X).filter Odd,
                if (p : ℝ) / (n : ℝ) = x0 then x0 ^ 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) else 0 := hle1
        _ ≤ ∑ p ∈ (Finset.range (Nat.floor (B * (X : ℝ)) + 1)).filter Nat.Prime,
              x0 ^ 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
            rw [← Finset.sum_filter]
            have hcard : (((Finset.Icc 1 X).filter Odd).filter (fun n : ℕ => (p : ℝ) / (n : ℝ) = x0)).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun n1 hn1 n2 hn2 => ?_
              have h1 := (Finset.mem_filter.mp hn1).2
              have h2 := (Finset.mem_filter.mp hn2).2
              have hn1_pos : (0 : ℝ) < (n1 : ℝ) := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1).1; positivity
              have hn2_pos : (0 : ℝ) < (n2 : ℝ) := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).1).1; positivity
              have hEq : (n1 : ℝ) = (n2 : ℝ) := by
                have e1 : (p : ℝ) = x0 * (n1 : ℝ) := (div_eq_iff hn1_pos.ne').mp h1
                have e2 : (p : ℝ) = x0 * (n2 : ℝ) := (div_eq_iff hn2_pos.ne').mp h2
                exact mul_left_cancel₀ hx0.ne' (e1.symm.trans e2)
              exact_mod_cast hEq
            rw [Finset.sum_const, nsmul_eq_mul]
            have hc1 : ((((Finset.Icc 1 X).filter Odd).filter (fun n : ℕ => (p : ℝ) / (n : ℝ) = x0)).card : ℝ) ≤ 1 := by
              exact_mod_cast hcard
            have hval_nn : 0 ≤ x0 ^ 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by positivity
            nlinarith
        _ = x0 ^ 2 * ∑ p ∈ (Finset.range (Nat.floor (B * (X : ℝ)) + 1)).filter Nat.Prime,
              Real.log (p : ℝ) / (p : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ x0 ^ 2 * Csq := mul_le_mul_of_nonneg_left (hCsq _) (by positivity)
    calc (2 / Real.log (X : ℝ)) * _ ≤ (2 / Real.log (X : ℝ)) * (x0 ^ 2 * Csq) :=
          mul_le_mul_of_nonneg_left hdouble (div_nonneg (by norm_num) hlogX_pos.le)
      _ = (2 * x0 ^ 2 * Csq) / Real.log (X : ℝ) := by ring
  have hX1_bound := hX1 X hX_ge_X1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hX1_bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
  linarith

lemma list_pairwise_lt_get {l : List ℝ} (hl : l.Pairwise (· < ·)) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i < j) : l[i] < l[j] :=
  List.pairwise_iff_getElem.mp hl i j hi hj hij

lemma interval_partition_sum (h : ℝ → ℝ) (η B : ℝ) (hη : 0 < η) (hB : 0 < B) (pts : List ℝ)
    (hpair : pts.Pairwise (· < ·))
    (hhead : pts.head? = some η) (hlast : pts.getLast? = some B)
    (hconst : ∀ i : ℕ, (hi : i + 1 < pts.length) →
      ∃ v : ℝ, ∀ x : ℝ, pts[i] < x → x < pts[i + 1] → h x = v) :
    IntervalIntegrable h MeasureTheory.volume η B ∧
    Filter.Tendsto
      (oddLogAvg B (fun x => if η ≤ x ∧ x ≤ B then h x else 0))
      Filter.atTop
      (nhds (∫ x in η..B, h x)) := by
  have hlen_pos : 0 < pts.length := by
    cases pts with
    | nil => simp at hhead
    | cons _ _ => simp
  have hpts0 : pts[0] = η := by
    cases pts with
    | nil => simp at hhead
    | cons a t => simp at hhead; exact hhead
  have hptslast : pts[pts.length - 1] = B := by
    have hne : pts ≠ [] := List.ne_nil_of_length_pos hlen_pos
    rw [List.getLast?_eq_some_getLast hne] at hlast
    have := Option.some.inj hlast
    rw [← this, List.getLast_eq_getElem]
  have hη_pos_or : ∀ i : ℕ, (hi : i < pts.length) → η ≤ pts[i] ∧ pts[i] ≤ B := by
    intro i hi
    constructor
    · by_cases hi0 : i = 0
      · subst hi0; rw [hpts0]
      · rw [← hpts0]; exact (list_pairwise_lt_get hpair hlen_pos hi (by omega)).le
    · by_cases hil : i = pts.length - 1
      · subst hil; rw [hptslast]
      · rw [← hptslast]; exact (list_pairwise_lt_get hpair hi (by omega) (by omega)).le
  classical
  let v : ℕ → ℝ := fun i =>
    if hi : i + 1 < pts.length then Classical.choose (hconst i hi) else 0
  have hv_spec : ∀ i : ℕ, (hi : i + 1 < pts.length) →
      ∀ x : ℝ, pts[i] < x → x < pts[i + 1] → h x = v i := by
    intro i hi
    simp only [v, dif_pos hi]
    exact Classical.choose_spec (hconst i hi)
  let a : ℕ → ℝ := fun i => if hi : i < pts.length then pts[i] else B
  have ha_eq : ∀ i : ℕ, (hi : i < pts.length) → a i = pts[i] := fun i hi => dif_pos hi
  have ha0 : a 0 = η := by rw [ha_eq 0 hlen_pos, hpts0]
  have halast : a (pts.length - 1) = B := by rw [ha_eq (pts.length - 1) (by omega), hptslast]
  have hint_sub : ∀ i ∈ Finset.range (pts.length - 1),
      IntervalIntegrable h MeasureTheory.volume (a i) (a (i + 1)) ∧
      (∫ x in a i..a (i + 1), h x) = v i * (a (i + 1) - a i) := by
    intro i hi
    have hi_lt : i + 1 < pts.length := by
      have := Finset.mem_range.mp hi; omega
    have hi0 : i < pts.length := by omega
    rw [ha_eq i hi0, ha_eq (i + 1) hi_lt]
    have hlt : pts[i] < pts[i + 1] := list_pairwise_lt_get hpair hi0 hi_lt (by omega)
    have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc pts[i] pts[i + 1] → h x = v i := by
      have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ pts[i + 1] := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with x hx hmem
      rw [Set.uIoc_of_le hlt.le] at hmem
      exact hv_spec i hi_lt x hmem.1 (lt_of_le_of_ne hmem.2 hx)
    have hint_c : MeasureTheory.IntegrableOn (fun _ : ℝ => v i) (Set.Ioc pts[i] pts[i + 1]) MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp intervalIntegrable_const
    have hae_Ioc : (fun _ : ℝ => v i) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc pts[i] pts[i + 1])] h := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ pts[i + 1] := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with x hx hmem
      exact (hv_spec i hi_lt x hmem.1 (lt_of_le_of_ne hmem.2 hx)).symm
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr (hint_c.congr hae_Ioc), ?_⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hint_ind : ∀ k : ℕ, k ≤ pts.length - 1 →
      IntervalIntegrable h MeasureTheory.volume (a 0) (a k) ∧
      (∫ x in a 0..a k, h x) = ∑ i ∈ Finset.range k, v i * (a (i + 1) - a i) := by
    intro k hk
    induction k with
    | zero => simp [IntervalIntegrable.refl]
    | succ k ih =>
      obtain ⟨hint_k, heq_k⟩ := ih (by omega)
      obtain ⟨hint_step, heq_step⟩ := hint_sub k (Finset.mem_range.mpr (by omega))
      refine ⟨hint_k.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_k hint_step, heq_k, heq_step,
        Finset.sum_range_succ]
  obtain ⟨hint_all, hint_eq⟩ := hint_ind (pts.length - 1) le_rfl
  rw [ha0, halast] at hint_all hint_eq
  refine ⟨hint_all, ?_⟩
  -- Pointwise decomposition on (0, B]
  have hdecomp : ∀ x : ℝ, (if η ≤ x ∧ x ≤ B then h x else 0) =
      (∑ i ∈ Finset.range (pts.length - 1), v i * indOpen (a i) (a (i + 1)) x) +
      (∑ j ∈ Finset.range pts.length, h (a j) * indPt (a j) x) := by
    intro x
    by_cases hmem : η ≤ x ∧ x ≤ B
    · rw [if_pos hmem]
      by_cases hex : ∃ j ∈ Finset.range pts.length, x = a j
      · obtain ⟨j, hj, hxj⟩ := hex
        have hj_lt : j < pts.length := Finset.mem_range.mp hj
        have hsum1 : ∑ i ∈ Finset.range (pts.length - 1), v i * indOpen (a i) (a (i + 1)) x = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi_lt : i + 1 < pts.length := by have := Finset.mem_range.mp hi; omega
          have hi0 : i < pts.length := by omega
          unfold indOpen
          rw [if_neg]
          · ring
          · rintro ⟨h1, h2⟩
            rw [hxj] at h1 h2
            rw [ha_eq i hi0, ha_eq j hj_lt] at h1
            rw [ha_eq j hj_lt, ha_eq (i + 1) hi_lt] at h2
            have hij : i < j := by
              by_contra hle
              push Not at hle
              rcases eq_or_lt_of_le hle with rfl | hlt
              · linarith
              · linarith [list_pairwise_lt_get hpair hj_lt hi0 hlt]
            have hji : j < i + 1 := by
              by_contra hle
              push Not at hle
              rcases eq_or_lt_of_le hle with rfl | hlt
              · linarith
              · linarith [list_pairwise_lt_get hpair hi_lt hj_lt hlt]
            omega
        have hsum2 : ∑ k ∈ Finset.range pts.length, h (a k) * indPt (a k) x = h x := by
          rw [Finset.sum_eq_single j]
          · unfold indPt; rw [if_pos hxj, mul_one, hxj]
          · intro k hk hkj
            have hk_lt : k < pts.length := Finset.mem_range.mp hk
            unfold indPt
            rw [if_neg]
            · ring
            · intro hxk
              have heq_ak : pts[j] = pts[k] := by
                rw [← ha_eq j hj_lt, ← ha_eq k hk_lt, ← hxj, hxk]
              rcases lt_trichotomy j k with hlt | rfl | hgt
              · linarith [list_pairwise_lt_get hpair hj_lt hk_lt hlt]
              · exact hkj rfl
              · linarith [list_pairwise_lt_get hpair hk_lt hj_lt hgt]
          · intro hnot; exact absurd hj hnot
        rw [hsum1, hsum2, zero_add]
      · push Not at hex
        have hsum2 : ∑ j ∈ Finset.range pts.length, h (a j) * indPt (a j) x = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          unfold indPt; rw [if_neg (hex j hj)]; ring
        -- Find unique i with a i < x < a (i + 1)
        set S_lt := (Finset.range pts.length).filter (fun k => a k < x)
        have h0_mem : 0 ∈ S_lt := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen_pos, ?_⟩
          rw [ha0]; exact lt_of_le_of_ne hmem.1 (Ne.symm (by simpa [ha0] using hex 0 (Finset.mem_range.mpr hlen_pos)))
        set i0 := S_lt.max' ⟨0, h0_mem⟩
        have hi0_mem : i0 ∈ S_lt := Finset.max'_mem S_lt ⟨0, h0_mem⟩
        have hi0_lt_len : i0 < pts.length := Finset.mem_range.mp (Finset.mem_filter.mp hi0_mem).1
        have hai0_lt : a i0 < x := (Finset.mem_filter.mp hi0_mem).2
        have hi0_ne_last : i0 ≠ pts.length - 1 := by
          intro heq
          rw [heq, halast] at hai0_lt
          linarith [hmem.2]
        have hi0_succ_lt : i0 + 1 < pts.length := by omega
        have hx_lt_succ : x < a (i0 + 1) := by
          have hnot_lt : ¬ a (i0 + 1) < x := by
            intro hlt
            have hmem_succ : i0 + 1 ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0_succ_lt, hlt⟩
            have := Finset.le_max' S_lt (i0 + 1) hmem_succ
            omega
          exact lt_of_le_of_ne (le_of_not_gt hnot_lt) (hex (i0 + 1) (Finset.mem_range.mpr hi0_succ_lt))
        have hsum1 : ∑ i ∈ Finset.range (pts.length - 1), v i * indOpen (a i) (a (i + 1)) x = h x := by
          rw [Finset.sum_eq_single i0]
          · unfold indOpen
            rw [if_pos ⟨hai0_lt, hx_lt_succ⟩, mul_one]
            rw [ha_eq i0 hi0_lt_len] at hai0_lt
            rw [ha_eq (i0 + 1) hi0_succ_lt] at hx_lt_succ
            exact (hv_spec i0 hi0_succ_lt x hai0_lt hx_lt_succ).symm
          · intro i hi hii0
            have hi_lt : i + 1 < pts.length := by have := Finset.mem_range.mp hi; omega
            have hi_len : i < pts.length := by omega
            unfold indOpen
            rw [if_neg]
            · ring
            · rintro ⟨h1, h2⟩
              rcases lt_trichotomy i i0 with hlt | rfl | hgt
              · have hle : i + 1 ≤ i0 := by omega
                have ha_le : a (i + 1) ≤ a i0 := by
                  rw [ha_eq (i + 1) hi_lt, ha_eq i0 hi0_lt_len]
                  rcases eq_or_lt_of_le hle with heq | hlt'
                  · simp [heq]
                  · exact (list_pairwise_lt_get hpair hi_lt hi0_lt_len hlt').le
                linarith
              · exact hii0 rfl
              · have hle : i0 + 1 ≤ i := by omega
                have ha_le : a (i0 + 1) ≤ a i := by
                  rw [ha_eq (i0 + 1) hi0_succ_lt, ha_eq i hi_len]
                  rcases eq_or_lt_of_le hle with heq | hlt'
                  · simp [heq]
                  · exact (list_pairwise_lt_get hpair hi0_succ_lt hi_len hlt').le
                linarith
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hsum1, hsum2, add_zero]
    · rw [if_neg hmem]
      have hsum1 : ∑ i ∈ Finset.range (pts.length - 1), v i * indOpen (a i) (a (i + 1)) x = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_lt : i + 1 < pts.length := by have := Finset.mem_range.mp hi; omega
        have hi0 : i < pts.length := by omega
        unfold indOpen
        rw [if_neg]
        · ring
        · rintro ⟨h1, h2⟩
          rw [ha_eq i hi0] at h1; rw [ha_eq (i + 1) hi_lt] at h2
          exact hmem ⟨le_trans (hη_pos_or i hi0).1 h1.le, le_trans h2.le (hη_pos_or (i + 1) hi_lt).2⟩
      have hsum2 : ∑ j ∈ Finset.range pts.length, h (a j) * indPt (a j) x = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj_lt : j < pts.length := Finset.mem_range.mp hj
        unfold indPt
        rw [if_neg]
        · ring
        · intro hxj
          rw [ha_eq j hj_lt] at hxj
          rw [hxj] at hmem
          exact hmem (hη_pos_or j hj_lt)
      rw [hsum1, hsum2, add_zero]
  have havg_eq : ∀ X : ℕ, oddLogAvg B (fun x => if η ≤ x ∧ x ≤ B then h x else 0) X =
      (∑ i ∈ Finset.range (pts.length - 1), v i * oddLogAvg B (indOpen (a i) (a (i + 1))) X) +
      (∑ j ∈ Finset.range pts.length, h (a j) * oddLogAvg B (indPt (a j)) X) := by
    intro X
    rw [oddLogAvg_congr B _ _ X (fun x _ _ => hdecomp x), oddLogAvg_add, oddLogAvg_sum, oddLogAvg_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => oddLogAvg_smul B (v i) _ X
    · refine Finset.sum_congr rfl fun j _ => oddLogAvg_smul B (h (a j)) _ X
  have havg_fun : oddLogAvg B (fun x => if η ≤ x ∧ x ≤ B then h x else 0) =
      fun X : ℕ =>
        (∑ i ∈ Finset.range (pts.length - 1), v i * oddLogAvg B (indOpen (a i) (a (i + 1))) X) +
        (∑ j ∈ Finset.range pts.length, h (a j) * oddLogAvg B (indPt (a j)) X) :=
    funext havg_eq
  rw [havg_fun, hint_eq]
  have htend_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ),
      (∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) →
      Filter.Tendsto (fun X : ℕ => ∑ i ∈ s, f i X) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
    intro ι s f L hf
    induction s using Finset.induction with
    | empty => simpa using tendsto_const_nhds
    | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have ht1 : Filter.Tendsto
      (fun X : ℕ => ∑ i ∈ Finset.range (pts.length - 1), v i * oddLogAvg B (indOpen (a i) (a (i + 1))) X)
      Filter.atTop
      (nhds (∑ i ∈ Finset.range (pts.length - 1), v i * (a (i + 1) - a i))) := by
    refine htend_sum _ _ _ fun i hi => ?_
    have hi_lt : i + 1 < pts.length := by have := Finset.mem_range.mp hi; omega
    have hi0 : i < pts.length := by omega
    have hai_pos : 0 < a i := by rw [ha_eq i hi0]; linarith [(hη_pos_or i hi0).1]
    have halt : a i < a (i + 1) := by rw [ha_eq i hi0, ha_eq (i + 1) hi_lt]; exact list_pairwise_lt_get hpair hi0 hi_lt (by omega)
    have haB : a (i + 1) ≤ B := by rw [ha_eq (i + 1) hi_lt]; exact (hη_pos_or (i + 1) hi_lt).2
    exact (oddLogAvg_indOpen_tendsto (a i) (a (i + 1)) B hai_pos halt haB).const_mul (v i)
  have ht2 : Filter.Tendsto
      (fun X : ℕ => ∑ j ∈ Finset.range pts.length, h (a j) * oddLogAvg B (indPt (a j)) X)
      Filter.atTop
      (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ j ∈ Finset.range pts.length, h (a j) * 0 := by
      simp_rw [mul_zero, Finset.sum_const_zero]
    rw [h0]
    refine htend_sum _ _ _ fun j hj => ?_
    have hj_lt : j < pts.length := Finset.mem_range.mp hj
    have haj_pos : 0 < a j := by rw [ha_eq j hj_lt]; linarith [(hη_pos_or j hj_lt).1]
    exact (oddLogAvg_indPt_tendsto (a j) B haj_pos hB).const_mul (h (a j))
  simpa only [add_zero] using ht1.add ht2

/-- Blueprint `M3` (Appendix A, eq. (A.2)): Odd-index logarithmic average
`(2 / log X) ∑_{n ≤ X, n odd} (1 / n²) ∑_p h(p/n) log p → ∫_0^∞ h(x) dx`
for bounded, compactly supported, piecewise-constant-away-from-zero functions `h`. -/
theorem M3_odd_logarithmic_average (h : ℝ → ℝ) (B H : ℝ) (hB : 0 < B) (hH : 0 ≤ H)
    (hbdd : ∀ x : ℝ, 0 < x → |h x| ≤ H)
    (hsupp : ∀ x : ℝ, B < x → h x = 0)
    (hstep : ∀ η : ℝ, 0 < η → η < B →
      ∃ pts : List ℝ, pts.Pairwise (· < ·) ∧ pts.head? = some η ∧ pts.getLast? = some B ∧
        ∀ i : ℕ, (hi : i + 1 < pts.length) →
          ∃ v : ℝ, ∀ x : ℝ, pts[i] < x → x < pts[i + 1] → h x = v) :
    Filter.Tendsto
      (fun X : ℕ =>
        (2 / Real.log (X : ℝ)) *
          ∑ n ∈ (Finset.Icc 1 X).filter Odd,
            ((n : ℝ) ^ 2)⁻¹ *
              ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
                h ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ))
      Filter.atTop
      (nhds (∫ x in (0 : ℝ)..B, h x)) := by
  change Filter.Tendsto (oddLogAvg B h) Filter.atTop (nhds (∫ x in (0 : ℝ)..B, h x))
  -- Step 1: h is IntervalIntegrable on [0, B]
  have hint_0B : IntervalIntegrable h MeasureTheory.volume 0 B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le]
    have hcover : Set.Ioc (0 : ℝ) B = ⋃ k : ℕ, Set.Ioc (B / ((k : ℝ) + 2)) B := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_iUnion]
      constructor
      · rintro ⟨hx0, hxB⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (B / x)
        refine ⟨k, ?_, hxB⟩
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have h1 : B < (k : ℝ) * x := (div_lt_iff₀ hx0).mp hk
        nlinarith
      · rintro ⟨k, hlo, hxB⟩
        exact ⟨lt_trans (div_pos hB (by positivity)) hlo, hxB⟩
    have haesm : MeasureTheory.AEStronglyMeasurable h (MeasureTheory.volume.restrict (Set.Ioc 0 B)) := by
      rw [hcover, aestronglyMeasurable_iUnion_iff]
      intro k
      have hη_pos : 0 < B / ((k : ℝ) + 2) := div_pos hB (by positivity)
      have hη_lt : B / ((k : ℝ) + 2) < B := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)] ; nlinarith
      obtain ⟨pts, hpair, hhead, hlast, hconst⟩ := hstep (B / ((k : ℝ) + 2)) hη_pos hη_lt
      have hint_k := (interval_partition_sum h (B / ((k : ℝ) + 2)) B hη_pos hB pts hpair hhead hlast hconst).1
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hη_lt.le).mp hint_k).aestronglyMeasurable
    have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ => H) (Set.Ioc 0 B) MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mp intervalIntegrable_const
    refine hconst_int.mono' haesm ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx => by simpa [Real.norm_eq_abs] using hbdd x hx.1
  -- Step 2: ε/3 argument
  rw [Metric.tendsto_atTop]
  intro ε hε
  set D : ℝ := 4 * H * Real.log 4 + H + 1
  have hD_pos : 0 < D := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith
  set η : ℝ := min (B / 2) (ε / (3 * D))
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos hε (by positivity))
  have hη_lt_B : η < B := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη_le_eps : η ≤ ε / (3 * D) := min_le_right _ _
  obtain ⟨pts, hpair, hhead, hlast, hconst⟩ := hstep η hη_pos hη_lt_B
  obtain ⟨hint_ηB, htend_η⟩ := interval_partition_sum h η B hη_pos hB pts hpair hhead hlast hconst
  rw [Metric.tendsto_atTop] at htend_η
  obtain ⟨X1, hX1⟩ := htend_η (ε / 3) (by linarith)
  refine ⟨max X1 (max 3 (Nat.ceil (Real.exp 1) + 1)), fun X hX => ?_⟩
  have hX_ge_X1 : X1 ≤ X := by omega
  have hX_ge_3 : 3 ≤ X := by omega
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have h1 : Nat.ceil (Real.exp 1) + 1 ≤ X := by omega
    have h2 : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp 1) : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  -- Split h = h_trunc + h_tail on (0, B]
  set h_trunc : ℝ → ℝ := fun x => if η ≤ x ∧ x ≤ B then h x else 0
  set h_tail : ℝ → ℝ := fun x => if 0 < x ∧ x < η then h x else 0
  have hsplit_avg : oddLogAvg B h X = oddLogAvg B h_trunc X + oddLogAvg B h_tail X := by
    rw [← oddLogAvg_add]
    refine oddLogAvg_congr B h _ X fun x hx0 hxB => ?_
    simp only [h_trunc, h_tail]
    by_cases hηx : η ≤ x
    · rw [if_pos ⟨hηx, hxB⟩, if_neg (by rintro ⟨_, hlt⟩; linarith), add_zero]
    · rw [if_neg (by rintro ⟨hle, _⟩; exact hηx hle), if_pos ⟨hx0, lt_of_not_ge hηx⟩, zero_add]
  -- Tail bound on oddLogAvg B h_tail X
  have htail_avg : |oddLogAvg B h_tail X| ≤ 4 * H * Real.log 4 * η := by
    unfold oddLogAvg
    rw [abs_mul, abs_of_pos (div_pos (by norm_num) hlogX_pos)]
    have hsum_le : |∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
          h_tail ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)| ≤
        H * Real.log 4 * η * (Real.log (X : ℝ) + 1) := by
      calc |∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ) ^ 2)⁻¹ *
              ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
                h_tail ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)|
          ≤ ∑ n ∈ (Finset.Icc 1 X).filter Odd, |((n : ℝ) ^ 2)⁻¹ *
              ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
                h_tail ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ) ^ 2)⁻¹ * (H * (Real.log 4 * (η * (n : ℝ)))) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ 2)⁻¹)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc |∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
                    h_tail ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)|
                ≤ ∑ p ∈ (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime,
                    |h_tail ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ p ∈ (Finset.range (Nat.floor (η * (n : ℝ)) + 1)).filter Nat.Prime,
                    H * Real.log (p : ℝ) := by
                  have hsub : (Finset.range (Nat.floor (η * (n : ℝ)) + 1)).filter Nat.Prime ⊆
                      (Finset.range (Nat.floor (B * (n : ℝ)) + 1)).filter Nat.Prime := by
                    intro p hp
                    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
                    have : Nat.floor (η * (n : ℝ)) ≤ Nat.floor (B * (n : ℝ)) :=
                      Nat.floor_mono (mul_le_mul_of_nonneg_right hη_lt_B.le hn_pos.le)
                    exact ⟨by omega, hp.2⟩
                  rw [← Finset.sum_subset hsub]
                  · refine Finset.sum_le_sum fun p hp => ?_
                    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
                    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
                    rw [abs_mul, abs_of_nonneg hlog_nn]
                    refine mul_le_mul_of_nonneg_right ?_ hlog_nn
                    simp only [h_tail]
                    split_ifs with hc
                    · exact hbdd _ hc.1
                    · simpa using hH
                  · intro p hp hnot
                    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
                    simp only [h_tail]
                    rw [if_neg]
                    · simp
                    · rintro ⟨_, hlt⟩
                      apply hnot
                      have hp_le : (p : ℝ) ≤ η * (n : ℝ) := ((div_lt_iff₀ hn_pos).mp hlt).le
                      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                        (Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr hp_le)), hpr⟩
              _ = H * Chebyshev.theta (η * (n : ℝ)) := by
                  rw [← Finset.mul_sum, theta_eq_sum_range_primes]
              _ ≤ H * (Real.log 4 * (η * (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) hH
        _ = H * Real.log 4 * η * ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            field_simp
        _ ≤ H * Real.log 4 * η * ∑ n ∈ Finset.Icc 1 X, ((n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
              (by have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity)
        _ ≤ H * Real.log 4 * η * (Real.log (X : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le X (by omega))
              (by have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity)
    calc (2 / Real.log (X : ℝ)) * |_|
        ≤ (2 / Real.log (X : ℝ)) * (H * Real.log 4 * η * (Real.log (X : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 4 * H * Real.log 4 * η := by
          have hratio : (Real.log (X : ℝ) + 1) / Real.log (X : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hlogX_pos]; linarith
          have hrew : (2 / Real.log (X : ℝ)) * (H * Real.log 4 * η * (Real.log (X : ℝ) + 1)) =
              2 * H * Real.log 4 * η * ((Real.log (X : ℝ) + 1) / Real.log (X : ℝ)) := by ring
          rw [hrew]
          have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have hcoeff_nn : 0 ≤ 2 * H * Real.log 4 * η := by positivity
          nlinarith [hratio, hcoeff_nn]
  -- Tail bound on integral ∫ x in 0..η, h x
  have hint_0η : IntervalIntegrable h MeasureTheory.volume 0 η :=
    hint_0B.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hη_pos.le, hη_lt_B.le⟩)))
  have hint_split : (∫ x in (0 : ℝ)..B, h x) - (∫ x in η..B, h x) = ∫ x in (0 : ℝ)..η, h x := by
    have := intervalIntegral.integral_add_adjacent_intervals hint_0η hint_ηB
    linarith
  have hint_tail : |(∫ x in (0 : ℝ)..B, h x) - (∫ x in η..B, h x)| ≤ H * η := by
    rw [hint_split]
    have hnorm : ‖∫ x in (0 : ℝ)..η, h x‖ ≤ H * |η - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro x hx
      rw [Set.uIoc_of_le hη_pos.le] at hx
      simpa [Real.norm_eq_abs] using hbdd x hx.1
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hη_pos] at hnorm
    exact hnorm
  -- Combine all three bounds
  have hmain_dist : |oddLogAvg B h_trunc X - ∫ x in η..B, h x| < ε / 3 := by
    simpa [Real.dist_eq] using hX1 X hX_ge_X1
  have htail_sum_le : 4 * H * Real.log 4 * η + H * η ≤ ε / 3 := by
    have h1 : (4 * H * Real.log 4 + H) * η ≤ D * η := by
      have : 4 * H * Real.log 4 + H ≤ D := by dsimp [D]; linarith
      nlinarith
    have h2 : D * η ≤ ε / 3 := by
      have := mul_le_mul_of_nonneg_left hη_le_eps hD_pos.le
      have hrew : D * (ε / (3 * D)) = ε / 3 := by field_simp
      linarith
    linarith
  rw [Real.dist_eq, hsplit_avg]
  have htri : |oddLogAvg B h_trunc X + oddLogAvg B h_tail X - ∫ x in (0 : ℝ)..B, h x| ≤
      |oddLogAvg B h_trunc X - ∫ x in η..B, h x| + |oddLogAvg B h_tail X| +
      |(∫ x in (0 : ℝ)..B, h x) - (∫ x in η..B, h x)| := by
    have hrew : oddLogAvg B h_trunc X + oddLogAvg B h_tail X - ∫ x in (0 : ℝ)..B, h x =
        ((oddLogAvg B h_trunc X - ∫ x in η..B, h x) + oddLogAvg B h_tail X) -
        ((∫ x in (0 : ℝ)..B, h x) - (∫ x in η..B, h x)) := by ring
    rw [hrew]
    have h1 := abs_sub ((oddLogAvg B h_trunc X - ∫ x in η..B, h x) + oddLogAvg B h_tail X)
      ((∫ x in (0 : ℝ)..B, h x) - (∫ x in η..B, h x))
    have h2 := abs_add_le (oddLogAvg B h_trunc X - ∫ x in η..B, h x) (oddLogAvg B h_tail X)
    linarith
  linarith

end CatalanIrrationality
