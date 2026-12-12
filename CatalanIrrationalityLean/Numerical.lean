import CatalanIrrationalityLean.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Blueprint §2.4: Pure-Mathlib numerical certificates (`N1`–`N5`, v3 §5 & Table 5.1)

No `LeanCert`, no `native_decide`; only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace CatalanIrrationality

open scoped BigOperators Nat

/-- Rational enclosure specification for `Real.log`. -/
def logBoundSpec (x : ℚ) (I : RatInterval) : Prop :=
  (I.lo : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (I.hi : ℝ)

/-- Dyadic rounding down to denominator `2^30` to prevent rational denominator blowup in kernel checks. -/
def roundDown30 (q : ℚ) : ℚ :=
  ((q * (2 ^ 30 : ℚ)).floor : ℚ) / (2 ^ 30 : ℚ)

/-- Dyadic rounding up to denominator `2^30`. -/
def roundUp30 (q : ℚ) : ℚ :=
  ((q * (2 ^ 30 : ℚ)).ceil : ℚ) / (2 ^ 30 : ℚ)

/-- Odd-power series enclosure for `log z` on `z ∈ [1, 2]` via `u = (z - 1) / (z + 1)`
with `K` terms and geometric remainder bound. -/
def logUnitEnclose (z : ℚ) (K : ℕ) : RatInterval :=
  let u : ℚ := (z - 1) / (z + 1)
  let u2 : ℚ := u * u
  let rec go (k : ℕ) (p acc : ℚ) : ℚ × ℚ :=
    match k with
    | 0 => (acc, p)
    | k' + 1 =>
      let idx := K - k
      go k' (p * u2) (acc + (2 : ℚ) / ((2 * idx + 1 : ℕ) : ℚ) * p)
  let (lo, pK) := go K u 0
  let hi := lo + (2 : ℚ) / ((2 * K + 1 : ℕ) : ℚ) * pK / (1 - u2)
  ⟨lo, hi⟩

/-- Computable rational interval enclosure `logEnclose x K` for `Real.log (x : ℝ)` (`x > 0`),
using binary exponent reduction `x = 2^e * y` with `y ∈ [1, 2)`, `logUnitEnclose`,
and dyadic rounding to `2^(-30)`. -/
def logEnclose (x : ℚ) (K : ℕ) : RatInterval :=
  let e0 : ℤ := (Nat.log 2 x.num.toNat : ℤ) - (Nat.log 2 x.den : ℤ)
  let y0 : ℚ := x * (2 : ℚ) ^ (-e0)
  let e : ℤ := if y0 < 1 then e0 - 1 else e0
  let y : ℚ := if y0 < 1 then 2 * y0 else y0
  let iy := logUnitEnclose y K
  let i2 := logUnitEnclose 2 K
  let lo := (if 0 ≤ e then (e : ℚ) * i2.lo else (e : ℚ) * i2.hi) + iy.lo
  let hi := (if 0 ≤ e then (e : ℚ) * i2.hi else (e : ℚ) * i2.lo) + iy.hi
  ⟨roundDown30 lo, roundUp30 hi⟩

lemma roundDown30_le (q : ℚ) : roundDown30 q ≤ q := by
  unfold roundDown30
  have hpos : (0 : ℚ) < (2 ^ 30 : ℚ) := by norm_num
  rw [div_le_iff₀ hpos]
  exact Rat.floor_le (q * (2 ^ 30 : ℚ))

lemma le_roundUp30 (q : ℚ) : q ≤ roundUp30 q := by
  unfold roundUp30
  have hpos : (0 : ℚ) < (2 ^ 30 : ℚ) := by norm_num
  rw [le_div_iff₀ hpos]
  exact Rat.le_ceil

lemma logUnitEnclose_go_eq (K : ℕ) (u : ℚ) :
    ∀ k ≤ K, ∀ (acc : ℚ),
      logUnitEnclose.go K (u * u) k (u ^ (2 * (K - k) + 1)) acc =
        (acc + ∑ j ∈ Finset.Ico (K - k) K, (2 : ℚ) / ((2 * j + 1 : ℕ) : ℚ) * u ^ (2 * j + 1),
         u ^ (2 * K + 1)) := by
  intro k
  induction k with
  | zero =>
    intro _ acc
    simp [logUnitEnclose.go]
  | succ k' ih =>
    intro hk acc
    have hidx : K - (k' + 1) < K := by omega
    have hstep : K - k' = (K - (k' + 1)) + 1 := by omega
    have hpow : u ^ (2 * (K - (k' + 1)) + 1) * (u * u) = u ^ (2 * (K - k') + 1) := by
      rw [hstep]; ring
    simp only [logUnitEnclose.go]
    rw [hpow, ih (by omega)]
    congr 1
    rw [Finset.sum_eq_sum_Ico_succ_bot hidx, hstep]
    ring

lemma logUnitEnclose_eq (z : ℚ) (K : ℕ) :
    let u : ℚ := (z - 1) / (z + 1)
    let lo : ℚ := ∑ j ∈ Finset.range K, (2 : ℚ) / ((2 * j + 1 : ℕ) : ℚ) * u ^ (2 * j + 1)
    logUnitEnclose z K =
      ⟨lo, lo + (2 : ℚ) / ((2 * K + 1 : ℕ) : ℚ) * u ^ (2 * K + 1) / (1 - u * u)⟩ := by
  dsimp only [logUnitEnclose]
  have h := logUnitEnclose_go_eq K ((z - 1) / (z + 1)) K le_rfl 0
  simp only [Nat.sub_self, mul_zero, zero_add, pow_one, Nat.Ico_zero_eq_range] at h
  rw [h]

lemma hasDerivAt_log_artanh_diff (K : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt
      (fun x : ℝ =>
        Real.log ((1 + x) / (1 - x)) -
          ∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j + 1))
      (2 * t ^ (2 * K) / (1 - t ^ 2)) t := by
  have h1p : (1 + t) ≠ 0 := by linarith
  have h1m : (1 - t) ≠ 0 := by linarith
  have hdiv : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1p h1m
  have hd_log : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hq := h1.fun_div h2 h1m
    have hlog := hq.log hdiv
    convert hlog using 1
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p, h1m, h1t2]
    ring
  have hd_sum : HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j + 1))
      (∑ j ∈ Finset.range K, (2 : ℝ) * t ^ (2 * j)) t := by
    have hterm : ∀ j ∈ Finset.range K,
        HasDerivAt (fun x : ℝ => (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j + 1))
          ((2 : ℝ) * t ^ (2 * j)) t := by
      intro j _
      have hp := (hasDerivAt_pow (2 * j + 1) t).const_mul ((2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ))
      convert hp using 1
      simp only [Nat.add_sub_cancel]
      have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    simpa using HasDerivAt.fun_sum hterm
  convert hd_log.fun_sub hd_sum using 1
  have hgeom : (1 - t ^ 2) * (∑ j ∈ Finset.range K, t ^ (2 * j)) = 1 - t ^ (2 * K) := by
    have := mul_geom_sum (t ^ 2) K
    simp_rw [← pow_mul] at this
    linarith
  have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
  rw [← Finset.mul_sum]
  field_simp [hne]
  linarith [hgeom]

lemma log_artanh_bounds (K : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) * u ^ (2 * j + 1)) ≤
      Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      (∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) * u ^ (2 * j + 1)) +
        (2 : ℝ) / ((2 * K + 1 : ℕ) : ℝ) * u ^ (2 * K + 1) / (1 - u * u) := by
  let f : ℝ → ℝ := fun x =>
    Real.log ((1 + x) / (1 - x)) -
      ∑ j ∈ Finset.range K, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j + 1)
  have hf0 : f 0 = 0 := by
    simp [f]
  have hf_cont : ContinuousOn f (Set.Icc 0 u) := by
    intro x hx
    exact (hasDerivAt_log_artanh_diff K hx.1 (lt_of_le_of_lt hx.2 hu1)).continuousAt.continuousWithinAt
  have hf_mono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hf_cont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_log_artanh_diff K (le_of_lt hx.1) (lt_trans hx.2 hu1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_log_artanh_diff K (le_of_lt hx.1) (lt_trans hx.2 hu1)).deriv]
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx1 : x < 1 := lt_trans hx.2 hu1
      have hden : 0 < 1 - x ^ 2 := by nlinarith
      exact div_nonneg (by positivity) (le_of_lt hden)
  have hlo : 0 ≤ f u := by
    rw [← hf0]
    exact hf_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  let C : ℝ := 1 - u ^ 2
  have hC : 0 < C := by nlinarith
  let g : ℝ → ℝ := fun x =>
    (2 : ℝ) / ((2 * K + 1 : ℕ) : ℝ) * x ^ (2 * K + 1) / C - f x
  have hg0 : g 0 = 0 := by
    simp [g, hf0]
  have hgd : ∀ x ∈ Set.Icc 0 u,
      HasDerivAt g (2 * x ^ (2 * K) * (1 / C - 1 / (1 - x ^ 2))) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => (2 : ℝ) / ((2 * K + 1 : ℕ) : ℝ) * t ^ (2 * K + 1) / C)
        (2 * x ^ (2 * K) / C) x := by
      have hp := ((hasDerivAt_pow (2 * K + 1) x).const_mul ((2 : ℝ) / ((2 * K + 1 : ℕ) : ℝ))).div_const C
      convert hp using 1
      simp only [Nat.add_sub_cancel]
      have hne : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have h2 := hasDerivAt_log_artanh_diff K hx.1 (lt_of_le_of_lt hx.2 hu1)
    convert h1.fun_sub h2 using 1
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · intro x hx
      exact (hgd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hgd x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx2 : x ^ 2 ≤ u ^ 2 := by nlinarith [hx.1, hx.2]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, lt_trans hx.2 hu1]
      have hle : C ≤ 1 - x ^ 2 := by linarith
      have hdiff : 0 ≤ 1 / C - 1 / (1 - x ^ 2) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hC hle
      exact mul_nonneg (by positivity) hdiff
  have hhi : 0 ≤ g u := by
    rw [← hg0]
    exact hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  constructor
  · linarith [hlo]
  · have hCeq : C = 1 - u * u := by simp [C, sq]
    rw [← hCeq]
    linarith [hhi]

lemma logUnitEnclose_sound (z : ℚ) (hz1 : 1 ≤ z) (hz2 : z ≤ 2) (K : ℕ) :
    logBoundSpec z (logUnitEnclose z K) := by
  rw [logUnitEnclose_eq]
  set u : ℚ := (z - 1) / (z + 1)
  have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
  have hz2R : (z : ℝ) ≤ 2 := by exact_mod_cast hz2
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := by
    have : (u : ℝ) = ((z : ℝ) - 1) / ((z : ℝ) + 1) := by push_cast [u]; rfl
    rw [this]
    exact div_nonneg (by linarith) (by linarith)
  have hu1 : (u : ℝ) < 1 := by
    have : (u : ℝ) = ((z : ℝ) - 1) / ((z : ℝ) + 1) := by push_cast [u]; rfl
    rw [this, div_lt_one (by linarith)]
    linarith
  have hz_eq : (1 + (u : ℝ)) / (1 - (u : ℝ)) = (z : ℝ) := by
    have huR : (u : ℝ) = ((z : ℝ) - 1) / ((z : ℝ) + 1) := by push_cast [u]; rfl
    rw [huR]
    have hzp : (z : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hzp]
    ring
  have hb := log_artanh_bounds K hu0 hu1
  rw [hz_eq] at hb
  push_cast at hb
  constructor
  · push_cast
    exact hb.1
  · push_cast
    exact hb.2

/-- Blueprint `N1`: Soundness of the computable rational interval enclosure `logEnclose x K`
for `Real.log (x : ℝ)` (`x > 0` rational). -/
theorem N1_log_rat_enclosure_sound (x : ℚ) (hx : 0 < x) (K : ℕ) :
    logBoundSpec x (logEnclose x K) := by
  unfold logEnclose
  set e0 : ℤ := (Nat.log 2 x.num.toNat : ℤ) - (Nat.log 2 x.den : ℤ)
  set y0 : ℚ := x * (2 : ℚ) ^ (-e0)
  set e : ℤ := if y0 < 1 then e0 - 1 else e0
  set y : ℚ := if y0 < 1 then 2 * y0 else y0
  have hp_pos : 0 < x.num := Rat.num_pos.mpr hx
  have hp_nat : 0 < x.num.toNat := by omega
  have hq_pos : 0 < x.den := x.pos
  have hp_lo : (2 : ℚ) ^ (Nat.log 2 x.num.toNat) ≤ (x.num.toNat : ℚ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hp_nat)
  have hp_hi : (x.num.toNat : ℚ) < (2 : ℚ) ^ (Nat.log 2 x.num.toNat + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x.num.toNat
  have hq_lo : (2 : ℚ) ^ (Nat.log 2 x.den) ≤ (x.den : ℚ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
  have hq_hi : (x.den : ℚ) < (2 : ℚ) ^ (Nat.log 2 x.den + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x.den
  have hx_eq : x = (x.num.toNat : ℚ) / (x.den : ℚ) := by
    have h1 : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hp_pos)
    have h2 : (x.num.toNat : ℚ) = (x.num : ℚ) := by exact_mod_cast h1
    rw [h2, Rat.num_div_den]
  have hy0_lo : (1 / 2 : ℚ) < y0 := by
    have h2 : (2 : ℚ) ^ (-e0) = (2 : ℚ) ^ (Nat.log 2 x.den) / (2 : ℚ) ^ (Nat.log 2 x.num.toNat) := by
      rw [show -e0 = (Nat.log 2 x.den : ℤ) - (Nat.log 2 x.num.toNat : ℤ) by omega]
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [show y0 = x * (2 : ℚ) ^ (-e0) from rfl, hx_eq, h2]
    have hq_posQ : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast hq_pos
    have h2p_pos : (0 : ℚ) < (2 : ℚ) ^ (Nat.log 2 x.num.toNat) := by positivity
    rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hq_posQ h2p_pos)]
    have hq_hi' : (x.den : ℚ) < 2 * (2 : ℚ) ^ (Nat.log 2 x.den) := by
      simpa [pow_succ'] using hq_hi
    nlinarith
  have hy0_hi : y0 < 2 := by
    have h2 : (2 : ℚ) ^ (-e0) = (2 : ℚ) ^ (Nat.log 2 x.den) / (2 : ℚ) ^ (Nat.log 2 x.num.toNat) := by
      rw [show -e0 = (Nat.log 2 x.den : ℤ) - (Nat.log 2 x.num.toNat : ℤ) by omega]
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [show y0 = x * (2 : ℚ) ^ (-e0) from rfl, hx_eq, h2]
    have hq_posQ : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast hq_pos
    have h2p_pos : (0 : ℚ) < (2 : ℚ) ^ (Nat.log 2 x.num.toNat) := by positivity
    rw [div_mul_div_comm, div_lt_iff₀ (mul_pos hq_posQ h2p_pos)]
    have hp_hi' : (x.num.toNat : ℚ) < 2 * (2 : ℚ) ^ (Nat.log 2 x.num.toNat) := by
      simpa [pow_succ'] using hp_hi
    nlinarith
  have hy1 : 1 ≤ y := by
    dsimp only [y]
    split_ifs with h
    · linarith
    · linarith
  have hy2 : y ≤ 2 := by
    dsimp only [y]
    split_ifs with h
    · linarith
    · linarith
  have hx_decomp : (x : ℝ) = (2 : ℝ) ^ e * (y : ℝ) := by
    have hQ : x = (2 : ℚ) ^ e * y := by
      dsimp only [e, y]
      split_ifs with h
      · rw [zpow_sub₀ (by norm_num), zpow_one]
        dsimp only [y0]
        rw [show (2 : ℚ) ^ e0 / 2 * (2 * (x * (2 : ℚ) ^ (-e0))) =
            x * ((2 : ℚ) ^ e0 * (2 : ℚ) ^ (-e0)) by ring]
        rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
      · dsimp only [y0]
        rw [show (2 : ℚ) ^ e0 * (x * (2 : ℚ) ^ (-e0)) =
            x * ((2 : ℚ) ^ e0 * (2 : ℚ) ^ (-e0)) by ring]
        rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
    have hR := congrArg (Rat.cast (K := ℝ)) hQ
    simpa [Rat.cast_mul, Rat.cast_zpow] using hR
  have hy_posR : (0 : ℝ) < (y : ℝ) := by
    have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
    linarith
  have hlog_eq : Real.log (x : ℝ) = (e : ℝ) * Real.log 2 + Real.log (y : ℝ) := by
    rw [hx_decomp, Real.log_mul (by positivity) (ne_of_gt hy_posR), Real.log_zpow]
  have hiy := logUnitEnclose_sound y hy1 hy2 K
  have hi2 := logUnitEnclose_sound 2 (by norm_num) (by norm_num) K
  have hi2_cast : ((logUnitEnclose 2 K).lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ((logUnitEnclose 2 K).hi : ℝ) := by
    simpa [logBoundSpec] using hi2
  constructor
  · change ((roundDown30 ((if 0 ≤ e then (e : ℚ) * (logUnitEnclose 2 K).lo else (e : ℚ) * (logUnitEnclose 2 K).hi) +
        (logUnitEnclose y K).lo) : ℚ) : ℝ) ≤ Real.log (x : ℝ)
    refine le_trans (Rat.cast_le.mpr (roundDown30_le _)) ?_
    rw [hlog_eq]
    by_cases he : 0 ≤ e
    · simp only [he, ↓reduceIte, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
      have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      nlinarith [hi2_cast.1, hiy.1]
    · simp only [he, ↓reduceIte, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
      have heR : (e : ℝ) ≤ 0 := by
        have : e < 0 := not_le.mp he
        exact_mod_cast le_of_lt this
      nlinarith [hi2_cast.2, hiy.1]
  · change Real.log (x : ℝ) ≤ ((roundUp30 ((if 0 ≤ e then (e : ℚ) * (logUnitEnclose 2 K).hi else (e : ℚ) * (logUnitEnclose 2 K).lo) +
        (logUnitEnclose y K).hi) : ℚ) : ℝ)
    refine le_trans ?_ (Rat.cast_le.mpr (le_roundUp30 _))
    rw [hlog_eq]
    by_cases he : 0 ≤ e
    · simp only [he, ↓reduceIte, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
      have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      nlinarith [hi2_cast.2, hiy.2]
    · simp only [he, ↓reduceIte, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
      have heR : (e : ℝ) ≤ 0 := by
        have : e < 0 := not_le.mp he
        exact_mod_cast le_of_lt this
      nlinarith [hi2_cast.1, hiy.2]

/-! ### `N2`: Lower bounds for `G_2` and `G_3` -/

lemma digamma_term_lower {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (k : ℕ) (hk : 1 ≤ k) :
    Real.log (((k : ℝ) + 1 + b) / ((k : ℝ) + b)) - Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤
      ((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹ := by
  let phiFn : ℝ → ℝ := fun x =>
    (((k : ℝ) + x)⁻¹ - ((k : ℝ) + 1)⁻¹) -
      (Real.log (((k : ℝ) + 1 + x) / ((k : ℝ) + x)) - Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)))
  have hphi1 : phiFn 1 = 0 := by
    simp only [phiFn]
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    ring
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd : ∀ x ∈ Set.Icc b 1,
      HasDerivAt phiFn (-(1 / (((k : ℝ) + x) ^ 2 * ((k : ℝ) + 1 + x)))) x := by
    intro x hx
    have hkx : (0 : ℝ) < (k : ℝ) + x := by linarith [hx.1]
    have hk1x : (0 : ℝ) < (k : ℝ) + 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ => ((k : ℝ) + t)⁻¹ - ((k : ℝ) + 1)⁻¹)
        (-(((k : ℝ) + x) ^ 2)⁻¹) x := by
      have hkx_d : HasDerivAt (fun t : ℝ => (k : ℝ) + t) 1 x := (hasDerivAt_id x).const_add (k : ℝ)
      have hinv := hkx_d.inv (ne_of_gt hkx)
      convert hinv.sub_const (((k : ℝ) + 1)⁻¹) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => Real.log (((k : ℝ) + 1 + t) / ((k : ℝ) + t)) -
        Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)))
        (((k : ℝ) + 1 + x)⁻¹ - ((k : ℝ) + x)⁻¹) x := by
      have ha : HasDerivAt (fun t : ℝ => (k : ℝ) + 1 + t) 1 x := (hasDerivAt_id x).const_add ((k : ℝ) + 1)
      have hb' : HasDerivAt (fun t : ℝ => (k : ℝ) + t) 1 x := (hasDerivAt_id x).const_add (k : ℝ)
      have hq := ha.fun_div hb' (ne_of_gt hkx)
      have hlog := hq.log (div_ne_zero (ne_of_gt hk1x) (ne_of_gt hkx))
      convert hlog.sub_const (Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))) using 1
      field_simp [ne_of_gt hkx, ne_of_gt hk1x]
    convert h1.fun_sub h2 using 1
    field_simp [ne_of_gt hkx, ne_of_gt hk1x]
    ring
  have hanti : AntitoneOn phiFn (Set.Icc b 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc b 1)
    · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      have hkx : (0 : ℝ) < (k : ℝ) + x := by linarith [hx.1]
      have hk1x : (0 : ℝ) < (k : ℝ) + 1 + x := by linarith [hx.1]
      have : (0 : ℝ) ≤ 1 / (((k : ℝ) + x) ^ 2 * ((k : ℝ) + 1 + x)) := by positivity
      linarith
  have hge : phiFn 1 ≤ phiFn b := hanti ⟨le_rfl, le_of_lt hb1⟩ ⟨le_of_lt hb1, le_rfl⟩ (le_of_lt hb1)
  rw [hphi1] at hge
  dsimp only [phiFn] at hge
  linarith

lemma digamma_summable {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹) := by
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + b)⁻¹ * ((k : ℝ) + 1)⁻¹) := by
    have hcomp : Summable (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + b) ^ 2)) := by
      have h1 : Summable (fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2) := by
        have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
          Real.summable_one_div_nat_pow.mpr (by norm_num)
        have hcomp := hbase.comp_injective Nat.succ_injective
        refine hcomp.congr fun k => ?_
        simp [one_div, inv_pow, Nat.cast_succ]
      refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ (h1.mul_left ((1 / b) ^ 2))
      intro k
      have hk1 : (k : ℝ) + 1 ≤ (1 / b) * ((k : ℝ) + b) := by
        have : 1 ≤ 1 / b := (one_le_div hb0).mpr (le_of_lt hb1)
        have hkb : (k : ℝ) + b ≤ (1 / b) * ((k : ℝ) + b) := by nlinarith
        field_simp [ne_of_gt hb0]
        nlinarith
      have hpos1 : (0 : ℝ) < (k : ℝ) + b := by positivity
      have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdiv : ((k : ℝ) + b)⁻¹ ≤ (1 / b) * ((k : ℝ) + 1)⁻¹ := by
        rw [inv_le_comm₀ hpos1 (by positivity)]
        field_simp [ne_of_gt hb0]
        nlinarith
      have hsq : ((k : ℝ) + b)⁻¹ ^ 2 ≤ ((1 / b) * ((k : ℝ) + 1)⁻¹) ^ 2 := by
        nlinarith [inv_nonneg.mpr (le_of_lt hpos1)]
      calc (1 : ℝ) / ((k : ℝ) + b) ^ 2 = ((k : ℝ) + b)⁻¹ ^ 2 := by rw [one_div, inv_pow]
        _ ≤ ((1 / b) * ((k : ℝ) + 1)⁻¹) ^ 2 := hsq
        _ = (1 / b) ^ 2 * ((k : ℝ) + 1)⁻¹ ^ 2 := by ring
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hcomp
    have hpos1 : (0 : ℝ) < (k : ℝ) + b := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : ((k : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + b)⁻¹ := (inv_le_inv₀ hpos2 hpos1).mpr (by linarith)
    calc ((k : ℝ) + b)⁻¹ * ((k : ℝ) + 1)⁻¹
        ≤ ((k : ℝ) + b)⁻¹ * ((k : ℝ) + b)⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / ((k : ℝ) + b) ^ 2 := by field_simp [ne_of_gt hpos1]
  have heq : (fun k : ℕ => ((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹) =
      fun k : ℕ => (1 - b) * (((k : ℝ) + b)⁻¹ * ((k : ℝ) + 1)⁻¹) := by
    ext k
    have hpos1 : (0 : ℝ) < (k : ℝ) + b := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
    ring
  rw [heq]
  exact hsum.mul_left (1 - b)

lemma digamma_tsum_lower {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (∑ k ∈ Finset.range 10, (((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹)) +
      Real.log ((11 : ℝ) / (10 + b)) ≤
      ∑' k : ℕ, (((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹) := by
  have hs := digamma_summable hb0 hb1
  rw [← hs.sum_add_tsum_nat_add 10]
  gcongr
  have htail_s : Summable (fun j : ℕ => (((j + 10 : ℕ) : ℝ) + b)⁻¹ - (((j + 10 : ℕ) : ℝ) + 1)⁻¹) :=
    hs.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hpartial : ∀ N : ℕ,
      Real.log (((10 + N : ℕ) : ℝ) + b) - Real.log (((10 + N : ℕ) : ℝ) + 1) +
        Real.log ((11 : ℝ) / (10 + b)) ≤
        ∑ j ∈ Finset.range N, ((((j + 10 : ℕ) : ℝ) + b)⁻¹ - (((j + 10 : ℕ) : ℝ) + 1)⁻¹) := by
    intro N
    have hstep : ∀ j ∈ Finset.range N,
        (Real.log ((((j + 1 + 10 : ℕ) : ℝ) + b) / ((((j + 1 + 10 : ℕ) : ℝ) + 1))) -
         Real.log ((((j + 10 : ℕ) : ℝ) + b) / ((((j + 10 : ℕ) : ℝ) + 1)))) ≤
        ((((j + 10 : ℕ) : ℝ) + b)⁻¹ - (((j + 10 : ℕ) : ℝ) + 1)⁻¹) := by
      intro j _
      have hd := digamma_term_lower hb0 hb1 (j + 10) (by omega)
      refine le_trans ?_ hd
      have h1 : (0 : ℝ) < ((j + 10 : ℕ) : ℝ) + b := by positivity
      have h2 : (0 : ℝ) < ((j + 10 : ℕ) : ℝ) + 1 + b := by positivity
      have h3 : (0 : ℝ) < ((j + 10 : ℕ) : ℝ) + 1 := by positivity
      have h4 : (0 : ℝ) < ((j + 10 : ℕ) : ℝ) + 2 := by positivity
      have hcast1 : ((j + 1 + 10 : ℕ) : ℝ) + b = ((j + 10 : ℕ) : ℝ) + 1 + b := by push_cast; ring
      have hcast2 : ((j + 1 + 10 : ℕ) : ℝ) + 1 = ((j + 10 : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hcast1, hcast2, Real.log_div (ne_of_gt h2) (ne_of_gt h4),
        Real.log_div (ne_of_gt h1) (ne_of_gt h3),
        Real.log_div (ne_of_gt h2) (ne_of_gt h1),
        Real.log_div (ne_of_gt h4) (ne_of_gt h3)]
      linarith
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub (fun j => Real.log ((((j + 10 : ℕ) : ℝ) + b) / ((((j + 10 : ℕ) : ℝ) + 1)))) N] at hsum
    refine le_trans ?_ hsum
    have h1 : (0 : ℝ) < ((N + 10 : ℕ) : ℝ) + b := by positivity
    have h2 : (0 : ℝ) < ((N + 10 : ℕ) : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) < (10 : ℝ) + b := by positivity
    have h4 : (0 : ℝ) < (11 : ℝ) := by norm_num
    have hcastN : (10 + N : ℕ) = N + 10 := by omega
    rw [hcastN, Real.log_div (ne_of_gt h1) (ne_of_gt h2),
      show ((0 + 10 : ℕ) : ℝ) = (10 : ℝ) by norm_num,
      show (10 : ℝ) + 1 = (11 : ℝ) by norm_num,
      Real.log_div (ne_of_gt h3) (ne_of_gt h4),
      Real.log_div (ne_of_gt h4) (ne_of_gt h3)]
    linarith
  have htend_lhs : Filter.Tendsto
      (fun N : ℕ =>
        Real.log (((10 + N : ℕ) : ℝ) + b) - Real.log (((10 + N : ℕ) : ℝ) + 1) +
          Real.log ((11 : ℝ) / (10 + b)))
      Filter.atTop (nhds (Real.log ((11 : ℝ) / (10 + b)))) := by
    have hratio : Filter.Tendsto
        (fun N : ℕ => (((10 + N : ℕ) : ℝ) + b) / (((10 + N : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 1) := by
      have heq : (fun N : ℕ => (((10 + N : ℕ) : ℝ) + b) / (((10 + N : ℕ) : ℝ) + 1)) =
          fun N : ℕ => 1 - (1 - b) / (((10 + N : ℕ) : ℝ) + 1) := by
        ext N
        have hpos : (0 : ℝ) < ((10 + N : ℕ) : ℝ) + 1 := by positivity
        field_simp [ne_of_gt hpos]
        ring
      rw [heq]
      have h0 : Filter.Tendsto (fun N : ℕ => (1 - b) / (((10 + N : ℕ) : ℝ) + 1))
          Filter.atTop (nhds 0) := by
        have hinf : Filter.Tendsto (fun N : ℕ => ((10 + N : ℕ) : ℝ) + 1) Filter.atTop Filter.atTop := by
          have : (fun N : ℕ => ((10 + N : ℕ) : ℝ) + 1) = fun N : ℕ => (N : ℝ) + 11 := by
            ext N; push_cast; ring
          rw [this]
          exact Filter.tendsto_atTop_add_const_right Filter.atTop 11 tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.div_atTop hinf
      simpa using tendsto_const_nhds.sub h0
    have hlog0 : Filter.Tendsto
        (fun N : ℕ => Real.log (((10 + N : ℕ) : ℝ) + b) - Real.log (((10 + N : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have heq : (fun N : ℕ => Real.log (((10 + N : ℕ) : ℝ) + b) - Real.log (((10 + N : ℕ) : ℝ) + 1)) =
          fun N : ℕ => Real.log ((((10 + N : ℕ) : ℝ) + b) / (((10 + N : ℕ) : ℝ) + 1)) := by
        ext N
        rw [Real.log_div (by positivity) (by positivity)]
      rw [heq]
      have hcomp := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
      simpa [Function.comp_def, Real.log_one] using hcomp
    simpa using hlog0.add_const (Real.log ((11 : ℝ) / (10 + b)))
  exact le_of_tendsto_of_tendsto' htend_lhs htail_s.hasSum.tendsto_sum_nat hpartial

/-- Computable rational lower bound for `G_const c` using `K = 6` in `logEnclose`. -/
def G_lower_rat (c : Case) : ℚ :=
  -(c.M : ℚ) * (logEnclose 2 6).hi +
    ((mu_jumps c).map (fun (b, Δ) =>
      (Δ : ℚ) * ((∑ k ∈ Finset.range 10, (((k : ℚ) + b)⁻¹ - ((k : ℚ) + 1)⁻¹)) +
        (logEnclose (11 / (10 + b)) 6).lo))).sum

lemma G_lower_rat_ok_s2 : G_bound .s2 ≤ G_lower_rat .s2 := by decide +kernel
lemma G_lower_rat_ok_s3 : G_bound .s3 ≤ G_lower_rat .s3 := by decide +kernel

/-- Blueprint `N2` (v3, §5 item 2): Proved lower bounds `G_2 ≥ 12.4946`, `G_3 ≥ 87.5052`. -/
theorem N2_G_lower_bound (c : Case) :
    (G_bound c : ℝ) ≤ G_const c := by
  have hrat : (G_bound c : ℝ) ≤ (G_lower_rat c : ℝ) := by
    cases c
    · exact_mod_cast G_lower_rat_ok_s2
    · exact_mod_cast G_lower_rat_ok_s3
  refine le_trans hrat ?_
  unfold G_lower_rat G_const
  have hl2 : Real.log 2 ≤ ((logEnclose 2 6).hi : ℝ) := by
    simpa [logBoundSpec] using (N1_log_rat_enclosure_sound 2 (by norm_num) 6).2
  have hfirst : (-(c.M : ℝ) * ((logEnclose 2 6).hi : ℝ)) ≤ -(c.M : ℝ) * Real.log 2 := by
    have hM : (0 : ℝ) ≤ (c.M : ℝ) := by positivity
    nlinarith
  have hjumps : ∀ p ∈ mu_jumps c, (0 : ℚ) < p.1 ∧ p.1 < 1 := by
    cases c <;> decide +kernel
  let sQ : ℚ := ((mu_jumps c).map (fun (b, Δ) =>
        (Δ : ℚ) * ((∑ k ∈ Finset.range 10, (((k : ℚ) + b)⁻¹ - ((k : ℚ) + 1)⁻¹)) +
          (logEnclose (11 / (10 + b)) 6).lo))).sum
  have hlist_le : ∀ (l : List (ℚ × ℕ)) (f g : ℚ × ℕ → ℝ),
      (∀ p ∈ l, f p ≤ g p) → (l.map f).sum ≤ (l.map g).sum := by
    intro l f g h
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
  have hsum : (sQ : ℝ) ≤
      ((mu_jumps c).map (fun (b, Δ) =>
        (Δ : ℝ) * ∑' k : ℕ, ((((k : ℝ) + (b : ℝ))⁻¹) - ((k : ℝ) + 1)⁻¹))).sum := by
    dsimp only [sQ]
    rw [Rat.cast_list_sum, List.map_map]
    refine hlist_le (mu_jumps c) _ _ fun p hp_mem => ?_
    simp only [Function.comp_apply]
    have ⟨hb0Q, hb1Q⟩ := hjumps p hp_mem
    have hb0 : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hb0Q
    have hb1 : (p.1 : ℝ) < 1 := by exact_mod_cast hb1Q
    have harg : (0 : ℚ) < 11 / (10 + p.1) := by positivity
    have hlog := (N1_log_rat_enclosure_sound (11 / (10 + p.1)) harg 6).1
    have hdig := digamma_tsum_lower hb0 hb1
    have hΔ : (0 : ℝ) ≤ (p.2 : ℝ) := by positivity
    push_cast at hlog ⊢
    exact mul_le_mul_of_nonneg_left (le_trans (add_le_add le_rfl hlog) hdig) hΔ
  change ((-(c.M : ℚ) * (logEnclose 2 6).hi + sQ : ℚ) : ℝ) ≤ _
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_neg, Rat.cast_natCast]
  linarith

/-! ### `N3`: Derivative of `Ψ_s` and uniform tail decrease -/

lemma hasDerivAt_ell {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt ell (Real.log |x| + 1) x := by
  unfold ell
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => Real.log |t|) x⁻¹ x := by
    have := Real.hasDerivAt_log hx
    simpa [Real.log_abs] using this
  convert h1.mul h2 using 1
  field_simp [hx]

lemma continuous_ell : Continuous ell := by
  have heq : ell = fun x : ℝ => x * Real.log x := by
    ext x; simp [ell, Real.log_abs]
  rw [heq]
  exact Real.continuous_mul_log

/-- Blueprint `N3` (v3, §4 & Proposition 7): Derivative formula `Ψ_s'(w) = log(ρ_s(w) / 4^s)`
away from knots `m_i` for `w > m_1`, and uniform negative derivative on `[m_s + 1, ∞)`. -/
theorem N3_Psi_deriv_and_tail_decrease (c : Case) :
    (∀ w : ℝ, (c.m1 : ℝ) < w → (∀ i : Fin c.s, w ≠ (c.m i : ℝ)) →
      HasDerivAt (Psi c) (Real.log (rho c w / (4 : ℝ) ^ c.s)) w) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, (c.ms : ℝ) + 1 ≤ w →
      Real.log (rho c w / (4 : ℝ) ^ c.s) ≤ -δ) := by
  have hd_lt : ∀ i : Fin c.s, (c.d i : ℝ) < (c.m1 : ℝ) := by
    cases c <;> intro i <;> fin_cases i <;> norm_num [Case.d, Case.m1]
  have hD_lt : (c.D : ℝ) < (c.m1 : ℝ) := by
    cases c <;> norm_num [Case.D, Case.m1]
  constructor
  · intro w hw hne
    have hwD : 0 < w - (c.D : ℝ) := by linarith
    have hw0 : 0 < w := by
      have : (0 : ℝ) < (c.m1 : ℝ) := by cases c <;> norm_num [Case.m1]
      linarith
    have hd1 : HasDerivAt (fun x : ℝ => ell (c.D : ℝ) + ell (x - (c.D : ℝ)) - ell x - (c.s : ℝ) * x * Real.log 2)
        ((Real.log |w - (c.D : ℝ)| + 1) - (Real.log |w| + 1) - (c.s : ℝ) * Real.log 2) w := by
      have ha : HasDerivAt (fun x : ℝ => ell (x - (c.D : ℝ))) (Real.log |w - (c.D : ℝ)| + 1) w := by
        simpa [Function.comp_def] using
          (hasDerivAt_ell (ne_of_gt hwD)).comp w ((hasDerivAt_id w).sub_const (c.D : ℝ))
      have hb : HasDerivAt ell (Real.log |w| + 1) w := hasDerivAt_ell (ne_of_gt hw0)
      have hc : HasDerivAt (fun x : ℝ => (c.s : ℝ) * x * Real.log 2) ((c.s : ℝ) * Real.log 2) w := by
        have := ((hasDerivAt_id w).const_mul (c.s : ℝ)).mul_const (Real.log 2)
        simpa using this
      simpa using ((ha.const_add (ell (c.D : ℝ))).fun_sub hb).fun_sub hc
    have hd2 : HasDerivAt
        (fun x : ℝ => ∑ i : Fin c.s,
          (ell (c.d i : ℝ) - ell ((c.d i : ℝ) - x) + ell ((c.m i : ℝ) - x) + ((c.m i : ℝ) - x) * Real.log 2))
        (∑ i : Fin c.s,
          ((Real.log |(c.d i : ℝ) - w| + 1) - (Real.log |(c.m i : ℝ) - w| + 1) - Real.log 2)) w := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin c.s)),
          HasDerivAt (fun x : ℝ =>
            ell (c.d i : ℝ) - ell ((c.d i : ℝ) - x) + ell ((c.m i : ℝ) - x) + ((c.m i : ℝ) - x) * Real.log 2)
            ((Real.log |(c.d i : ℝ) - w| + 1) - (Real.log |(c.m i : ℝ) - w| + 1) - Real.log 2) w := by
        intro i _
        have hdw : (c.d i : ℝ) - w ≠ 0 := by linarith [hd_lt i]
        have hmw : (c.m i : ℝ) - w ≠ 0 := sub_ne_zero.mpr (hne i).symm
        have ha : HasDerivAt (fun x : ℝ => ell ((c.d i : ℝ) - x))
            (-(Real.log |(c.d i : ℝ) - w| + 1)) w := by
          have := (hasDerivAt_ell hdw).comp w ((hasDerivAt_id w).const_sub (c.d i : ℝ))
          simpa [Function.comp_def] using this
        have hb : HasDerivAt (fun x : ℝ => ell ((c.m i : ℝ) - x))
            (-(Real.log |(c.m i : ℝ) - w| + 1)) w := by
          have := (hasDerivAt_ell hmw).comp w ((hasDerivAt_id w).const_sub (c.m i : ℝ))
          simpa [Function.comp_def] using this
        have hc : HasDerivAt (fun x : ℝ => ((c.m i : ℝ) - x) * Real.log 2) (-Real.log 2) w := by
          have := ((hasDerivAt_id w).const_sub (c.m i : ℝ)).mul_const (Real.log 2)
          simpa using this
        convert (((ha.const_sub (ell (c.d i : ℝ))).fun_add hb).fun_add hc) using 1
        ring
      simpa using HasDerivAt.fun_sum hterm
    have hsum_d := hd1.fun_add hd2
    unfold Psi
    convert hsum_d using 1
    unfold rho
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ c.s := by positivity
    have hprod_pos : 0 < ∏ i : Fin c.s, ((w - (c.d i : ℝ)) / |w - (c.m i : ℝ)|) := by
      refine Finset.prod_pos fun i _ => div_pos (by linarith [hd_lt i]) (abs_pos.mpr (sub_ne_zero.mpr (hne i)))
    rw [Real.log_div (ne_of_gt (mul_pos (div_pos hwD hw0) hprod_pos)) (ne_of_gt h4pos),
      Real.log_mul (ne_of_gt (div_pos hwD hw0)) (ne_of_gt hprod_pos),
      Real.log_div (ne_of_gt hwD) (ne_of_gt hw0),
      Real.log_prod (fun i _ => ne_of_gt (div_pos (by linarith [hd_lt i]) (abs_pos.mpr (sub_ne_zero.mpr (hne i))))),
      Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    have hterms : ∀ i : Fin c.s,
        Real.log ((w - (c.d i : ℝ)) / |w - (c.m i : ℝ)|) =
          Real.log |(c.d i : ℝ) - w| - Real.log |(c.m i : ℝ) - w| := by
      intro i
      rw [Real.log_div (ne_of_gt (by linarith [hd_lt i])) (ne_of_gt (abs_pos.mpr (sub_ne_zero.mpr (hne i)))),
        abs_sub_comm (c.d i : ℝ) w, abs_sub_comm (c.m i : ℝ) w, Real.log_abs, Real.log_abs]
    simp_rw [hterms, abs_of_pos hwD, abs_of_pos hw0]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · set q : ℝ := match c with | .s2 => 6 / 16 | .s3 => 35 / 64
    have hq0 : 0 < q := by cases c <;> norm_num [q]
    have hq1 : q < 1 := by cases c <;> norm_num [q]
    refine ⟨-Real.log q, by linarith [Real.log_neg hq0 hq1], fun w hw => ?_⟩
    rw [neg_neg]
    have hrho_pos : 0 < rho c w / (4 : ℝ) ^ c.s := by
      unfold rho
      have hD_le : (c.D : ℝ) < (c.ms : ℝ) + 1 := by cases c <;> norm_num [Case.D, Case.ms]
      have hd_le : ∀ i : Fin c.s, (c.d i : ℝ) < (c.ms : ℝ) + 1 := by
        cases c <;> intro i <;> fin_cases i <;> norm_num [Case.d, Case.ms]
      have hm_le : ∀ i : Fin c.s, (c.m i : ℝ) < (c.ms : ℝ) + 1 := by
        cases c <;> intro i <;> fin_cases i <;> norm_num [Case.m, Case.ms]
      have hw0 : 0 < w := by cases c <;> norm_num [Case.ms] at hw <;> linarith
      refine div_pos (mul_pos (div_pos (by linarith) hw0) ?_) (by positivity)
      exact Finset.prod_pos fun i _ => div_pos (by linarith [hd_le i]) (abs_pos.mpr (by linarith [hm_le i]))
    refine Real.log_le_log hrho_pos ?_
    unfold rho
    have hfrac : (w - (c.D : ℝ)) / w ≤ 1 := by
      have hw0 : 0 < w := by cases c <;> norm_num [Case.ms] at hw <;> linarith
      rw [div_le_one hw0]
      have : (0 : ℝ) ≤ (c.D : ℝ) := by positivity
      linarith
    have hfac : ∀ i : Fin c.s,
        (w - (c.d i : ℝ)) / |w - (c.m i : ℝ)| ≤
          (((c.ms : ℝ) + 1) - (c.d i : ℝ)) / (((c.ms : ℝ) + 1) - (c.m i : ℝ)) := by
      intro i
      have hm_le : (c.m i : ℝ) ≤ (c.ms : ℝ) := by
        cases c <;> fin_cases i <;> norm_num [Case.m, Case.ms]
      have hdm : (c.d i : ℝ) ≤ (c.m i : ℝ) := by
        cases c <;> fin_cases i <;> norm_num [Case.d, Case.m]
      have hpos1 : 0 < w - (c.m i : ℝ) := by linarith
      have hpos2 : 0 < ((c.ms : ℝ) + 1) - (c.m i : ℝ) := by linarith
      rw [abs_of_pos hpos1, div_le_div_iff₀ hpos1 hpos2]
      nlinarith
    have hprod_le :
        (∏ i : Fin c.s, (w - (c.d i : ℝ)) / |w - (c.m i : ℝ)|) ≤
          ∏ i : Fin c.s, (((c.ms : ℝ) + 1) - (c.d i : ℝ)) / (((c.ms : ℝ) + 1) - (c.m i : ℝ)) := by
      have hnn : ∀ i : Fin c.s, 0 ≤ (w - (c.d i : ℝ)) / |w - (c.m i : ℝ)| := fun i => by
        have hd_le : (c.d i : ℝ) < (c.ms : ℝ) + 1 := by
          cases c <;> fin_cases i <;> norm_num [Case.d, Case.ms]
        exact div_nonneg (by linarith) (abs_nonneg _)
      cases c
      · change (∏ i : Fin 2, _) ≤ (∏ i : Fin 2, _)
        rw [Fin.prod_univ_two, Fin.prod_univ_two]
        exact mul_le_mul (hfac ⟨0, by decide⟩) (hfac ⟨1, by decide⟩) (hnn ⟨1, by decide⟩)
          (le_trans (hnn ⟨0, by decide⟩) (hfac ⟨0, by decide⟩))
      · change (∏ i : Fin 3, _) ≤ (∏ i : Fin 3, _)
        rw [Fin.prod_univ_three, Fin.prod_univ_three]
        have h01 := mul_le_mul (hfac ⟨0, by decide⟩) (hfac ⟨1, by decide⟩) (hnn ⟨1, by decide⟩)
          (le_trans (hnn ⟨0, by decide⟩) (hfac ⟨0, by decide⟩))
        exact mul_le_mul h01 (hfac ⟨2, by decide⟩) (hnn ⟨2, by decide⟩)
          (mul_nonneg (le_trans (hnn ⟨0, by decide⟩) (hfac ⟨0, by decide⟩))
            (le_trans (hnn ⟨1, by decide⟩) (hfac ⟨1, by decide⟩)))
    have hprod_pos : 0 ≤ ∏ i : Fin c.s, (w - (c.d i : ℝ)) / |w - (c.m i : ℝ)| := by
      refine Finset.prod_nonneg fun i _ => ?_
      have hd_le : (c.d i : ℝ) < (c.ms : ℝ) + 1 := by
        cases c <;> fin_cases i <;> norm_num [Case.d, Case.ms]
      exact div_nonneg (by linarith) (abs_nonneg _)
    have hmul := mul_le_mul hfrac hprod_le hprod_pos (by norm_num)
    rw [one_mul] at hmul
    have hval : (∏ i : Fin c.s, (((c.ms : ℝ) + 1) - (c.d i : ℝ)) / (((c.ms : ℝ) + 1) - (c.m i : ℝ))) /
        (4 : ℝ) ^ c.s = q := by
      cases c
      · change (∏ i : Fin 2, (((Case.s2.ms : ℝ) + 1) - (Case.s2.d i : ℝ)) / (((Case.s2.ms : ℝ) + 1) - (Case.s2.m i : ℝ))) /
            (4 : ℝ) ^ 2 = 6 / 16
        rw [Fin.prod_univ_two]
        norm_num [Case.d, Case.m, Case.ms]
      · change (∏ i : Fin 3, (((Case.s3.ms : ℝ) + 1) - (Case.s3.d i : ℝ)) / (((Case.s3.ms : ℝ) + 1) - (Case.s3.m i : ℝ))) /
            (4 : ℝ) ^ 3 = 35 / 64
        rw [Fin.prod_univ_three]
        norm_num [Case.d, Case.m, Case.ms]
    rw [← hval]
    exact div_le_div_of_nonneg_right hmul (by positivity)

/-! ### `N4`: Kernel-checked bisection certificates for `A_s`, `B_s*`, and `Ψ_s(m_1)` -/

def intervalAdd (a b : RatInterval) : RatInterval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def intervalNeg (a : RatInterval) : RatInterval := ⟨-a.hi, -a.lo⟩
def intervalScale (r : ℚ) (a : RatInterval) : RatInterval :=
  if 0 ≤ r then ⟨r * a.lo, r * a.hi⟩ else ⟨r * a.hi, r * a.lo⟩

def ellEnclose (x : ℚ) (K : ℕ) : RatInterval :=
  if x = 0 then ⟨0, 0⟩
  else intervalScale x (logEnclose |x| K)

/-- Computable rational interval enclosure for `Psi c w` at rational `w`. -/
def psiEnclose (c : Case) (w : ℚ) (K : ℕ) : RatInterval :=
  let l2 := logEnclose 2 K
  let base :=
    intervalAdd (ellEnclose (c.D : ℚ) K)
      (intervalAdd (ellEnclose (w - (c.D : ℚ)) K)
        (intervalAdd (intervalNeg (ellEnclose w K))
          (intervalScale (-(c.s : ℚ) * w) l2)))
  let terms := (c.dList.zip c.mList).map (fun (d, m) =>
    intervalAdd (ellEnclose (d : ℚ) K)
      (intervalAdd (intervalNeg (ellEnclose ((d : ℚ) - w) K))
        (intervalAdd (ellEnclose ((m : ℚ) - w) K)
          (intervalScale ((m : ℚ) - w) l2))))
  terms.foldl intervalAdd base

lemma intervalAdd_sound {x y : ℝ} {a b : RatInterval}
    (ha : (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)) (hb : (b.lo : ℝ) ≤ y ∧ y ≤ (b.hi : ℝ)) :
    ((intervalAdd a b).lo : ℝ) ≤ x + y ∧ x + y ≤ ((intervalAdd a b).hi : ℝ) := by
  simp only [intervalAdd, Rat.cast_add]; constructor <;> linarith

lemma intervalNeg_sound {x : ℝ} {a : RatInterval}
    (ha : (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)) :
    ((intervalNeg a).lo : ℝ) ≤ -x ∧ -x ≤ ((intervalNeg a).hi : ℝ) := by
  simp only [intervalNeg, Rat.cast_neg]; constructor <;> linarith

lemma intervalScale_sound (r : ℚ) {x : ℝ} {a : RatInterval}
    (ha : (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)) :
    ((intervalScale r a).lo : ℝ) ≤ (r : ℝ) * x ∧ (r : ℝ) * x ≤ ((intervalScale r a).hi : ℝ) := by
  unfold intervalScale
  split_ifs with hr
  · have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    simp only [Rat.cast_mul]; constructor <;> nlinarith
  · have hrR : (r : ℝ) ≤ 0 := by
      have : r < 0 := not_le.mp hr
      exact_mod_cast le_of_lt this
    simp only [Rat.cast_mul]; constructor <;> nlinarith

lemma ellEnclose_sound (x : ℚ) (K : ℕ) :
    ((ellEnclose x K).lo : ℝ) ≤ ell (x : ℝ) ∧ ell (x : ℝ) ≤ ((ellEnclose x K).hi : ℝ) := by
  unfold ellEnclose ell
  split_ifs with hx
  · subst hx; simp
  · have hpos : (0 : ℚ) < |x| := abs_pos.mpr hx
    have hlog := N1_log_rat_enclosure_sound |x| hpos K
    unfold logBoundSpec at hlog
    have habs : ((|x| : ℚ) : ℝ) = |(x : ℝ)| := Rat.cast_abs x
    rw [habs] at hlog
    exact intervalScale_sound x hlog

lemma psiEnclose_sound (c : Case) (w : ℚ) (K : ℕ) :
    ((psiEnclose c w K).lo : ℝ) ≤ Psi c (w : ℝ) ∧ Psi c (w : ℝ) ≤ ((psiEnclose c w K).hi : ℝ) := by
  have hl2 : ((logEnclose 2 K).lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ((logEnclose 2 K).hi : ℝ) := by
    simpa [logBoundSpec] using N1_log_rat_enclosure_sound 2 (by norm_num) K
  cases c
  · have h0 := ellEnclose_sound 4 K
    have h1 := ellEnclose_sound (w - 4) K
    have h2 := intervalNeg_sound (ellEnclose_sound w K)
    have h3 := intervalScale_sound (-2 * w) hl2
    have h4 := ellEnclose_sound 4 K
    have h5 := intervalNeg_sound (ellEnclose_sound (4 - w) K)
    have h6 := ellEnclose_sound (5 - w) K
    have h7 := intervalScale_sound (5 - w) hl2
    have h8 := ellEnclose_sound 3 K
    have h9 := intervalNeg_sound (ellEnclose_sound (3 - w) K)
    have h10 := ellEnclose_sound (6 - w) K
    have h11 := intervalScale_sound (6 - w) hl2
    have hb := intervalAdd_sound h0 (intervalAdd_sound h1 (intervalAdd_sound h2 h3))
    have ht1 := intervalAdd_sound h4 (intervalAdd_sound h5 (intervalAdd_sound h6 h7))
    have ht2 := intervalAdd_sound h8 (intervalAdd_sound h9 (intervalAdd_sound h10 h11))
    have hall := intervalAdd_sound (intervalAdd_sound hb ht1) ht2
    have hpsi_eq : Psi .s2 (w : ℝ) =
        ell 4 + ell ((w : ℝ) - 4) - ell (w : ℝ) - 2 * (w : ℝ) * Real.log 2 +
        ((ell 4 - ell (4 - (w : ℝ)) + ell (5 - (w : ℝ)) + (5 - (w : ℝ)) * Real.log 2) +
         (ell 3 - ell (3 - (w : ℝ)) + ell (6 - (w : ℝ)) + (6 - (w : ℝ)) * Real.log 2)) := by
      change ell (Case.s2.D : ℝ) + ell ((w : ℝ) - (Case.s2.D : ℝ)) - ell (w : ℝ) - (2 : ℝ) * (w : ℝ) * Real.log 2 +
          (∑ i : Fin 2, (ell (Case.s2.d i : ℝ) - ell ((Case.s2.d i : ℝ) - (w : ℝ)) +
            ell ((Case.s2.m i : ℝ) - (w : ℝ)) + ((Case.s2.m i : ℝ) - (w : ℝ)) * Real.log 2)) = _
      rw [Fin.sum_univ_two]
      norm_num [Case.D, Case.d, Case.m]
    have henc_eq : psiEnclose .s2 w K =
        intervalAdd
          (intervalAdd
            (intervalAdd (ellEnclose 4 K)
              (intervalAdd (ellEnclose (w - 4) K)
                (intervalAdd (intervalNeg (ellEnclose w K)) (intervalScale (-2 * w) (logEnclose 2 K)))))
            (intervalAdd (ellEnclose 4 K)
              (intervalAdd (intervalNeg (ellEnclose (4 - w) K))
                (intervalAdd (ellEnclose (5 - w) K) (intervalScale (5 - w) (logEnclose 2 K))))))
          (intervalAdd (ellEnclose 3 K)
            (intervalAdd (intervalNeg (ellEnclose (3 - w) K))
              (intervalAdd (ellEnclose (6 - w) K) (intervalScale (6 - w) (logEnclose 2 K))))) := rfl
    rw [hpsi_eq, henc_eq]
    push_cast at hall
    constructor <;> linarith [hall.1, hall.2]
  · have h0 := ellEnclose_sound 12 K
    have h1 := ellEnclose_sound (w - 12) K
    have h2 := intervalNeg_sound (ellEnclose_sound w K)
    have h3 := intervalScale_sound (-3 * w) hl2
    have h4 := ellEnclose_sound 11 K
    have h5 := intervalNeg_sound (ellEnclose_sound (11 - w) K)
    have h6 := ellEnclose_sound (13 - w) K
    have h7 := intervalScale_sound (13 - w) hl2
    have h8 := ellEnclose_sound 10 K
    have h9 := intervalNeg_sound (ellEnclose_sound (10 - w) K)
    have h10 := ellEnclose_sound (14 - w) K
    have h11 := intervalScale_sound (14 - w) hl2
    have h12 := ellEnclose_sound 9 K
    have h13 := intervalNeg_sound (ellEnclose_sound (9 - w) K)
    have h14 := ellEnclose_sound (15 - w) K
    have h15 := intervalScale_sound (15 - w) hl2
    have hb := intervalAdd_sound h0 (intervalAdd_sound h1 (intervalAdd_sound h2 h3))
    have ht1 := intervalAdd_sound h4 (intervalAdd_sound h5 (intervalAdd_sound h6 h7))
    have ht2 := intervalAdd_sound h8 (intervalAdd_sound h9 (intervalAdd_sound h10 h11))
    have ht3 := intervalAdd_sound h12 (intervalAdd_sound h13 (intervalAdd_sound h14 h15))
    have hall := intervalAdd_sound (intervalAdd_sound (intervalAdd_sound hb ht1) ht2) ht3
    have hpsi_eq : Psi .s3 (w : ℝ) =
        ell 12 + ell ((w : ℝ) - 12) - ell (w : ℝ) - 3 * (w : ℝ) * Real.log 2 +
        ((ell 11 - ell (11 - (w : ℝ)) + ell (13 - (w : ℝ)) + (13 - (w : ℝ)) * Real.log 2) +
         (ell 10 - ell (10 - (w : ℝ)) + ell (14 - (w : ℝ)) + (14 - (w : ℝ)) * Real.log 2) +
         (ell 9 - ell (9 - (w : ℝ)) + ell (15 - (w : ℝ)) + (15 - (w : ℝ)) * Real.log 2)) := by
      change ell (Case.s3.D : ℝ) + ell ((w : ℝ) - (Case.s3.D : ℝ)) - ell (w : ℝ) - (3 : ℝ) * (w : ℝ) * Real.log 2 +
          (∑ i : Fin 3, (ell (Case.s3.d i : ℝ) - ell ((Case.s3.d i : ℝ) - (w : ℝ)) +
            ell ((Case.s3.m i : ℝ) - (w : ℝ)) + ((Case.s3.m i : ℝ) - (w : ℝ)) * Real.log 2)) = _
      rw [Fin.sum_univ_three]
      norm_num [Case.D, Case.d, Case.m]
    have henc_eq : psiEnclose .s3 w K =
        intervalAdd
          (intervalAdd
            (intervalAdd
              (intervalAdd (ellEnclose 12 K)
                (intervalAdd (ellEnclose (w - 12) K)
                  (intervalAdd (intervalNeg (ellEnclose w K)) (intervalScale (-3 * w) (logEnclose 2 K)))))
              (intervalAdd (ellEnclose 11 K)
                (intervalAdd (intervalNeg (ellEnclose (11 - w) K))
                  (intervalAdd (ellEnclose (13 - w) K) (intervalScale (13 - w) (logEnclose 2 K))))))
            (intervalAdd (ellEnclose 10 K)
              (intervalAdd (intervalNeg (ellEnclose (10 - w) K))
                (intervalAdd (ellEnclose (14 - w) K) (intervalScale (14 - w) (logEnclose 2 K))))))
          (intervalAdd (ellEnclose 9 K)
            (intervalAdd (intervalNeg (ellEnclose (9 - w) K))
              (intervalAdd (ellEnclose (15 - w) K) (intervalScale (15 - w) (logEnclose 2 K))))) := rfl
    rw [hpsi_eq, henc_eq]
    push_cast at hall
    constructor <;> linarith [hall.1, hall.2]

/-- Rational lower and optional upper bounds for `rho c w / 4^s` on `[a, b]`
(valid when no `m_i` lies in `(a, b)`). -/
def rhoBounds (c : Case) (a b : ℚ) : ℚ × Option ℚ :=
  let lo0 : ℚ := (a - (c.D : ℚ)) / a
  let hi0 : Option ℚ := some ((b - (c.D : ℚ)) / b)
  let step (acc : ℚ × Option ℚ) (dm : ℕ × ℕ) : ℚ × Option ℚ :=
    let d : ℚ := dm.1
    let m : ℚ := dm.2
    let (flo, fhi) :=
      if m ≤ a then
        ((b - d) / (b - m), if a = m then none else some ((a - d) / (a - m)))
      else
        ((a - d) / (m - a), if b = m then none else some ((b - d) / (m - b)))
    (acc.1 * flo,
     match acc.2, fhi with
     | some u, some v => some (u * v)
     | _, _ => none)
  let (lo, hi) := (c.dList.zip c.mList).foldl step (lo0, hi0)
  let k : ℚ := (4 : ℚ) ^ c.s
  (lo / k, hi.map (· / k))

lemma rhoBounds_sound (c : Case) (a b : ℚ) (_hab : a < b)
    (hm1 : (c.m1 : ℚ) ≤ a)
    (hno : ∀ i : Fin c.s, (c.m i : ℚ) ≤ a ∨ b ≤ (c.m i : ℚ)) :
    ∀ w : ℝ, (a : ℝ) < w → w < (b : ℝ) →
      ((rhoBounds c a b).1 : ℝ) ≤ rho c w / (4 : ℝ) ^ c.s ∧
      ∀ u : ℚ, (rhoBounds c a b).2 = some u → rho c w / (4 : ℝ) ^ c.s ≤ (u : ℝ) := by
  intro w hwa hwb
  have hD_lt : (c.D : ℝ) < (a : ℝ) := by
    have : (c.D : ℚ) < (c.m1 : ℚ) := by cases c <;> norm_num [Case.D, Case.m1]
    have : (c.D : ℚ) < a := lt_of_lt_of_le this hm1
    exact_mod_cast this
  have ha0 : (0 : ℝ) < (a : ℝ) := by
    have : (0 : ℚ) < (c.m1 : ℚ) := by cases c <;> norm_num [Case.m1]
    exact_mod_cast lt_of_lt_of_le this hm1
  have hw0 : (0 : ℝ) < w := lt_trans ha0 hwa
  have hb0 : (0 : ℝ) < (b : ℝ) := lt_trans hw0 hwb
  have hbase_lo : ((a : ℝ) - (c.D : ℝ)) / (a : ℝ) ≤ (w - (c.D : ℝ)) / w := by
    rw [div_le_div_iff₀ ha0 hw0]; nlinarith
  have hbase_hi : (w - (c.D : ℝ)) / w ≤ ((b : ℝ) - (c.D : ℝ)) / (b : ℝ) := by
    rw [div_le_div_iff₀ hw0 hb0]; nlinarith
  have hbase_nn : 0 ≤ ((a : ℝ) - (c.D : ℝ)) / (a : ℝ) := div_nonneg (by linarith) (le_of_lt ha0)
  have hbase_w_nn : 0 ≤ (w - (c.D : ℝ)) / w := div_nonneg (by linarith) (le_of_lt hw0)
  have hfac : ∀ i : Fin c.s,
      let d : ℚ := c.d i
      let m : ℚ := c.m i
      let flo : ℚ := if m ≤ a then (b - d) / (b - m) else (a - d) / (m - a)
      let fhi : Option ℚ :=
        if m ≤ a then (if a = m then none else some ((a - d) / (a - m)))
        else (if b = m then none else some ((b - d) / (m - b)))
      0 ≤ (flo : ℝ) ∧
      (flo : ℝ) ≤ (w - (d : ℝ)) / |w - (m : ℝ)| ∧
      ∀ v : ℚ, fhi = some v → (w - (d : ℝ)) / |w - (m : ℝ)| ≤ (v : ℝ) := by
    intro i
    have hd_lt_m : (c.d i : ℝ) < (c.m i : ℝ) := by
      cases c <;> fin_cases i <;> norm_num [Case.d, Case.m]
    have hd_lt_a : (c.d i : ℝ) < (a : ℝ) := by
      have : (c.d i : ℚ) < (c.m1 : ℚ) := by
        cases c <;> fin_cases i <;> norm_num [Case.d, Case.m1]
      exact_mod_cast lt_of_lt_of_le this hm1
    have hcas := hno i
    by_cases hma : (c.m i : ℚ) ≤ a
    · have hmaR : (c.m i : ℝ) ≤ (a : ℝ) := by exact_mod_cast hma
      have hwm : 0 < w - (c.m i : ℝ) := by linarith
      have hbm : 0 < (b : ℝ) - (c.m i : ℝ) := by linarith
      simp only [hma, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; exact div_nonneg (by linarith) (le_of_lt hbm)
      · push_cast; rw [abs_of_pos hwm, div_le_div_iff₀ hbm hwm]; nlinarith
      · intro v hv
        split_ifs at hv with ham
        injection hv with hv; subst hv
        have hamR : (c.m i : ℝ) < (a : ℝ) := lt_of_le_of_ne hmaR (by exact_mod_cast Ne.symm ham)
        have ham_pos : 0 < (a : ℝ) - (c.m i : ℝ) := by linarith
        simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
        rw [abs_of_pos hwm, div_le_div_iff₀ hwm ham_pos]
        nlinarith
    · have hbmQ : b ≤ (c.m i : ℚ) := hcas.resolve_left hma
      have hbmR : (b : ℝ) ≤ (c.m i : ℝ) := by exact_mod_cast hbmQ
      have hmw : 0 < (c.m i : ℝ) - w := by linarith
      have hma_pos : 0 < (c.m i : ℝ) - (a : ℝ) := by linarith
      simp only [hma, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; exact div_nonneg (by linarith) (le_of_lt hma_pos)
      · push_cast; rw [abs_sub_comm, abs_of_pos hmw, div_le_div_iff₀ hma_pos hmw]; nlinarith
      · intro v hv
        split_ifs at hv with hbm_eq
        injection hv with hv; subst hv
        have hbm_lt : (b : ℝ) < (c.m i : ℝ) := lt_of_le_of_ne hbmR (by exact_mod_cast hbm_eq)
        have hmb_pos : 0 < (c.m i : ℝ) - (b : ℝ) := by linarith
        simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
        rw [abs_sub_comm, abs_of_pos hmw, div_le_div_iff₀ hmw hmb_pos]
        nlinarith
  cases c
  · have f0 := hfac ⟨0, by decide⟩
    have f1 := hfac ⟨1, by decide⟩
    dsimp only [Case.d, Case.m] at f0 f1
    have hrho_eq : rho .s2 w / (4 : ℝ) ^ Case.s2.s =
        ((w - 4) / w * (((w - 4) / |w - 5|) * ((w - 3) / |w - 6|))) / (4 : ℝ) ^ 2 := by
      change ((w - (Case.s2.D : ℝ)) / w * ∏ i : Fin 2, (w - (Case.s2.d i : ℝ)) / |w - (Case.s2.m i : ℝ)|) / (4 : ℝ) ^ 2 = _
      rw [Fin.prod_univ_two]
      norm_num [Case.D, Case.d, Case.m]
    set flo0 : ℚ := if (5 : ℚ) ≤ a then (b - 4) / (b - 5) else (a - 4) / (5 - a)
    set flo1 : ℚ := if (6 : ℚ) ≤ a then (b - 3) / (b - 6) else (a - 3) / (6 - a)
    set fhi0 : Option ℚ :=
      if (5 : ℚ) ≤ a then (if a = 5 then none else some ((a - 4) / (a - 5)))
      else (if b = 5 then none else some ((b - 4) / (5 - b)))
    set fhi1 : Option ℚ :=
      if (6 : ℚ) ≤ a then (if a = 6 then none else some ((a - 3) / (a - 6)))
      else (if b = 6 then none else some ((b - 3) / (6 - b)))
    have hrb1 : (rhoBounds .s2 a b).1 = ((a - 4) / a * flo0 * flo1) / (4 : ℚ) ^ 2 := by
      by_cases h5 : (5 : ℚ) ≤ a <;> by_cases h6 : (6 : ℚ) ≤ a <;>
        simp [rhoBounds, Case.s, Case.D, Case.dList, Case.mList, flo0, flo1, h5, h6]
    have hrb2 : (rhoBounds .s2 a b).2 =
        (match (match some ((b - 4) / b), fhi0 with | some u, some v => some (u * v) | _, _ => none), fhi1 with
         | some u, some v => some (u * v)
         | _, _ => none).map (· / (4 : ℚ) ^ 2) := by
      by_cases h5 : (5 : ℚ) ≤ a <;> by_cases h6 : (6 : ℚ) ≤ a <;>
        simp [rhoBounds, Case.s, Case.D, Case.dList, Case.mList, fhi0, fhi1, h5, h6]
    rw [hrho_eq, hrb1, hrb2]
    norm_num at f0 f1
    have f0_nn : (0 : ℝ) ≤ (flo0 : ℝ) := by exact_mod_cast f0.1
    have f1_nn : (0 : ℝ) ≤ (flo1 : ℝ) := by exact_mod_cast f1.1
    constructor
    · push_cast
      have h1 := mul_le_mul hbase_lo f0.2.1 f0_nn hbase_w_nn
      have h2 := mul_le_mul h1 f1.2.1 f1_nn (mul_nonneg hbase_w_nn (le_trans f0_nn f0.2.1))
      exact div_le_div_of_nonneg_right (by simpa [mul_assoc, Case.D] using h2) (by positivity)
    · intro u hu
      cases h0 : fhi0 with
      | none => simp [h0] at hu
      | some v0 =>
        cases h1 : fhi1 with
        | none => simp [h0, h1] at hu
        | some v1 =>
          simp only [h0, h1, Option.map_some, Option.some.injEq] at hu
          subst hu
          have hv0 := f0.2.2 v0 h0
          have hv1 := f1.2.2 v1 h1
          have hmul1 := mul_le_mul hbase_hi hv0 (le_trans f0_nn f0.2.1) (le_trans hbase_w_nn hbase_hi)
          have hmul2 := mul_le_mul hmul1 hv1 (le_trans f1_nn f1.2.1)
            (mul_nonneg (le_trans hbase_w_nn hbase_hi) (le_trans (le_trans f0_nn f0.2.1) hv0))
          push_cast
          exact div_le_div_of_nonneg_right (by simpa [mul_assoc, Case.D] using hmul2) (by positivity)
  · have f0 := hfac ⟨0, by decide⟩
    have f1 := hfac ⟨1, by decide⟩
    have f2 := hfac ⟨2, by decide⟩
    dsimp only [Case.d, Case.m] at f0 f1 f2
    have hrho_eq : rho .s3 w / (4 : ℝ) ^ Case.s3.s =
        ((w - 12) / w * (((w - 11) / |w - 13|) * ((w - 10) / |w - 14|) * ((w - 9) / |w - 15|))) / (4 : ℝ) ^ 3 := by
      change ((w - (Case.s3.D : ℝ)) / w * ∏ i : Fin 3, (w - (Case.s3.d i : ℝ)) / |w - (Case.s3.m i : ℝ)|) / (4 : ℝ) ^ 3 = _
      rw [Fin.prod_univ_three]
      norm_num [Case.D, Case.d, Case.m]
    set flo0 : ℚ := if (13 : ℚ) ≤ a then (b - 11) / (b - 13) else (a - 11) / (13 - a)
    set flo1 : ℚ := if (14 : ℚ) ≤ a then (b - 10) / (b - 14) else (a - 10) / (14 - a)
    set flo2 : ℚ := if (15 : ℚ) ≤ a then (b - 9) / (b - 15) else (a - 9) / (15 - a)
    set fhi0 : Option ℚ :=
      if (13 : ℚ) ≤ a then (if a = 13 then none else some ((a - 11) / (a - 13)))
      else (if b = 13 then none else some ((b - 11) / (13 - b)))
    set fhi1 : Option ℚ :=
      if (14 : ℚ) ≤ a then (if a = 14 then none else some ((a - 10) / (a - 14)))
      else (if b = 14 then none else some ((b - 10) / (14 - b)))
    set fhi2 : Option ℚ :=
      if (15 : ℚ) ≤ a then (if a = 15 then none else some ((a - 9) / (a - 15)))
      else (if b = 15 then none else some ((b - 9) / (15 - b)))
    have hrb1 : (rhoBounds .s3 a b).1 = ((a - 12) / a * flo0 * flo1 * flo2) / (4 : ℚ) ^ 3 := by
      by_cases h13 : (13 : ℚ) ≤ a <;> by_cases h14 : (14 : ℚ) ≤ a <;> by_cases h15 : (15 : ℚ) ≤ a <;>
        simp [rhoBounds, Case.s, Case.D, Case.dList, Case.mList, flo0, flo1, flo2, h13, h14, h15]
    have hrb2 : (rhoBounds .s3 a b).2 =
        (match (match (match some ((b - 12) / b), fhi0 with | some u, some v => some (u * v) | _, _ => none), fhi1 with
                | some u, some v => some (u * v) | _, _ => none), fhi2 with
         | some u, some v => some (u * v)
         | _, _ => none).map (· / (4 : ℚ) ^ 3) := by
      by_cases h13 : (13 : ℚ) ≤ a <;> by_cases h14 : (14 : ℚ) ≤ a <;> by_cases h15 : (15 : ℚ) ≤ a <;>
        simp [rhoBounds, Case.s, Case.D, Case.dList, Case.mList, fhi0, fhi1, fhi2, h13, h14, h15]
    rw [hrho_eq, hrb1, hrb2]
    norm_num at f0 f1 f2
    have f0_nn : (0 : ℝ) ≤ (flo0 : ℝ) := by exact_mod_cast f0.1
    have f1_nn : (0 : ℝ) ≤ (flo1 : ℝ) := by exact_mod_cast f1.1
    have f2_nn : (0 : ℝ) ≤ (flo2 : ℝ) := by exact_mod_cast f2.1
    constructor
    · push_cast
      have h1 := mul_le_mul hbase_lo f0.2.1 f0_nn hbase_w_nn
      have h2 := mul_le_mul h1 f1.2.1 f1_nn (mul_nonneg hbase_w_nn (le_trans f0_nn f0.2.1))
      have h3 := mul_le_mul h2 f2.2.1 f2_nn
        (mul_nonneg (mul_nonneg hbase_w_nn (le_trans f0_nn f0.2.1)) (le_trans f1_nn f1.2.1))
      exact div_le_div_of_nonneg_right (by simpa [mul_assoc, Case.D] using h3) (by positivity)
    · intro u hu
      cases h0 : fhi0 with
      | none => simp [h0] at hu
      | some v0 =>
        cases h1 : fhi1 with
        | none => simp [h0, h1] at hu
        | some v1 =>
          cases h2 : fhi2 with
          | none => simp [h0, h1, h2] at hu
          | some v2 =>
            simp only [h0, h1, h2, Option.map_some, Option.some.injEq] at hu
            subst hu
            have hv0 := f0.2.2 v0 h0
            have hv1 := f1.2.2 v1 h1
            have hv2 := f2.2.2 v2 h2
            have hw1 := le_trans f0_nn f0.2.1
            have hw2 := le_trans f1_nn f1.2.1
            have hw3 := le_trans f2_nn f2.2.1
            have hb_nn := le_trans hbase_w_nn hbase_hi
            have hm1 := mul_le_mul hbase_hi hv0 hw1 hb_nn
            have hm2 := mul_le_mul hm1 hv1 hw2 (mul_nonneg hb_nn (le_trans hw1 hv0))
            have hm3 := mul_le_mul hm2 hv2 hw3
              (mul_nonneg (mul_nonneg hb_nn (le_trans hw1 hv0)) (le_trans hw2 hv1))
            push_cast
            exact div_le_div_of_nonneg_right (by simpa [mul_assoc, Case.D] using hm3) (by positivity)

/-- Computable single-leaf check for `∀ w ∈ [a, b], Psi c w ≤ target`. -/
def checkLeaf (c : Case) (a b target : ℚ) : Bool :=
  let (rlo, rhi) := rhoBounds c a b
  if decide (1 ≤ rlo) then
    decide ((psiEnclose c b 6).hi ≤ target)
  else match rhi with
  | none => false
  | some u =>
    if decide (u ≤ 1) then
      decide ((psiEnclose c a 6).hi ≤ target)
    else if decide (0 < u) then
      decide ((psiEnclose c a 6).hi + (b - a) * (logEnclose u 6).hi ≤ target)
    else
      false

/-- Computable binary bisection check (bounded depth `fuel`) for `∀ w ∈ [a, b], Psi c w ≤ target`. -/
def checkBisect (c : Case) (a b target : ℚ) : ℕ → Bool
  | 0 => checkLeaf c a b target
  | fuel + 1 =>
    if checkLeaf c a b target then true
    else
      let mid := (a + b) / 2
      checkBisect c a mid target fuel && checkBisect c mid b target fuel

lemma continuous_Psi (c : Case) : Continuous (Psi c) := by
  unfold Psi
  have h1 : Continuous (fun w : ℝ => ell (c.D : ℝ) + ell (w - (c.D : ℝ)) - ell w - (c.s : ℝ) * w * Real.log 2) :=
    (((continuous_const.add (continuous_ell.comp (continuous_id.sub continuous_const))).sub continuous_ell).sub
      ((continuous_const.mul continuous_id).mul continuous_const))
  have hterm : ∀ i : Fin c.s, Continuous (fun w : ℝ =>
      ell (c.d i : ℝ) - ell ((c.d i : ℝ) - w) + ell ((c.m i : ℝ) - w) + ((c.m i : ℝ) - w) * Real.log 2) :=
    fun i =>
      (((continuous_const.sub (continuous_ell.comp (continuous_const.sub continuous_id))).add
        (continuous_ell.comp (continuous_const.sub continuous_id))).add
        ((continuous_const.sub continuous_id).mul continuous_const))
  have h2 : Continuous (fun w : ℝ => ∑ i : Fin c.s,
      (ell (c.d i : ℝ) - ell ((c.d i : ℝ) - w) + ell ((c.m i : ℝ) - w) + ((c.m i : ℝ) - w) * Real.log 2)) := by
    cases c
    · change Continuous (fun w : ℝ => ∑ i : Fin 2, _)
      simp_rw [Fin.sum_univ_two]
      exact (hterm ⟨0, by decide⟩).add (hterm ⟨1, by decide⟩)
    · change Continuous (fun w : ℝ => ∑ i : Fin 3, _)
      simp_rw [Fin.sum_univ_three]
      exact ((hterm ⟨0, by decide⟩).add (hterm ⟨1, by decide⟩)).add (hterm ⟨2, by decide⟩)
  exact h1.add h2

lemma checkLeaf_sound (c : Case) (a b target : ℚ) (hab : a < b)
    (hm1 : (c.m1 : ℚ) ≤ a)
    (hno : ∀ i : Fin c.s, (c.m i : ℚ) ≤ a ∨ b ≤ (c.m i : ℚ))
    (hok : checkLeaf c a b target = true) :
    ∀ w : ℝ, (a : ℝ) ≤ w → w ≤ (b : ℝ) → Psi c w ≤ (target : ℝ) := by
  have hderiv := (N3_Psi_deriv_and_tail_decrease c).1
  have hrb := rhoBounds_sound c a b hab hm1 hno
  have hcont : ContinuousOn (Psi c) (Set.Icc (a : ℝ) (b : ℝ)) := (continuous_Psi c).continuousOn
  have hdiff : ∀ x ∈ Set.Ioo (a : ℝ) (b : ℝ),
      HasDerivAt (Psi c) (Real.log (rho c x / (4 : ℝ) ^ c.s)) x := by
    intro x hx
    have hxm1 : (c.m1 : ℝ) < x := lt_of_le_of_lt (by exact_mod_cast hm1) hx.1
    have hne : ∀ i : Fin c.s, x ≠ (c.m i : ℝ) := by
      intro i
      rcases hno i with h | h
      · have : (c.m i : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
        linarith [hx.1]
      · have : (b : ℝ) ≤ (c.m i : ℝ) := by exact_mod_cast h
        linarith [hx.2]
    exact hderiv x hxm1 hne
  unfold checkLeaf at hok
  rcases hrb_eq : rhoBounds c a b with ⟨rlo, rhi⟩
  rw [hrb_eq] at hok hrb
  dsimp only at hok hrb
  split_ifs at hok with h1
  · have h1' : (1 : ℚ) ≤ rlo := of_decide_eq_true h1
    have hpsi_b : (psiEnclose c b 6).hi ≤ target := of_decide_eq_true hok
    have hmono : MonotoneOn (Psi c) (Set.Icc (a : ℝ) (b : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
      · intro x hx; rw [interior_Icc] at hx
        exact (hdiff x hx).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hdiff x hx).deriv]
        have hle : (1 : ℝ) ≤ rho c x / (4 : ℝ) ^ c.s :=
          le_trans (by exact_mod_cast h1') (hrb x hx.1 hx.2).1
        exact Real.log_nonneg hle
    intro w hwa hwb
    have hle := hmono ⟨hwa, hwb⟩ ⟨le_of_lt (by exact_mod_cast hab), le_rfl⟩ hwb
    exact le_trans hle (le_trans (psiEnclose_sound c b 6).2 (by exact_mod_cast hpsi_b))
  · cases rhi with
    | none => simp at hok
    | some u =>
      dsimp only at hok
      split_ifs at hok with hu1 hu0
      · have hu1' : u ≤ 1 := of_decide_eq_true hu1
        have hpsi_a : (psiEnclose c a 6).hi ≤ target := of_decide_eq_true hok
        have hanti : AntitoneOn (Psi c) (Set.Icc (a : ℝ) (b : ℝ)) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
          · intro x hx; rw [interior_Icc] at hx
            exact (hdiff x hx).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Icc] at hx
            rw [(hdiff x hx).deriv]
            have hle : rho c x / (4 : ℝ) ^ c.s ≤ 1 :=
              le_trans ((hrb x hx.1 hx.2).2 u rfl) (by exact_mod_cast hu1')
            exact Real.log_nonpos (by
              have h1' : 0 ≤ rho c x / (4 : ℝ) ^ c.s := by
                have hxm1 : (c.m1 : ℝ) < x := lt_of_le_of_lt (by exact_mod_cast hm1) hx.1
                have hD_lt : (c.D : ℝ) < (c.m1 : ℝ) := by cases c <;> norm_num [Case.D, Case.m1]
                have hd_lt : ∀ i : Fin c.s, (c.d i : ℝ) < (c.m1 : ℝ) := by
                  cases c <;> intro i <;> fin_cases i <;> norm_num [Case.d, Case.m1]
                unfold rho
                exact div_nonneg (mul_nonneg (div_nonneg (by linarith) (by
                  have : (0 : ℝ) < (c.m1 : ℝ) := by cases c <;> norm_num [Case.m1]
                  linarith))
                  (Finset.prod_nonneg fun i _ => div_nonneg (by linarith [hd_lt i]) (abs_nonneg _)))
                  (by positivity)
              exact h1') hle
        intro w hwa hwb
        have hle := hanti ⟨le_rfl, le_of_lt (by exact_mod_cast hab)⟩ ⟨hwa, hwb⟩ hwa
        exact le_trans hle (le_trans (psiEnclose_sound c a 6).2 (by exact_mod_cast hpsi_a))
      · have hu0' : 0 < u := of_decide_eq_true hu0
        have hmvt : (psiEnclose c a 6).hi + (b - a) * (logEnclose u 6).hi ≤ target := of_decide_eq_true hok
        set L : ℝ := ((logEnclose u 6).hi : ℝ)
        have hL_nn : 0 ≤ L := by
          have hu1_gt : (1 : ℝ) < (u : ℝ) := by
            have : ¬ u ≤ 1 := fun h => hu1 (decide_eq_true h)
            exact_mod_cast lt_of_not_ge this
          have hlog_pos : 0 < Real.log (u : ℝ) := Real.log_pos hu1_gt
          exact le_of_lt (lt_of_lt_of_le hlog_pos (N1_log_rat_enclosure_sound u hu0' 6).2)
        have hanti : AntitoneOn (fun x => Psi c x - L * x) (Set.Icc (a : ℝ) (b : ℝ)) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          · exact hcont.sub (continuousOn_const.mul continuousOn_id)
          · intro x hx; rw [interior_Icc] at hx
            exact ((hdiff x hx).fun_sub ((hasDerivAt_id x).const_mul L)).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Icc] at hx
            have hd_sub := (hdiff x hx).fun_sub (by simpa using (hasDerivAt_id x).const_mul L)
            rw [hd_sub.deriv]
            have hrho_pos : 0 < rho c x / (4 : ℝ) ^ c.s := by
              have hxm1 : (c.m1 : ℝ) < x := lt_of_le_of_lt (by exact_mod_cast hm1) hx.1
              have hD_lt : (c.D : ℝ) < (c.m1 : ℝ) := by cases c <;> norm_num [Case.D, Case.m1]
              have hd_lt : ∀ i : Fin c.s, (c.d i : ℝ) < (c.m1 : ℝ) := by
                cases c <;> intro i <;> fin_cases i <;> norm_num [Case.d, Case.m1]
              have hne : ∀ i : Fin c.s, x ≠ (c.m i : ℝ) := by
                intro i; rcases hno i with h | h
                · have : (c.m i : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
                  linarith [hx.1]
                · have : (b : ℝ) ≤ (c.m i : ℝ) := by exact_mod_cast h
                  linarith [hx.2]
              unfold rho
              exact div_pos (mul_pos (div_pos (by linarith) (by
                have : (0 : ℝ) < (c.m1 : ℝ) := by cases c <;> norm_num [Case.m1]
                linarith))
                (Finset.prod_pos fun i _ => div_pos (by linarith [hd_lt i]) (abs_pos.mpr (sub_ne_zero.mpr (hne i)))))
                (by positivity)
            have hlog_le : Real.log (rho c x / (4 : ℝ) ^ c.s) ≤ L :=
              le_trans (Real.log_le_log hrho_pos ((hrb x hx.1 hx.2).2 u rfl))
                (N1_log_rat_enclosure_sound u hu0' 6).2
            linarith
        intro w hwa hwb
        have hle := hanti ⟨le_rfl, le_of_lt (by exact_mod_cast hab)⟩ ⟨hwa, hwb⟩ hwa
        have hstep : Psi c w ≤ Psi c (a : ℝ) + L * ((b : ℝ) - (a : ℝ)) := by
          have : L * (w - (a : ℝ)) ≤ L * ((b : ℝ) - (a : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hL_nn
          linarith
        have hpa := (psiEnclose_sound c a 6).2
        have hmvtR : ((psiEnclose c a 6).hi : ℝ) + ((b : ℝ) - (a : ℝ)) * L ≤ (target : ℝ) := by
          dsimp only [L]; exact_mod_cast hmvt
        linarith

lemma checkBisect_sound (c : Case) :
    ∀ fuel (a b target : ℚ), a < b → (c.m1 : ℚ) ≤ a →
      (∀ i : Fin c.s, (c.m i : ℚ) ≤ a ∨ b ≤ (c.m i : ℚ)) →
      checkBisect c a b target fuel = true →
      ∀ w : ℝ, (a : ℝ) ≤ w → w ≤ (b : ℝ) → Psi c w ≤ (target : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b target hab hm1 hno hok
    exact checkLeaf_sound c a b target hab hm1 hno hok
  | succ fuel' ih =>
    intro a b target hab hm1 hno hok w hwa hwb
    unfold checkBisect at hok
    split_ifs at hok with hleaf
    · exact checkLeaf_sound c a b target hab hm1 hno hleaf w hwa hwb
    · rw [Bool.and_eq_true] at hok
      set mid : ℚ := (a + b) / 2
      have ham : a < mid := by dsimp [mid]; linarith
      have hmb : mid < b := by dsimp [mid]; linarith
      have hnoL : ∀ i : Fin c.s, (c.m i : ℚ) ≤ a ∨ mid ≤ (c.m i : ℚ) := fun i =>
        (hno i).imp id (fun h => le_trans (le_of_lt hmb) h)
      have hnoR : ∀ i : Fin c.s, (c.m i : ℚ) ≤ mid ∨ b ≤ (c.m i : ℚ) := fun i =>
        (hno i).imp (fun h => le_trans h (le_of_lt ham)) id
      by_cases hw : w ≤ (mid : ℝ)
      · exact ih a mid target ham hm1 hnoL hok.1 w hwa hw
      · exact ih mid b target hmb (le_trans hm1 (le_of_lt ham)) hnoR hok.2 w (le_of_not_ge hw) hwb

-- Kernel-checked bisection certificates (only `decide +kernel`, zero `native_decide`)
lemma cert_s2_5_6 : checkBisect .s2 5 6 (A_bound .s2) 13 = true := by decide +kernel
lemma cert_s2_6_7 : checkBisect .s2 6 7 (Bstar_bound .s2) 10 = true := by decide +kernel
lemma cert_s2_m1  : Psi_m1_bound .s2 ≤ (psiEnclose .s2 5 6).lo := by decide +kernel

lemma cert_s3_13_14 : checkBisect .s3 13 14 (A_bound .s3) 13 = true := by decide +kernel
lemma cert_s3_14_15 : checkBisect .s3 14 15 (Bstar_bound .s3) 10 = true := by decide +kernel
lemma cert_s3_15_16 : checkBisect .s3 15 16 (Bstar_bound .s3) 12 = true := by decide +kernel
lemma cert_s3_m1    : Psi_m1_bound .s3 ≤ (psiEnclose .s3 13 6).lo := by decide +kernel

lemma Psi_tail_antitone (c : Case) :
    AntitoneOn (Psi c) (Set.Ici ((c.ms : ℝ) + 1)) := by
  have ⟨hd, ⟨δ, hδ, hneg⟩⟩ := N3_Psi_deriv_and_tail_decrease c
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (continuous_Psi c).continuousOn
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hxm1 : (c.m1 : ℝ) < x := by
      have : (c.m1 : ℝ) < (c.ms : ℝ) + 1 := by cases c <;> norm_num [Case.m1, Case.ms]
      linarith
    have hne : ∀ i : Fin c.s, x ≠ (c.m i : ℝ) := by
      intro i
      have : (c.m i : ℝ) < (c.ms : ℝ) + 1 := by
        cases c <;> fin_cases i <;> norm_num [Case.m, Case.ms]
      linarith
    exact (hd x hxm1 hne).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hxm1 : (c.m1 : ℝ) < x := by
      have : (c.m1 : ℝ) < (c.ms : ℝ) + 1 := by cases c <;> norm_num [Case.m1, Case.ms]
      linarith
    have hne : ∀ i : Fin c.s, x ≠ (c.m i : ℝ) := by
      intro i
      have : (c.m i : ℝ) < (c.ms : ℝ) + 1 := by
        cases c <;> fin_cases i <;> norm_num [Case.m, Case.ms]
      linarith
    rw [(hd x hxm1 hne).deriv]
    linarith [hneg x (le_of_lt hx)]

/-- Blueprint `N4` (v3, §5 item 3 & Table 5.1): Bisection certificate bounds for
`A_s = sup_{w ≥ m_1} Ψ_s(w)`, `B_s* = sup_{w ≥ m_2} Ψ_s(w)`, and `Ψ_s(m_1)`. -/
theorem N4_Psi_sup_and_endpoint_bounds (c : Case) :
    (∀ w : ℝ, (c.m1 : ℝ) ≤ w → Psi c w ≤ (A_bound c : ℝ)) ∧
    (∀ w : ℝ, (c.m2 : ℝ) ≤ w → Psi c w ≤ (Bstar_bound c : ℝ)) ∧
    A_const c ≤ (A_bound c : ℝ) ∧
    Bstar_const c ≤ (Bstar_bound c : ℝ) ∧
    (Psi_m1_bound c : ℝ) ≤ Psi c (c.m1 : ℝ) := by
  have hB : ∀ w : ℝ, (c.m2 : ℝ) ≤ w → Psi c w ≤ (Bstar_bound c : ℝ) := by
    cases c
    · intro w hw
      have hw6 : (6 : ℝ) ≤ w := by simpa [Case.m2] using hw
      by_cases hw7 : w ≤ 7
      · exact checkBisect_sound .s2 10 6 7 (Bstar_bound .s2) (by norm_num) (by norm_num [Case.m1])
          (fun i => by fin_cases i <;> norm_num [Case.m]) cert_s2_6_7 w hw6 hw7
      · have h7 : (7 : ℝ) ≤ w := le_of_not_ge hw7
        have hanti := Psi_tail_antitone .s2
        have h7mem : (7 : ℝ) ∈ Set.Ici ((Case.s2.ms : ℝ) + 1) := by norm_num [Case.ms]
        have hwmem : w ∈ Set.Ici ((Case.s2.ms : ℝ) + 1) := by
          rw [Set.mem_Ici]; norm_num [Case.ms]; linarith
        have hle : Psi .s2 w ≤ Psi .s2 7 := hanti h7mem hwmem h7
        exact le_trans hle (checkBisect_sound .s2 10 6 7 (Bstar_bound .s2) (by norm_num)
          (by norm_num [Case.m1]) (fun i => by fin_cases i <;> norm_num [Case.m]) cert_s2_6_7 7
          (by norm_num) le_rfl)
    · intro w hw
      have hw14 : (14 : ℝ) ≤ w := by simpa [Case.m2] using hw
      by_cases hw15 : w ≤ 15
      · exact checkBisect_sound .s3 10 14 15 (Bstar_bound .s3) (by norm_num) (by norm_num [Case.m1])
          (fun i => by fin_cases i <;> norm_num [Case.m]) cert_s3_14_15 w hw14 hw15
      · by_cases hw16 : w ≤ 16
        · exact checkBisect_sound .s3 12 15 16 (Bstar_bound .s3) (by norm_num) (by norm_num [Case.m1])
            (fun i => by fin_cases i <;> norm_num [Case.m]) cert_s3_15_16 w (le_of_not_ge hw15) hw16
        · have h16 : (16 : ℝ) ≤ w := le_of_not_ge hw16
          have hanti := Psi_tail_antitone .s3
          have h16mem : (16 : ℝ) ∈ Set.Ici ((Case.s3.ms : ℝ) + 1) := by norm_num [Case.ms]
          have hwmem : w ∈ Set.Ici ((Case.s3.ms : ℝ) + 1) := by
            rw [Set.mem_Ici]; norm_num [Case.ms]; linarith
          have hle : Psi .s3 w ≤ Psi .s3 16 := hanti h16mem hwmem h16
          exact le_trans hle (checkBisect_sound .s3 12 15 16 (Bstar_bound .s3) (by norm_num)
            (by norm_num [Case.m1]) (fun i => by fin_cases i <;> norm_num [Case.m]) cert_s3_15_16 16
            (by norm_num) le_rfl)
  have hA : ∀ w : ℝ, (c.m1 : ℝ) ≤ w → Psi c w ≤ (A_bound c : ℝ) := by
    have hBA : (Bstar_bound c : ℝ) ≤ (A_bound c : ℝ) := by
      cases c <;> norm_num [Bstar_bound, A_bound]
    cases c
    · intro w hw
      have hw5 : (5 : ℝ) ≤ w := by simpa [Case.m1] using hw
      by_cases hw6 : w ≤ 6
      · exact checkBisect_sound .s2 13 5 6 (A_bound .s2) (by norm_num) (by norm_num [Case.m1])
          (fun i => by fin_cases i <;> norm_num [Case.m]) cert_s2_5_6 w hw5 hw6
      · exact le_trans (hB w (by simpa [Case.m2] using le_of_not_ge hw6)) hBA
    · intro w hw
      have hw13 : (13 : ℝ) ≤ w := by simpa [Case.m1] using hw
      by_cases hw14 : w ≤ 14
      · exact checkBisect_sound .s3 13 13 14 (A_bound .s3) (by norm_num) (by norm_num [Case.m1])
          (fun i => by fin_cases i <;> norm_num [Case.m]) cert_s3_13_14 w hw13 hw14
      · exact le_trans (hB w (by simpa [Case.m2] using le_of_not_ge hw14)) hBA
  have hA_sup : A_const c ≤ (A_bound c : ℝ) := by
    unfold A_const
    refine csSup_le ⟨Psi c (c.m1 : ℝ), (c.m1 : ℝ), Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hA w hw
  have hB_sup : Bstar_const c ≤ (Bstar_bound c : ℝ) := by
    unfold Bstar_const
    refine csSup_le ⟨Psi c (c.m2 : ℝ), (c.m2 : ℝ), Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hB w hw
  have hm1 : (Psi_m1_bound c : ℝ) ≤ Psi c (c.m1 : ℝ) := by
    cases c
    · have hc : (Psi_m1_bound .s2 : ℝ) ≤ ((psiEnclose .s2 5 6).lo : ℝ) := by exact_mod_cast cert_s2_m1
      exact le_trans hc (by simpa [Case.m1] using (psiEnclose_sound .s2 5 6).1)
    · have hc : (Psi_m1_bound .s3 : ℝ) ≤ ((psiEnclose .s3 13 6).lo : ℝ) := by exact_mod_cast cert_s3_m1
      exact le_trans hc (by simpa [Case.m1] using (psiEnclose_sound .s3 13 6).1)
  exact ⟨hA, hB, hA_sup, hB_sup, hm1⟩

/-- Blueprint `N5` (v3, Table 5.1): Key strict inequalities
`G_s - d* - A_s > 0`, `B_2* < Ψ_2(5) - 1/40`, and `B_3* < Ψ_3(13)`. -/
theorem N5_key_inequalities (c : Case) :
    0 < G_const c - (c.dStar : ℝ) - A_const c ∧
      (match c with
        | .s2 => Bstar_const .s2 < Psi .s2 5 - (1 / 40 : ℝ)
        | .s3 => Bstar_const .s3 < Psi .s3 13) := by
  have hG := N2_G_lower_bound c
  have ⟨_, _, hA, hB, hm1⟩ := N4_Psi_sup_and_endpoint_bounds c
  cases c
  · simp only [Case.dStar, Case.m1, G_bound, A_bound, Bstar_bound, Psi_m1_bound] at hG hA hB hm1 ⊢
    norm_num at hG hA hB hm1 ⊢
    constructor <;> linarith
  · simp only [Case.dStar, Case.m1, G_bound, A_bound, Bstar_bound, Psi_m1_bound] at hG hA hB hm1 ⊢
    norm_num at hG hA hB hm1 ⊢
    constructor <;> linarith

end CatalanIrrationality
