import CatalanIrrationalityLean.Approximants
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Blueprint §2.1: Denominator clearing (`D1`–`D4`, v2 Lemma 3)
-/

namespace CatalanIrrationality

open scoped BigOperators Nat

lemma binDigitSum_two_mul (m : ℕ) : binDigitSum (2 * m) = binDigitSum m := by
  unfold binDigitSum
  by_cases hm : m = 0
  · simp [hm]
  · rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * m)]
    have hmod : 2 * m % 2 = 0 := by omega
    have hdiv : 2 * m / 2 = m := by omega
    rw [hmod, hdiv, List.sum_cons, zero_add]

lemma binDigitSum_le_log_add_one (m N : ℕ) (hm : m ≤ N) :
    binDigitSum m ≤ Nat.log 2 (N + 1) + 1 := by
  unfold binDigitSum
  have hlen : (Nat.digits 2 m).sum ≤ (Nat.digits 2 m).length := by
    have haux : ∀ l : List ℕ, (∀ d ∈ l, d ≤ 1) → l.sum ≤ l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h
        have ha : a ≤ 1 := h a (List.mem_cons_self ..)
        have ht : t.sum ≤ t.length := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
        simp; omega
    exact haux _ fun d hd => Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num : 1 < 2) hd)
  by_cases hm0 : m = 0
  · simp [hm0]
  · rw [Nat.length_digits 2 m (by norm_num : 1 < 2) hm0] at hlen
    exact le_trans hlen (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)

lemma padicValNat_two_centralBinom (m : ℕ) :
    padicValNat 2 (Nat.centralBinom m) = binDigitSum m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  have h := sub_one_mul_multiplicity_choose_eq_sub_sum_digits' (p := 2) (n := m) (k := m)
  simp only [Nat.reduceSub, one_mul] at h
  rw [Nat.padicValNat_def, h, show m + m = 2 * m by omega]
  change binDigitSum m + binDigitSum m - binDigitSum (2 * m) = binDigitSum m
  rw [binDigitSum_two_mul]
  omega

lemma qCoeff_ne_zero (c : Case) (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ c.J n) :
    qCoeff c n j ≠ 0 := by
  have hB1 := B1_param_identities c n hn
  have hj_Dn : j ≤ c.D * n := le_trans hj hB1.2.2.2.1
  have hdi : ∀ i : Fin c.s, j ≤ c.d i * n + 1 := fun i => le_trans hj (hB1.2.2.2.2 i)
  unfold qCoeff
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
  · exact pow_ne_zero _ (by norm_num)
  · exact_mod_cast (Nat.choose_pos hj_Dn).ne'
  · positivity
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have hfp : 0 < fallingProd (c.d i * n + 1) j := by
      unfold fallingProd
      exact Finset.prod_pos fun r hr => by
        have := Finset.mem_range.mp hr
        have := hdi i
        omega
    exact_mod_cast hfp.ne'
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact_mod_cast (oddDoubleFact_pos _).ne'

lemma fallingProd_eq_choose_mul_factorial (N j : ℕ) (hj : j ≤ N) :
    fallingProd N j = Nat.choose N j * Nat.factorial j := by
  have h1 := fallingProd_mul_factorial N j hj
  have h2 := Nat.choose_mul_factorial_mul_factorial hj
  have hne : Nat.factorial (N - j) ≠ 0 := Nat.factorial_ne_zero _
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (N - j))
  calc fallingProd N j * Nat.factorial (N - j) = Nat.factorial N := h1
    _ = Nat.choose N j * Nat.factorial j * Nat.factorial (N - j) := h2.symm

lemma oddDoubleFact_mul_two_pow_mul_factorial (r : ℕ) :
    oddDoubleFact r * 2 ^ r * Nat.factorial r = Nat.factorial (2 * r) := by
  induction r with
  | zero => simp [oddDoubleFact]
  | succ r ih =>
    rw [oddDoubleFact_succ, Nat.pow_succ, Nat.factorial_succ]
    have h2 : Nat.factorial (2 * (r + 1)) = (2 * r + 2) * ((2 * r + 1) * Nat.factorial (2 * r)) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [h2, ← ih]
    ring

lemma oddDoubleFact_val_odd (p r : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    multiplicity p (oddDoubleFact r) =
      multiplicity p (Nat.factorial (2 * r)) - multiplicity p (Nat.factorial r) := by
  have h := oddDoubleFact_mul_two_pow_mul_factorial r
  have h1 : multiplicity p (oddDoubleFact r * 2 ^ r * Nat.factorial r) =
      multiplicity p (oddDoubleFact r) + multiplicity p (2 ^ r) + multiplicity p (Nat.factorial r) := by
    rw [Nat.multiplicity_mul (mul_ne_zero (oddDoubleFact_pos r).ne' (pow_ne_zero _ (by norm_num)))
        (Nat.factorial_ne_zero r),
      Nat.multiplicity_mul (oddDoubleFact_pos r).ne' (pow_ne_zero _ (by norm_num))]
  have h2 : multiplicity p (2 ^ r) = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact multiplicity_prime_prime_pow r hodd
  rw [h2, add_zero] at h1
  rw [← h, h1]
  omega

lemma multiplicity_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ) [Fact p.Prime]
    (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity p (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    rw [Nat.multiplicity_mul ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma padicValInt_qCoeff_eq (c : Case) (n j p : ℕ) (hn : 1 ≤ n) (hj : j ≤ c.J n)
    [hp : Fact p.Prime] :
    padicValInt p (qCoeff c n j) =
      multiplicity p (Nat.choose (c.D * n) j) +
      multiplicity p (2 ^ (c.s * j)) +
      (∑ i : Fin c.s, multiplicity p (fallingProd (c.d i * n + 1) j)) +
      (∑ i : Fin c.s, multiplicity p (oddDoubleFact (c.m i * n - j))) := by
  have hB1 := B1_param_identities c n hn
  have hj_Dn : j ≤ c.D * n := le_trans hj hB1.2.2.2.1
  have hdi : ∀ i : Fin c.s, j ≤ c.d i * n + 1 := fun i => le_trans hj (hB1.2.2.2.2 i)
  have hfp_ne : ∀ i : Fin c.s, fallingProd (c.d i * n + 1) j ≠ 0 := fun i => by
    unfold fallingProd
    exact (Finset.prod_pos fun r hr => by
      have := Finset.mem_range.mp hr; have := hdi i; omega).ne'
  have hodd_ne : ∀ i : Fin c.s, oddDoubleFact (c.m i * n - j) ≠ 0 := fun i =>
    (oddDoubleFact_pos _).ne'
  have hnatAbs : (qCoeff c n j).natAbs =
      Nat.choose (c.D * n) j * 2 ^ (c.s * j) *
      (∏ i : Fin c.s, fallingProd (c.d i * n + 1) j) *
      (∏ i : Fin c.s, oddDoubleFact (c.m i * n - j)) := by
    unfold qCoeff
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast]
    congr 1
    · congr 1
      rw [← Nat.cast_prod, Int.natAbs_natCast]
    · rw [← Nat.cast_prod, Int.natAbs_natCast]
  rw [padicValInt, hnatAbs]
  have hch_ne : Nat.choose (c.D * n) j ≠ 0 := (Nat.choose_pos hj_Dn).ne'
  have h2_ne : 2 ^ (c.s * j) ≠ 0 := by positivity
  have hp1_ne : ∏ i : Fin c.s, fallingProd (c.d i * n + 1) j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hfp_ne i
  have hp2_ne : ∏ i : Fin c.s, oddDoubleFact (c.m i * n - j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hodd_ne i
  rw [Nat.multiplicity_mul (mul_ne_zero (mul_ne_zero hch_ne h2_ne) hp1_ne) hp2_ne,
    Nat.multiplicity_mul (mul_ne_zero hch_ne h2_ne) hp1_ne,
    Nat.multiplicity_mul hch_ne h2_ne,
    multiplicity_prod _ _ p (fun i _ => hfp_ne i),
    multiplicity_prod _ _ p (fun i _ => hodd_ne i)]

lemma padicValInt_QCoeff_eq (c : Case) (n j p : ℕ) (hn : 1 ≤ n) (hj : j ≤ c.J n)
    [hp : Fact p.Prime] :
    padicValInt p (QCoeff c n j) + multiplicity p (gcdCoeff c n) = padicValInt p (qCoeff c n j) := by
  have hB3 := B3_gcd_and_series c n hn
  have hgcd_pos : 0 < gcdCoeff c n := hB3.1
  have hdvd_nat : gcdCoeff c n ∣ (qCoeff c n j).natAbs :=
    Finset.gcd_dvd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hdvd_int : (gcdCoeff c n : ℤ) ∣ qCoeff c n j :=
    Int.natCast_dvd.mpr hdvd_nat
  have hmul : (gcdCoeff c n : ℤ) * QCoeff c n j = qCoeff c n j := by
    unfold QCoeff
    exact Int.mul_ediv_cancel' hdvd_int
  have hQ_ne : QCoeff c n j ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact qCoeff_ne_zero c n j hn hj hmul.symm
  have hval := padicValInt.mul (p := p) (Int.natCast_ne_zero.mpr hgcd_pos.ne') hQ_ne
  rw [hmul, padicValInt.of_nat] at hval
  omega

/-- Blueprint `D1` (v2, Lemma 3, `p = 2`): 2-adic valuation bounds for `Q_j 4⁻ˢʲ`
and Kummer's identity `v_2(C(2m, m)) = σ(m)`. -/
theorem D1_two_adic_bounds (c : Case) (n : ℕ) (hn : 1 ≤ n) :
    (∀ j ≤ c.J n,
      (padicValInt 2 (QCoeff c n j) : ℤ) - 2 * (c.s : ℤ) * (j : ℤ) ≥
        -((c.s : ℤ) * ((Nat.log 2 (c.D * n + 1) + 1 : ℕ) : ℤ))) ∧
    (∀ m ≤ c.D * n, padicValNat 2 (Nat.centralBinom m) = binDigitSum m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, fun m _ => padicValNat_two_centralBinom m⟩
  intro j hj
  have hB1 := B1_param_identities c n hn
  have hB3 := B3_gcd_and_series c n hn
  have hgcd_v2 : multiplicity 2 (gcdCoeff c n) = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    intro h2
    obtain ⟨k, hk⟩ := hB3.2.1
    omega
  have hQ_v2 : padicValInt 2 (QCoeff c n j) = padicValInt 2 (qCoeff c n j) := by
    have h := padicValInt_QCoeff_eq c n j 2 hn hj
    omega
  rw [hQ_v2, padicValInt_qCoeff_eq c n j 2 hn hj]
  have h2pow : multiplicity 2 (2 ^ (c.s * j)) = c.s * j := Nat.multiplicity_prime_pow (c.s * j)
  have hfp_ge : ∀ i : Fin c.s, j - binDigitSum j ≤ multiplicity 2 (fallingProd (c.d i * n + 1) j) := by
    intro i
    have hdi : j ≤ c.d i * n + 1 := le_trans hj (hB1.2.2.2.2 i)
    rw [fallingProd_eq_choose_mul_factorial _ j hdi,
      Nat.multiplicity_mul (Nat.choose_pos hdi).ne' (Nat.factorial_ne_zero j)]
    have hfac := Nat.Prime.sub_one_mul_multiplicity_factorial Nat.prime_two (n := j)
    simp only [Nat.reduceSub, one_mul] at hfac
    change j - (Nat.digits 2 j).sum ≤ _
    omega
  have hsum_ge : c.s * (j - binDigitSum j) ≤
      ∑ i : Fin c.s, multiplicity 2 (fallingProd (c.d i * n + 1) j) := by
    calc c.s * (j - binDigitSum j)
        = ∑ _i : Fin c.s, (j - binDigitSum j) := by simp
      _ ≤ ∑ i : Fin c.s, multiplicity 2 (fallingProd (c.d i * n + 1) j) :=
          Finset.sum_le_sum fun i _ => hfp_ge i
  have hdig_le_j : binDigitSum j ≤ j := Nat.digit_sum_le 2 j
  have hdig_le_log : binDigitSum j ≤ Nat.log 2 (c.D * n + 1) + 1 :=
    binDigitSum_le_log_add_one j (c.D * n) (le_trans hj hB1.2.2.2.1)
  have hsum_Z : (c.s : ℤ) * ((j : ℤ) - (binDigitSum j : ℤ)) ≤
      ((∑ i : Fin c.s, multiplicity 2 (fallingProd (c.d i * n + 1) j) : ℕ) : ℤ) := by
    have h1 : ((c.s * (j - binDigitSum j) : ℕ) : ℤ) ≤
        ((∑ i : Fin c.s, multiplicity 2 (fallingProd (c.d i * n + 1) j) : ℕ) : ℤ) := by
      exact_mod_cast hsum_ge
    rw [Nat.cast_mul, Nat.cast_sub hdig_le_j] at h1
    exact h1
  have hlog_Z : (binDigitSum j : ℤ) ≤ ((Nat.log 2 (c.D * n + 1) + 1 : ℕ) : ℤ) := by
    exact_mod_cast hdig_le_log
  have hcs_nn : (0 : ℤ) ≤ (c.s : ℤ) := Nat.cast_nonneg _
  have hch_nn : (0 : ℤ) ≤ (multiplicity 2 (Nat.choose (c.D * n) j) : ℤ) := Nat.cast_nonneg _
  have hodd_nn : (0 : ℤ) ≤ ((∑ i : Fin c.s, multiplicity 2 (oddDoubleFact (c.m i * n - j)) : ℕ) : ℤ) := Nat.cast_nonneg _
  rw [h2pow, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
  nlinarith

/-- Blueprint `D2` (v2, Lemma 3, odd `p` first half): `p`-adic valuation upper bounds
for `C(2m, m)` with `m ≤ Dn`. -/
theorem D2_odd_prime_centralBinom_val (c : Case) (n m p : ℕ) (hn : 1 ≤ n)
    (hm : m ≤ c.D * n) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    padicValNat p (Nat.centralBinom m) ≤ Nat.log p (2 * c.D * n) ∧
      (2 * c.D * n < p * p →
        padicValNat p (Nat.centralBinom m) ≤ 1 ∧
        (padicValNat p (Nat.centralBinom m) = 1 → p ≤ 2 * m)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hval_le_log : ∀ m' : ℕ, padicValNat p (Nat.centralBinom m') ≤ Nat.log p (2 * m') := by
    intro m'
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    rw [Nat.padicValNat_def, multiplicity_choose' (b := Nat.log p (m' + m') + 1) (Nat.lt_succ_self _)]
    calc ((Finset.Ico 1 (Nat.log p (m' + m') + 1)).filter (fun i => p ^ i ≤ m' % p ^ i + m' % p ^ i)).card
        ≤ (Finset.Ico 1 (Nat.log p (m' + m') + 1)).card := Finset.card_filter_le _ _
      _ = Nat.log p (m' + m') := by simp
  have h1 : padicValNat p (Nat.centralBinom m) ≤ Nat.log p (2 * c.D * n) :=
    le_trans (hval_le_log m) (Nat.log_mono_right (by linarith))
  refine ⟨h1, fun hp2 => ?_⟩
  have hlog_le_1 : Nat.log p (2 * c.D * n) ≤ 1 := by
    have hDpos : 0 < c.D := by cases c <;> decide
    have : Nat.log p (2 * c.D * n) < 2 :=
      Nat.log_lt_of_lt_pow (by positivity) (by simpa [sq] using hp2)
    omega
  refine ⟨le_trans h1 hlog_le_1, fun hv1 => ?_⟩
  by_contra hlt
  push Not at hlt
  have hlog0 : Nat.log p (2 * m) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hlt)
  have := hval_le_log m
  omega

lemma oddDoubleFact_dvd_of_odd_prime_le (p r : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2)
    (hpr : p < 2 * r) : p ∣ oddDoubleFact r := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h2 : p ≤ 2 * r := le_of_lt hpr
  have h1 : 1 ≤ multiplicity p (Nat.factorial (2 * r)) - multiplicity p (Nat.factorial r) := by
    rw [multiplicity_factorial (b := Nat.log p (2 * r) + 1) (Nat.lt_succ_self _),
      multiplicity_factorial (b := Nat.log p (2 * r) + 1)
        (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))]
    have hterm : ∀ k ∈ Finset.Ico 1 (Nat.log p (2 * r) + 1), r / p ^ k ≤ 2 * r / p ^ k :=
      fun k _ => Nat.div_le_div_right (by omega)
    have hmem1 : 1 ∈ Finset.Ico 1 (Nat.log p (2 * r) + 1) := by
      simp only [Finset.mem_Ico]
      refine ⟨le_rfl, Nat.lt_succ_of_le ?_⟩
      exact Nat.le_log_of_pow_le hp.one_lt (by simpa using h2)
    have hstrict : r / p ^ 1 + 1 ≤ 2 * r / p ^ 1 := by
      simp only [pow_one]
      have hdiv : 2 * r / p ≥ 2 * (r / p) := by
        have := Nat.div_mul_le_self r p
        have hp_pos : 0 < p := hp.pos
        have : 2 * (r / p) * p ≤ 2 * r := by linarith
        exact (Nat.le_div_iff_mul_le hp_pos).mpr this
      by_cases hq : r / p = 0
      · rw [hq]
        have : 1 ≤ 2 * r / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
        omega
      · omega
    have hsum_le : (∑ k ∈ (Finset.Ico 1 (Nat.log p (2 * r) + 1)).erase 1, r / p ^ k) ≤
        ∑ k ∈ (Finset.Ico 1 (Nat.log p (2 * r) + 1)).erase 1, 2 * r / p ^ k :=
      Finset.sum_le_sum fun k hk => hterm k (Finset.mem_of_mem_erase hk)
    have hs1 := Finset.add_sum_erase (Finset.Ico 1 (Nat.log p (2 * r) + 1)) (fun k => r / p ^ k) hmem1
    have hs2 := Finset.add_sum_erase (Finset.Ico 1 (Nat.log p (2 * r) + 1)) (fun k => 2 * r / p ^ k) hmem1
    omega
  rw [← oddDoubleFact_val_odd p r hodd] at h1
  exact dvd_of_one_le_multiplicity h1

lemma oddDoubleFact_val_eq_zero_of_lt (p r : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2)
    (h : 2 * r < p) : multiplicity p (oddDoubleFact r) = 0 := by
  rw [oddDoubleFact_val_odd p r hodd]
  have h0 : multiplicity p (Nat.factorial (2 * r)) = 0 := by
    rw [multiplicity_factorial (b := 1) (by
      have : Nat.log p (2 * r) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl h)
      omega)]
    simp
  omega

lemma oddDoubleFact_val_le_one_of_lt (p r : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2)
    (h1 : 2 * r < p * p) (h2 : 2 * r < 2 * p) : multiplicity p (oddDoubleFact r) ≤ 1 := by
  rw [oddDoubleFact_val_odd p r hodd]
  have hlog : Nat.log p (2 * r) < 2 := by
    by_cases hr : 2 * r = 0
    · simp [hr]
    · exact Nat.log_lt_of_lt_pow hr (by simpa [sq] using h1)
  rw [multiplicity_factorial (b := 2) hlog]
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton, pow_one]
  have hdiv : 2 * r / p ≤ 1 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp.out.pos).mpr (by omega))
  omega

/-- Blueprint `D3` (v2, Lemma 3, odd `p` second half): Cancellation in `q_j` for
`d_1 n + 1 < p ≤ 2Dn` and upper bound on `v_p(q_J)`. -/
theorem D3_large_prime_cancellation (c : Case) (n p : ℕ) (hn : 1 ≤ n)
    (hp : Nat.Prime p) (hp1 : c.d1 * n + 1 < p) (hp2 : p ≤ 2 * c.D * n) :
    (∀ m j : ℕ, m ≤ c.D * n → j ≤ min (c.J n) (c.D * n - m) →
      padicValNat p (Nat.centralBinom m) = 1 →
      c.s ≤ padicValInt p (qCoeff c n j)) ∧
    (c.B * n < p → padicValInt p (qCoeff c n (c.J n)) = 0) ∧
    (p ≤ c.B * n → padicValInt p (qCoeff c n (c.J n)) ≤ c.s - 1) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hodd : p ≠ 2 := by
    have : 4 ≤ c.d1 := by cases c <;> decide
    have : 4 ≤ c.d1 * n := by nlinarith
    omega
  have hp_sq : 2 * c.D * n < p * p := by
    cases c
    · dsimp [Case.d1, Case.D] at hp1 ⊢; nlinarith
    · dsimp [Case.d1, Case.D] at hp1 ⊢; nlinarith
  -- Part 1
  have hpart1 : ∀ m j : ℕ, m ≤ c.D * n → j ≤ min (c.J n) (c.D * n - m) →
      padicValNat p (Nat.centralBinom m) = 1 → c.s ≤ padicValInt p (qCoeff c n j) := by
    intro m j hm hj hv1
    have hD2 := (D2_odd_prime_centralBinom_val c n m p hn hm hp hodd).2 hp_sq
    have hp_le_2m : p ≤ 2 * m := hD2.2 hv1
    have hj_J : j ≤ c.J n := le_trans hj (min_le_left _ _)
    have hj_Dnm : j ≤ c.D * n - m := le_trans hj (min_le_right _ _)
    rw [padicValInt_qCoeff_eq c n j p hn hj_J]
    have hmi_ge : ∀ i : Fin c.s, 1 ≤ multiplicity p (oddDoubleFact (c.m i * n - j)) := by
      intro i
      have hmi_gt_D : c.D + 1 ≤ c.m i := by
        cases c <;> fin_cases i <;> decide
      have hlt : p < 2 * (c.m i * n - j) := by
        have hmj : m + j ≤ c.D * n := by omega
        have hmi_n : c.D * n + n ≤ c.m i * n := by nlinarith
        omega
      exact one_le_multiplicity_of_dvd (oddDoubleFact_pos _).ne'
        (oddDoubleFact_dvd_of_odd_prime_le p _ hp hodd hlt)
    have hsum : c.s ≤ ∑ i : Fin c.s, multiplicity p (oddDoubleFact (c.m i * n - j)) := by
      calc c.s = ∑ _i : Fin c.s, 1 := by simp
        _ ≤ ∑ i : Fin c.s, multiplicity p (oddDoubleFact (c.m i * n - j)) :=
            Finset.sum_le_sum fun i _ => hmi_ge i
    omega
  -- Common bounds for qCoeff c n (c.J n)
  have h2J : multiplicity p (2 ^ (c.s * c.J n)) = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact multiplicity_prime_prime_pow _ hodd
  have hfpJ : ∀ i : Fin c.s, multiplicity p (fallingProd (c.d i * n + 1) (c.J n)) = 0 := by
    intro i
    have hdi_le : c.d i ≤ c.d1 := by cases c <;> fin_cases i <;> decide
    have hdi_lt_p : c.d i * n + 1 < p := by nlinarith
    apply multiplicity_eq_zero_of_not_dvd
    intro hdvd
    unfold fallingProd at hdvd
    have hprod_dvd : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ, p ∣ ∏ r ∈ s, f r → ∃ r ∈ s, p ∣ f r := by
      intro s f; classical induction s using Finset.induction with
      | empty => intro h; exact absurd (Nat.le_of_dvd one_pos h) (by have := hp.two_le; omega)
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        intro h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · rcases ih h2 with ⟨r, hr, hpr⟩; exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
    rcases hprod_dvd _ _ hdvd with ⟨r, hr, hpr⟩
    have hB1 := B1_param_identities c n hn
    have hpos : 0 < c.d i * n + 1 - r := by
      have := Finset.mem_range.mp hr
      have := hB1.2.2.2.2 i
      omega
    have hle := Nat.le_of_dvd hpos hpr
    omega
  -- Part 2: c.B * n < p → padicValInt p (qCoeff c n (c.J n)) = 0
  have hpart2 : c.B * n < p → padicValInt p (qCoeff c n (c.J n)) = 0 := by
    intro hpB
    rw [padicValInt_qCoeff_eq c n (c.J n) p hn le_rfl, h2J]
    have hch0 : multiplicity p (Nat.choose (c.D * n) (c.J n)) = 0 := by
      have hDn_lt_p : c.D * n < p := by
        have : c.D ≤ c.B := by cases c <;> decide
        nlinarith
      apply multiplicity_eq_zero_of_not_dvd
      intro hdvd
      have hdvd_fac : p ∣ Nat.factorial (c.D * n) := by
        have hB1 := B1_param_identities c n hn
        have h := Nat.choose_mul_factorial_mul_factorial hB1.2.2.2.1
        rw [← h]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have := hp.dvd_factorial.mp hdvd_fac
      omega
    have hodd0 : ∀ i : Fin c.s, multiplicity p (oddDoubleFact (c.m i * n - c.J n)) = 0 := by
      intro i
      apply oddDoubleFact_val_eq_zero_of_lt p _ hodd
      cases c <;> fin_cases i <;> dsimp [Case.m, Case.J, Case.ds, Case.B] at hpB ⊢ <;> omega
    simp [hch0, hfpJ, hodd0]
  -- Part 3: p ≤ c.B * n → padicValInt p (qCoeff c n (c.J n)) ≤ c.s - 1
  have hpart3 : p ≤ c.B * n → padicValInt p (qCoeff c n (c.J n)) ≤ c.s - 1 := by
    intro hpB
    rw [padicValInt_qCoeff_eq c n (c.J n) p hn le_rfl, h2J]
    have hfp0 : ∑ i : Fin c.s, multiplicity p (fallingProd (c.d i * n + 1) (c.J n)) = 0 :=
      Finset.sum_eq_zero fun i _ => hfpJ i
    rw [hfp0]
    cases c
    · -- s = 2: D = 4, d1 = 4, ds = 3, m = [5, 6], B = 6
      dsimp [Case.d1, Case.D, Case.B, Case.s, Case.J, Case.ds] at hp1 hpB ⊢
      have hch0 : multiplicity p (Nat.choose (4 * n) (3 * n + 1)) = 0 := by
        apply multiplicity_eq_zero_of_not_dvd
        intro hdvd
        have h := Nat.choose_mul_factorial_mul_factorial (show 3 * n + 1 ≤ 4 * n by omega)
        have hdvd_fac : p ∣ Nat.factorial (4 * n) := by
          rw [← h]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
        have := hp.dvd_factorial.mp hdvd_fac
        omega
      rw [hch0, zero_add]
      change (∑ i : Fin 2, multiplicity p (oddDoubleFact (Case.s2.m i * n - (3 * n + 1)))) ≤ 1
      rw [Fin.sum_univ_two]
      dsimp [Case.m]
      have h0 : multiplicity p (oddDoubleFact (5 * n - (3 * n + 1))) = 0 :=
        oddDoubleFact_val_eq_zero_of_lt p _ hodd (by omega)
      have h1 : multiplicity p (oddDoubleFact (6 * n - (3 * n + 1))) ≤ 1 :=
        oddDoubleFact_val_le_one_of_lt p _ hodd (by have : 6 * n - (3 * n + 1) ≤ 3 * n := (by omega); nlinarith) (by omega)
      omega
    · -- s = 3: D = 12, d1 = 11, ds = 9, m = [13, 14, 15], B = 12
      dsimp [Case.d1, Case.D, Case.B, Case.s, Case.J, Case.ds] at hp1 hpB ⊢
      have hch1 : multiplicity p (Nat.choose (12 * n) (9 * n + 1)) ≤ 1 := by
        have hlog : Nat.log p (12 * n) < 2 :=
          Nat.log_lt_of_lt_pow (by omega) (by nlinarith)
        rw [multiplicity_choose (show 9 * n + 1 ≤ 12 * n by omega) hlog]
        calc ((Finset.Ico 1 2).filter (fun i => p ^ i ≤ (9 * n + 1) % p ^ i + (12 * n - (9 * n + 1)) % p ^ i)).card
            ≤ (Finset.Ico 1 2).card := Finset.card_filter_le _ _
          _ = 1 := by decide
      change multiplicity p (Nat.choose (12 * n) (9 * n + 1)) + 0 + 0 +
          (∑ i : Fin 3, multiplicity p (oddDoubleFact (Case.s3.m i * n - (9 * n + 1)))) ≤ 2
      rw [Fin.sum_univ_three]
      dsimp [Case.m]
      have h0 : multiplicity p (oddDoubleFact (13 * n - (9 * n + 1))) = 0 :=
        oddDoubleFact_val_eq_zero_of_lt p _ hodd (by omega)
      have h1 : multiplicity p (oddDoubleFact (14 * n - (9 * n + 1))) = 0 :=
        oddDoubleFact_val_eq_zero_of_lt p _ hodd (by omega)
      have h2 : multiplicity p (oddDoubleFact (15 * n - (9 * n + 1))) ≤ 1 :=
        oddDoubleFact_val_le_one_of_lt p _ hodd (by have : 15 * n - (9 * n + 1) ≤ 6 * n := (by omega); nlinarith) (by omega)
      omega
  exact ⟨hpart1, hpart2, hpart3⟩

lemma rat_den_eq_one_of_padicValRat_nonneg (q : ℚ)
    (h : ∀ p : ℕ, Nat.Prime p → 0 ≤ padicValRat p q) : q.den = 1 := by
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hv_den : 1 ≤ multiplicity p q.den := one_le_multiplicity_of_dvd q.den_nz hdvd
  have hzero : padicValInt p q.num = 0 := by
    rcases Rat.num_or_den_zero_padicVal q hp with hnum | hden
    · exact hnum
    · omega
  have hval := h p hp
  rw [padicValRat_def, hzero] at hval
  omega

lemma padicValRat_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℚ) (p : ℕ) [Fact p.Prime]
    (hf : ∀ x ∈ s, 0 ≤ padicValRat p (f x)) :
    0 ≤ padicValRat p (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases h0 : f a + ∑ x ∈ s, f x = 0
    · rw [h0, padicValRat.zero]
    · exact le_trans (le_min (hf a (Finset.mem_insert_self a s))
        (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))))
        (padicValRat.min_le_padicValRat_add h0)

lemma D_den_pos (c : Case) (n : ℕ) : 0 < D_den c n := by
  unfold D_den
  refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) ?_) ?_) ?_
  · exact Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) _
  · exact Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) _
  · exact Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) _

lemma D_den_val_two (c : Case) (n : ℕ) :
    2 * c.s * (Nat.log 2 (c.D * n + 1) + 1) ≤ multiplicity 2 (D_den c n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ^ (2 * c.s * (Nat.log 2 (c.D * n + 1) + 1)) ∣ D_den c n := by
    unfold D_den
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  exact (multiplicity_dvd_iff_le (D_den_pos c n).ne').mp hdvd

lemma D_den_val_odd_case1 (c : Case) (n p : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime p)
    (hodd : p ≠ 2) (hp2 : p * p ≤ 2 * c.D * n) :
    c.s * Nat.log p (2 * c.D * n) ≤ multiplicity p (D_den c n) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpB : p ≤ c.B * n := by
    have hsq : p * p ≤ (c.B * n) * (c.B * n) := by
      cases c <;> dsimp [Case.D, Case.B] at hp2 ⊢ <;> nlinarith
    by_contra hlt
    push Not at hlt
    have := Nat.mul_lt_mul'' hlt hlt
    omega
  have hmem : p ∈ ((Finset.range (c.B * n + 1)).filter Nat.Prime).filter
      (fun q => 3 ≤ q ∧ q * q ≤ 2 * c.D * n) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨by omega, hp⟩, hp3, hp2⟩
  have hdvd : p ^ (c.s * Nat.log p (2 * c.D * n)) ∣ D_den c n := by
    unfold D_den
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _) _
    exact Finset.dvd_prod_of_mem _ hmem
  exact (multiplicity_dvd_iff_le (D_den_pos c n).ne').mp hdvd

lemma D_den_val_odd_case2 (c : Case) (n p : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime p)
    (hp2 : 2 * c.D * n < p * p) (hpd1 : p ≤ c.d1 * n + 1) :
    c.s ≤ multiplicity p (D_den c n) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hpB : p ≤ c.B * n := by
    cases c <;> dsimp [Case.d1, Case.B] at hpd1 ⊢ <;> omega
  have hmem : p ∈ ((Finset.range (c.B * n + 1)).filter Nat.Prime).filter
      (fun q => 2 * c.D * n < q * q ∧ q ≤ c.d1 * n + 1) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨by omega, hp⟩, hp2, hpd1⟩
  have hdvd : p ^ c.s ∣ D_den c n := by
    unfold D_den
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    exact Finset.dvd_prod_of_mem _ hmem
  exact (multiplicity_dvd_iff_le (D_den_pos c n).ne').mp hdvd

lemma D_den_val_odd_case3 (c : Case) (n p : ℕ) (hp : Nat.Prime p)
    (hpd1 : c.d1 * n + 1 < p) (hpB : p ≤ c.B * n) :
    c.s - 1 ≤ multiplicity p (D_den c n) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hmem : p ∈ ((Finset.range (c.B * n + 1)).filter Nat.Prime).filter
      (fun q => c.d1 * n + 1 < q ∧ q ≤ c.B * n) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨by omega, hp⟩, hpd1, hpB⟩
  have hdvd : p ^ (c.s - 1) ∣ D_den c n := by
    unfold D_den
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) _
  exact (multiplicity_dvd_iff_le (D_den_pos c n).ne').mp hdvd

lemma W_rat_nat_nonneg_padicVal (c : Case) (m p : ℕ) [Fact p.Prime] :
    0 ≤ padicValRat p (W_rat c (m : ℚ)) := by
  cases c
  · have : W_rat .s2 (m : ℚ) = ((1 + 4 * m : ℕ) : ℚ) := by unfold W_rat; push_cast; ring
    rw [this]; exact zero_le_padicValRat_of_nat _
  · have : W_rat .s3 (m : ℚ) = ((1 + 2 * m + 4 * m ^ 2 : ℕ) : ℚ) := by unfold W_rat; push_cast; ring
    rw [this]; exact zero_le_padicValRat_of_nat _

lemma W_rat_nat_ne_zero (c : Case) (m : ℕ) : W_rat c (m : ℚ) ≠ 0 := by
  cases c <;> unfold W_rat <;> positivity

/-- Blueprint `D4` (v2, Lemma 3): `𝒟_n Q_n(4⁻ˢ)` and `𝒟_n P_n(4⁻ˢ)` are integers. -/
theorem D4_denominators_integral (c : Case) (n : ℕ) (hn : 1 ≤ n) :
    ((D_den c n : ℚ) * Q_eval c n).den = 1 ∧
      ((D_den c n : ℚ) * P_eval c n).den = 1 := by
  have hB1 := B1_param_identities c n hn
  have hB3 := B3_gcd_and_series c n hn
  have hD1 := D1_two_adic_bounds c n hn
  have hD_pos : (D_den c n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (D_den_pos c n).ne'
  have hQ_ne : ∀ j ≤ c.J n, (QCoeff c n j : ℚ) ≠ 0 := by
    intro j hj
    have hdvd : (gcdCoeff c n : ℤ) ∣ qCoeff c n j :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    have hmul : (gcdCoeff c n : ℤ) * QCoeff c n j = qCoeff c n j := Int.mul_ediv_cancel' hdvd
    have hne : QCoeff c n j ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact qCoeff_ne_zero c n j hn hj hmul.symm
    exact_mod_cast hne
  have h4_val : ∀ (p j : ℕ) [Fact p.Prime],
      padicValRat p (((4 : ℚ) ^ (c.s * j))⁻¹) = if p = 2 then -(2 * (c.s : ℤ) * (j : ℤ)) else 0 := by
    intro p j hp
    rw [padicValRat.inv, padicValRat.pow]
    have h4 : (4 : ℚ) = ((2 : ℕ) : ℚ) ^ 2 := by norm_num
    rw [h4, padicValRat.pow, padicValRat.of_nat]
    split_ifs with hp2
    · subst hp2; simp; ring
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [multiplicity_primes hp2]; simp
  constructor
  · -- Part 1: (D_den * Q_eval).den = 1
    apply rat_den_eq_one_of_padicValRat_nonneg
    intro p hp
    have : Fact (Nat.Prime p) := ⟨hp⟩
    unfold Q_eval
    rw [Finset.mul_sum]
    apply padicValRat_sum_nonneg
    intro j hj
    have hj_le : j ≤ c.J n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h4ne : ((4 : ℚ) ^ (c.s * j))⁻¹ ≠ 0 := by positivity
    rw [← mul_assoc, padicValRat.mul (mul_ne_zero hD_pos (hQ_ne j hj_le)) h4ne,
      padicValRat.mul hD_pos (hQ_ne j hj_le), padicValRat.of_nat, padicValRat.of_int, h4_val]
    split_ifs with hp2
    · subst hp2
      have h1 := hD1.1 j hj_le
      have h2 := D_den_val_two c n
      have h2Z : (2 * (c.s : ℤ) * ((Nat.log 2 (c.D * n + 1) + 1 : ℕ) : ℤ)) ≤
          (multiplicity 2 (D_den c n) : ℤ) := by exact_mod_cast h2
      have hcs : (0 : ℤ) ≤ (c.s : ℤ) := Nat.cast_nonneg _
      have hlog : (0 : ℤ) ≤ ((Nat.log 2 (c.D * n + 1) + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
      nlinarith
    · positivity
  · -- Part 2: (D_den * P_eval).den = 1
    apply rat_den_eq_one_of_padicValRat_nonneg
    intro p hp
    have : Fact (Nat.Prime p) := ⟨hp⟩
    unfold P_eval
    rw [Finset.mul_sum]
    apply padicValRat_sum_nonneg
    intro m hm
    have hm_le : m ≤ c.D * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Finset.mul_sum, Finset.mul_sum]
    apply padicValRat_sum_nonneg
    intro j hj
    have hj_le : j ≤ min (c.J n) (c.D * n - m) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_J : j ≤ c.J n := le_trans hj_le (min_le_left _ _)
    have hcb_ne : (Nat.centralBinom m : ℚ) ^ c.s ≠ 0 := by
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.centralBinom_pos m).ne')
    have hb_ne : bTerm c m ≠ 0 := inv_ne_zero hcb_ne
    have hW_ne : W_rat c (m : ℚ) ≠ 0 := W_rat_nat_ne_zero c m
    have h4_ne : ((4 : ℚ) ^ (c.s * j))⁻¹ ≠ 0 := by positivity
    have hQ_j_ne : (QCoeff c n j : ℚ) ≠ 0 := hQ_ne j hj_J
    have hterm_eq : (D_den c n : ℚ) * (W_rat c (m : ℚ) * bTerm c m * ((QCoeff c n j : ℚ) * ((4 : ℚ) ^ (c.s * j))⁻¹)) =
        (D_den c n : ℚ) * W_rat c (m : ℚ) * bTerm c m * (QCoeff c n j : ℚ) * ((4 : ℚ) ^ (c.s * j))⁻¹ := by ring
    rw [hterm_eq,
      padicValRat.mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hD_pos hW_ne) hb_ne) hQ_j_ne) h4_ne,
      padicValRat.mul (mul_ne_zero (mul_ne_zero hD_pos hW_ne) hb_ne) hQ_j_ne,
      padicValRat.mul (mul_ne_zero hD_pos hW_ne) hb_ne,
      padicValRat.mul hD_pos hW_ne,
      padicValRat.of_nat, padicValRat.of_int, h4_val]
    have hb_val : padicValRat p (bTerm c m) = -((c.s : ℤ) * (padicValNat p (Nat.centralBinom m) : ℤ)) := by
      unfold bTerm
      rw [padicValRat.inv, padicValRat.pow, padicValRat.of_nat, Nat.padicValNat_def]
    rw [hb_val]
    have hW_nn : 0 ≤ padicValRat p (W_rat c (m : ℚ)) := W_rat_nat_nonneg_padicVal c m p
    by_cases hp2 : p = 2
    · subst hp2
      simp only [ite_true]
      have h1 := hD1.1 j hj_J
      have h2 := hD1.2 m hm_le
      have h3 := D_den_val_two c n
      have h4 := binDigitSum_le_log_add_one m (c.D * n) hm_le
      have h3Z : (2 * (c.s : ℤ) * ((Nat.log 2 (c.D * n + 1) + 1 : ℕ) : ℤ)) ≤
          (multiplicity 2 (D_den c n) : ℤ) := by exact_mod_cast h3
      have h4Z : (padicValNat 2 (Nat.centralBinom m) : ℤ) ≤ ((Nat.log 2 (c.D * n + 1) + 1 : ℕ) : ℤ) := by
        rw [h2]; exact_mod_cast h4
      have hcs : (0 : ℤ) ≤ (c.s : ℤ) := Nat.cast_nonneg _
      nlinarith
    · simp only [hp2, ite_false, add_zero]
      have hD2 := D2_odd_prime_centralBinom_val c n m p hn hm_le hp hp2
      by_cases hsmall : p * p ≤ 2 * c.D * n
      · have hD_v := D_den_val_odd_case1 c n p hn hp hp2 hsmall
        have h1Z : (padicValNat p (Nat.centralBinom m) : ℤ) ≤ (Nat.log p (2 * c.D * n) : ℤ) := by
          exact_mod_cast hD2.1
        have h2Z : (c.s : ℤ) * (Nat.log p (2 * c.D * n) : ℤ) ≤ (multiplicity p (D_den c n) : ℤ) := by
          exact_mod_cast hD_v
        have hcs : (0 : ℤ) ≤ (c.s : ℤ) := Nat.cast_nonneg _
        have hQ_nn : (0 : ℤ) ≤ (padicValInt p (QCoeff c n j) : ℤ) := Nat.cast_nonneg _
        nlinarith
      · push Not at hsmall
        have hcb_le1 : padicValNat p (Nat.centralBinom m) ≤ 1 := (hD2.2 hsmall).1
        by_cases hcb0 : padicValNat p (Nat.centralBinom m) = 0
        · rw [hcb0]; simp only [Nat.cast_zero, mul_zero, neg_zero, add_zero]
          have h1 : (0 : ℤ) ≤ (multiplicity p (D_den c n) : ℤ) := Nat.cast_nonneg _
          have h2 : (0 : ℤ) ≤ (padicValInt p (QCoeff c n j) : ℤ) := Nat.cast_nonneg _
          linarith
        · have hcb1 : padicValNat p (Nat.centralBinom m) = 1 := by omega
          have hp_le_2m : p ≤ 2 * m := (hD2.2 hsmall).2 hcb1
          have hp_le_2Dn : p ≤ 2 * c.D * n := by linarith
          by_cases hpd1 : p ≤ c.d1 * n + 1
          · have hD_v := D_den_val_odd_case2 c n p hn hp hsmall hpd1
            have hD_Z : (c.s : ℤ) ≤ (multiplicity p (D_den c n) : ℤ) := by exact_mod_cast hD_v
            have hQ_nn : (0 : ℤ) ≤ (padicValInt p (QCoeff c n j) : ℤ) := Nat.cast_nonneg _
            rw [hcb1]; simp only [Nat.cast_one, mul_one]; linarith
          · push Not at hpd1
            have hD3 := D3_large_prime_cancellation c n p hn hp hpd1 hp_le_2Dn
            have hqj_ge : c.s ≤ padicValInt p (qCoeff c n j) := hD3.1 m j hm_le hj_le hcb1
            have hgcd_le : multiplicity p (gcdCoeff c n) ≤ padicValInt p (qCoeff c n (c.J n)) := by
              have hdvd : gcdCoeff c n ∣ (qCoeff c n (c.J n)).natAbs :=
                Finset.gcd_dvd (Finset.mem_range.mpr (Nat.lt_succ_self _))
              have hne : (qCoeff c n (c.J n)).natAbs ≠ 0 :=
                Int.natAbs_ne_zero.mpr (qCoeff_ne_zero c n (c.J n) hn le_rfl)
              rw [padicValInt]
              exact (multiplicity_dvd_iff_le hne).mp (dvd_trans (pow_multiplicity_dvd p _) hdvd)
            have hQ_rel := padicValInt_QCoeff_eq c n j p hn hj_J
            by_cases hpB : p ≤ c.B * n
            · have hqJ_le : padicValInt p (qCoeff c n (c.J n)) ≤ c.s - 1 := hD3.2.2 hpB
              have hD_v := D_den_val_odd_case3 c n p hp hpd1 hpB
              have hcs1 : 1 ≤ c.s := by cases c <;> decide
              have hQ_ge1 : 1 ≤ padicValInt p (QCoeff c n j) := by omega
              have hD_Z : ((c.s - 1 : ℕ) : ℤ) ≤ (multiplicity p (D_den c n) : ℤ) := by exact_mod_cast hD_v
              have hQ_Z : (1 : ℤ) ≤ (padicValInt p (QCoeff c n j) : ℤ) := by exact_mod_cast hQ_ge1
              have hcs_sub : ((c.s - 1 : ℕ) : ℤ) + 1 = (c.s : ℤ) := by omega
              rw [hcb1]; simp only [Nat.cast_one, mul_one]; linarith
            · push Not at hpB
              have hqJ0 : padicValInt p (qCoeff c n (c.J n)) = 0 := hD3.2.1 hpB
              have hQ_ge_s : c.s ≤ padicValInt p (QCoeff c n j) := by omega
              have hQ_Z : (c.s : ℤ) ≤ (padicValInt p (QCoeff c n j) : ℤ) := by exact_mod_cast hQ_ge_s
              have hD_nn : (0 : ℤ) ≤ (multiplicity p (D_den c n) : ℤ) := Nat.cast_nonneg _
              rw [hcb1]; simp only [Nat.cast_one, mul_one]; linarith

end CatalanIrrationality
