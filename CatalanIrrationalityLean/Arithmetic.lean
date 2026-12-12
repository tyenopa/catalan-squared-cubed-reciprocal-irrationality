import CatalanIrrationalityLean.Denominator
import CatalanIrrationalityLean.Mertens
import CatalanIrrationalityLean.Numerical

/-!
# Blueprint §2.2 & Appendix A (M4): Arithmetic factor `g_n`, step function `μ_s`, and Remark 6.1 average

Covers blueprint IDs: `V1`, `V2`, `V3`, `V4`, `V5`, `V6`, `V7`, `M4`, `V8-AVG`.
(Remark 6.1 path only; Prime Number Theorem is not used.)
-/

namespace CatalanIrrationality

open scoped BigOperators Nat Classical

lemma floor_two_mul_sub_floor (x : ℝ) : ⌊2 * x⌋ - ⌊x⌋ = ⌊x + 1 / 2⌋ := by
  set m : ℤ := ⌊x⌋
  have hm1 : (m : ℝ) ≤ x := Int.floor_le x
  have hm2 : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  by_cases h : x < (m : ℝ) + 1 / 2
  · have h1 : ⌊2 * x⌋ = 2 * m := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have h2 : ⌊x + 1 / 2⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    omega
  · push Not at h
    have h1 : ⌊2 * x⌋ = 2 * m + 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have h2 : ⌊x + 1 / 2⌋ = m + 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega

lemma nat_div_eq_floor_real (a b : ℕ) : ((a / b : ℕ) : ℤ) = ⌊(a : ℝ) / (b : ℝ)⌋ := by
  by_cases hb : b = 0
  · simp [hb]
  · have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    symm
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hb_pos]
      exact_mod_cast Nat.div_mul_le_self a b
    · rw [div_lt_iff₀ hb_pos]
      have hlt : a < (a / b + 1) * b := by
        have := Nat.lt_div_mul_add (a := a) (Nat.pos_of_ne_zero hb)
        linarith
      exact_mod_cast hlt

lemma sum_m_eq_M (c : Case) : (∑ i : Fin c.s, (c.m i : ℤ)) = (c.M : ℤ) := by
  cases c <;> decide

lemma floor_eq_zero_of_nonneg_of_lt_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ⌊x⌋ = 0 :=
  Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩

/-- Blueprint `V1` (v2, §3 & Lemma 4 start): Periodicity of `Φ_s` and Legendre expansion
of `v_p(q_j) - M v_p(n!)` into shifted summands `φ_k`. -/
theorem V1_Phi_periodicity_and_legendre (c : Case) (p n j : ℕ) (hn : 1 ≤ n)
    (hj : j ≤ c.J n) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    (∀ α u : ℝ, Phi_val c (α + 1) u = Phi_val c α u) ∧
    (∀ α u : ℝ, Phi_val c α (u + 1) = Phi_val c α u + (c.M : ℤ)) ∧
    ((padicValInt p (qCoeff c n j) : ℤ) - (c.M : ℤ) * (padicValNat p (Nat.factorial n) : ℤ) =
      ∑ k ∈ Finset.Icc 1 (Nat.log p (2 * c.ms * n)), phi_shift c p k n j) := by
  have hper1 : ∀ α u : ℝ, Phi_val c (α + 1) u = Phi_val c α u := by
    intro α u
    unfold Phi_val
    have h1 : ⌊α + 1⌋ = ⌊α⌋ + 1 := Int.floor_add_one α
    have h2 : ⌊(c.D : ℝ) * u - (α + 1)⌋ = ⌊(c.D : ℝ) * u - α⌋ - 1 := by
      rw [show (c.D : ℝ) * u - (α + 1) = ((c.D : ℝ) * u - α) - 1 by ring, Int.floor_sub_one]
    have h3 : ∀ i : Fin c.s, ⌊(c.d i : ℝ) * u - (α + 1)⌋ = ⌊(c.d i : ℝ) * u - α⌋ - 1 := fun i => by
      rw [show (c.d i : ℝ) * u - (α + 1) = ((c.d i : ℝ) * u - α) - 1 by ring, Int.floor_sub_one]
    have h4 : ∀ i : Fin c.s,
        ⌊2 * ((c.m i : ℝ) * u - (α + 1))⌋ - ⌊(c.m i : ℝ) * u - (α + 1)⌋ =
        (⌊2 * ((c.m i : ℝ) * u - α)⌋ - ⌊(c.m i : ℝ) * u - α⌋) - 1 := fun i => by
      have ha : ⌊2 * ((c.m i : ℝ) * u - (α + 1))⌋ = ⌊2 * ((c.m i : ℝ) * u - α)⌋ - 2 := by
        rw [show 2 * ((c.m i : ℝ) * u - (α + 1)) = 2 * ((c.m i : ℝ) * u - α) - ((2 : ℤ) : ℝ) by push_cast; ring,
          Int.floor_sub_intCast]
      have hb : ⌊(c.m i : ℝ) * u - (α + 1)⌋ = ⌊(c.m i : ℝ) * u - α⌋ - 1 := by
        rw [show (c.m i : ℝ) * u - (α + 1) = ((c.m i : ℝ) * u - α) - 1 by ring, Int.floor_sub_one]
      omega
    have hs1 : (∑ i : Fin c.s, (⌊(c.d i : ℝ) * u⌋ - ⌊(c.d i : ℝ) * u - (α + 1)⌋)) =
        (∑ i : Fin c.s, (⌊(c.d i : ℝ) * u⌋ - ⌊(c.d i : ℝ) * u - α⌋)) + (c.s : ℤ) := by
      calc (∑ i : Fin c.s, (⌊(c.d i : ℝ) * u⌋ - ⌊(c.d i : ℝ) * u - (α + 1)⌋))
          = ∑ i : Fin c.s, ((⌊(c.d i : ℝ) * u⌋ - ⌊(c.d i : ℝ) * u - α⌋) + 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [h3 i]; omega
        _ = (∑ i : Fin c.s, (⌊(c.d i : ℝ) * u⌋ - ⌊(c.d i : ℝ) * u - α⌋)) + ∑ _i : Fin c.s, (1 : ℤ) :=
            Finset.sum_add_distrib
        _ = (∑ i : Fin c.s, (⌊(c.d i : ℝ) * u⌋ - ⌊(c.d i : ℝ) * u - α⌋)) + (c.s : ℤ) := by simp
    have hs2 : (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * u - (α + 1))⌋ - ⌊(c.m i : ℝ) * u - (α + 1)⌋)) =
        (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * u - α)⌋ - ⌊(c.m i : ℝ) * u - α⌋)) - (c.s : ℤ) := by
      calc (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * u - (α + 1))⌋ - ⌊(c.m i : ℝ) * u - (α + 1)⌋))
          = ∑ i : Fin c.s, ((⌊2 * ((c.m i : ℝ) * u - α)⌋ - ⌊(c.m i : ℝ) * u - α⌋) - 1) :=
            Finset.sum_congr rfl fun i _ => h4 i
        _ = (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * u - α)⌋ - ⌊(c.m i : ℝ) * u - α⌋)) - ∑ _i : Fin c.s, (1 : ℤ) := by
            rw [Finset.sum_sub_distrib]
        _ = (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * u - α)⌋ - ⌊(c.m i : ℝ) * u - α⌋)) - (c.s : ℤ) := by simp
    rw [h1, h2, hs1, hs2]
    omega
  have hper2 : ∀ α u : ℝ, Phi_val c α (u + 1) = Phi_val c α u + (c.M : ℤ) := by
    intro α u
    unfold Phi_val
    have hD1 : ⌊(c.D : ℝ) * (u + 1)⌋ = ⌊(c.D : ℝ) * u⌋ + (c.D : ℤ) := by
      rw [show (c.D : ℝ) * (u + 1) = (c.D : ℝ) * u + ((c.D : ℤ) : ℝ) by push_cast; ring,
        Int.floor_add_intCast]
    have hD2 : ⌊(c.D : ℝ) * (u + 1) - α⌋ = ⌊(c.D : ℝ) * u - α⌋ + (c.D : ℤ) := by
      rw [show (c.D : ℝ) * (u + 1) - α = ((c.D : ℝ) * u - α) + ((c.D : ℤ) : ℝ) by push_cast; ring,
        Int.floor_add_intCast]
    have hs1 : (∑ i : Fin c.s, (⌊(c.d i : ℝ) * (u + 1)⌋ - ⌊(c.d i : ℝ) * (u + 1) - α⌋)) =
        ∑ i : Fin c.s, (⌊(c.d i : ℝ) * u⌋ - ⌊(c.d i : ℝ) * u - α⌋) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have ha : ⌊(c.d i : ℝ) * (u + 1)⌋ = ⌊(c.d i : ℝ) * u⌋ + (c.d i : ℤ) := by
        rw [show (c.d i : ℝ) * (u + 1) = (c.d i : ℝ) * u + ((c.d i : ℤ) : ℝ) by push_cast; ring,
          Int.floor_add_intCast]
      have hb : ⌊(c.d i : ℝ) * (u + 1) - α⌋ = ⌊(c.d i : ℝ) * u - α⌋ + (c.d i : ℤ) := by
        rw [show (c.d i : ℝ) * (u + 1) - α = ((c.d i : ℝ) * u - α) + ((c.d i : ℤ) : ℝ) by push_cast; ring,
          Int.floor_add_intCast]
      omega
    have hs2 : (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * (u + 1) - α)⌋ - ⌊(c.m i : ℝ) * (u + 1) - α⌋)) =
        (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * u - α)⌋ - ⌊(c.m i : ℝ) * u - α⌋)) + (c.M : ℤ) := by
      calc (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * (u + 1) - α)⌋ - ⌊(c.m i : ℝ) * (u + 1) - α⌋))
          = ∑ i : Fin c.s, ((⌊2 * ((c.m i : ℝ) * u - α)⌋ - ⌊(c.m i : ℝ) * u - α⌋) + (c.m i : ℤ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have ha : ⌊2 * ((c.m i : ℝ) * (u + 1) - α)⌋ =
                ⌊2 * ((c.m i : ℝ) * u - α)⌋ + ((2 * c.m i : ℕ) : ℤ) := by
              rw [show 2 * ((c.m i : ℝ) * (u + 1) - α) =
                2 * ((c.m i : ℝ) * u - α) + (((2 * c.m i : ℕ) : ℤ) : ℝ) by push_cast; ring,
                Int.floor_add_intCast]
            have hb : ⌊(c.m i : ℝ) * (u + 1) - α⌋ = ⌊(c.m i : ℝ) * u - α⌋ + (c.m i : ℤ) := by
              rw [show (c.m i : ℝ) * (u + 1) - α =
                ((c.m i : ℝ) * u - α) + ((c.m i : ℤ) : ℝ) by push_cast; ring,
                Int.floor_add_intCast]
            rw [ha, hb]; push_cast; ring
        _ = (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * u - α)⌋ - ⌊(c.m i : ℝ) * u - α⌋)) +
            ∑ i : Fin c.s, (c.m i : ℤ) := Finset.sum_add_distrib
        _ = (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * u - α)⌋ - ⌊(c.m i : ℝ) * u - α⌋)) + (c.M : ℤ) := by
            rw [sum_m_eq_M]
    rw [hD1, hD2, hs1, hs2]
    omega
  refine ⟨hper1, hper2, ?_⟩
  -- Part 3: Legendre expansion
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hB1 := B1_param_identities c n hn
  have hj_Dn : j ≤ c.D * n := le_trans hj hB1.2.2.2.1
  have hdi_j : ∀ i : Fin c.s, j ≤ c.d i * n + 1 := fun i => le_trans hj (hB1.2.2.2.2 i)
  have hmi_j : ∀ i : Fin c.s, j ≤ c.m i * n := fun i => by
    have hD_le_mi : c.D ≤ c.m i := by cases c <;> fin_cases i <;> decide
    have : c.D * n ≤ c.m i * n := Nat.mul_le_mul_right n hD_le_mi
    omega
  set K : ℕ := Nat.log p (2 * c.ms * n)
  have hfac_sum : ∀ N : ℕ, N ≤ 2 * c.ms * n →
      (multiplicity p (Nat.factorial N) : ℤ) = ∑ k ∈ Finset.Icc 1 K, ⌊(N : ℝ) / ((p : ℝ) ^ k)⌋ := by
    intro N hN
    have hlog : Nat.log p N < K + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hN)
    rw [multiplicity_factorial (b := K + 1) hlog]
    have hIco : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := rfl
    rw [hIco, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [nat_div_eq_floor_real]
    push_cast
    rfl
  have hD_le : c.D * n ≤ 2 * c.ms * n := by
    have : c.D ≤ 2 * c.ms := by cases c <;> decide
    exact Nat.mul_le_mul_right n this
  have hdi_le : ∀ i : Fin c.s, c.d i * n + 1 ≤ 2 * c.ms * n := fun i => by
    have : c.d i + 1 ≤ 2 * c.ms := by cases c <;> fin_cases i <;> decide
    nlinarith
  have hmi_le : ∀ i : Fin c.s, 2 * (c.m i * n - j) ≤ 2 * c.ms * n := fun i => by
    have : c.m i ≤ c.ms := by cases c <;> fin_cases i <;> decide
    have h1 : c.m i * n ≤ c.ms * n := Nat.mul_le_mul_right n this
    have h2 : 2 * (c.m i * n - j) ≤ 2 * (c.m i * n) := by omega
    linarith
  have hn_le : n ≤ 2 * c.ms * n := by
    have : 1 ≤ 2 * c.ms := by cases c <;> decide
    nlinarith
  -- Express each factor's multiplicity via factorials
  have h2pow : multiplicity p (2 ^ (c.s * j)) = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact multiplicity_prime_prime_pow _ hodd
  have hch_v : (multiplicity p (Nat.choose (c.D * n) j) : ℤ) =
      (multiplicity p (Nat.factorial (c.D * n)) : ℤ) - (multiplicity p (Nat.factorial j) : ℤ) -
        (multiplicity p (Nat.factorial (c.D * n - j)) : ℤ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hj_Dn
    have hm : multiplicity p (Nat.choose (c.D * n) j * Nat.factorial j * Nat.factorial (c.D * n - j)) =
        multiplicity p (Nat.choose (c.D * n) j) + multiplicity p (Nat.factorial j) +
          multiplicity p (Nat.factorial (c.D * n - j)) := by
      rw [Nat.multiplicity_mul (mul_ne_zero (Nat.choose_pos hj_Dn).ne' (Nat.factorial_ne_zero j))
            (Nat.factorial_ne_zero _),
          Nat.multiplicity_mul (Nat.choose_pos hj_Dn).ne' (Nat.factorial_ne_zero j)]
    rw [h] at hm
    omega
  have hfp_v : ∀ i : Fin c.s, (multiplicity p (fallingProd (c.d i * n + 1) j) : ℤ) =
      (multiplicity p (Nat.factorial (c.d i * n + 1)) : ℤ) -
        (multiplicity p (Nat.factorial (c.d i * n + 1 - j)) : ℤ) := fun i => by
    have h := fallingProd_mul_factorial (c.d i * n + 1) j (hdi_j i)
    have hfp_pos : 0 < fallingProd (c.d i * n + 1) j := by
      unfold fallingProd
      exact Finset.prod_pos fun r hr => by
        have := Finset.mem_range.mp hr; have := hdi_j i; omega
    have hm := Nat.multiplicity_mul (p := p) hfp_pos.ne' (Nat.factorial_ne_zero (c.d i * n + 1 - j))
    rw [h] at hm
    omega
  have hodd_v : ∀ i : Fin c.s, (multiplicity p (oddDoubleFact (c.m i * n - j)) : ℤ) =
      (multiplicity p (Nat.factorial (2 * (c.m i * n - j))) : ℤ) -
        (multiplicity p (Nat.factorial (c.m i * n - j)) : ℤ) := fun i => by
    have h := oddDoubleFact_val_odd p (c.m i * n - j) hodd
    have hle : multiplicity p (Nat.factorial (c.m i * n - j)) ≤
        multiplicity p (Nat.factorial (2 * (c.m i * n - j))) := by
      have hdvd : Nat.factorial (c.m i * n - j) ∣ Nat.factorial (2 * (c.m i * n - j)) :=
        Nat.factorial_dvd_factorial (by omega)
      exact (multiplicity_dvd_iff_le (Nat.factorial_ne_zero _)).mp
        (dvd_trans (pow_multiplicity_dvd p _) hdvd)
    rw [h, Nat.cast_sub hle]
  -- Combine everything into a single sum over k ∈ Icc 1 K
  rw [padicValInt_qCoeff_eq c n j p hn hj, h2pow, add_zero, Nat.padicValNat_def]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, hch_v]
  simp_rw [hfp_v, hodd_v]
  rw [hfac_sum _ hD_le, hfac_sum _ (le_trans hj_Dn hD_le), hfac_sum _ (by omega : c.D * n - j ≤ 2 * c.ms * n),
    hfac_sum _ hn_le]
  have hfp_sum : (∑ i : Fin c.s, ((multiplicity p (Nat.factorial (c.d i * n + 1)) : ℤ) -
      (multiplicity p (Nat.factorial (c.d i * n + 1 - j)) : ℤ))) =
      ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin c.s,
        (⌊((c.d i * n + 1 : ℕ) : ℝ) / ((p : ℝ) ^ k)⌋ -
         ⌊((c.d i * n + 1 - j : ℕ) : ℝ) / ((p : ℝ) ^ k)⌋) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfac_sum _ (hdi_le i), hfac_sum _ (le_trans (Nat.sub_le _ _) (hdi_le i)), ← Finset.sum_sub_distrib]
  have hodd_sum : (∑ i : Fin c.s, ((multiplicity p (Nat.factorial (2 * (c.m i * n - j))) : ℤ) -
      (multiplicity p (Nat.factorial (c.m i * n - j)) : ℤ))) =
      ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin c.s,
        (⌊((2 * (c.m i * n - j) : ℕ) : ℝ) / ((p : ℝ) ^ k)⌋ -
         ⌊((c.m i * n - j : ℕ) : ℝ) / ((p : ℝ) ^ k)⌋) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfac_sum _ (hmi_le i), hfac_sum _ (by have := hmi_le i; omega), ← Finset.sum_sub_distrib]
  rw [hfp_sum, hodd_sum, Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Pointwise equality for each k
  set u : ℝ := (n : ℝ) / (p : ℝ) ^ k
  set v : ℝ := (j : ℝ) / (p : ℝ) ^ k
  set t : ℝ := Int.fract u
  set α : ℝ := Int.fract v
  set mu : ℤ := ⌊u⌋
  set mv : ℤ := ⌊v⌋
  set ε : ℝ := ((p : ℝ) ^ k)⁻¹
  have hu_eq : u = (mu : ℝ) + t := by linarith [Int.fract_add_floor u]
  have hv_eq : v = (mv : ℝ) + α := by linarith [Int.fract_add_floor v]
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by have := hp.pos; positivity
  have hDn_eq : ((c.D * n : ℕ) : ℝ) / (p : ℝ) ^ k = (c.D : ℝ) * t + ((c.D * mu : ℤ) : ℝ) := by
    push_cast; rw [show (c.D : ℝ) * (n : ℝ) / (p : ℝ) ^ k = (c.D : ℝ) * u by ring, hu_eq]; ring
  have hDnj_eq : ((c.D * n - j : ℕ) : ℝ) / (p : ℝ) ^ k =
      ((c.D : ℝ) * t - α) + ((c.D * mu - mv : ℤ) : ℝ) := by
    rw [Nat.cast_sub hj_Dn]; push_cast
    rw [show ((c.D : ℝ) * (n : ℝ) - (j : ℝ)) / (p : ℝ) ^ k = (c.D : ℝ) * u - v by ring, hu_eq, hv_eq]; ring
  have hterm1 : ⌊((c.D * n : ℕ) : ℝ) / (p : ℝ) ^ k⌋ - mv - ⌊((c.D * n - j : ℕ) : ℝ) / (p : ℝ) ^ k⌋ =
      ⌊(c.D : ℝ) * t⌋ - ⌊α⌋ - ⌊(c.D : ℝ) * t - α⌋ := by
    rw [hDn_eq, hDnj_eq, Int.floor_add_intCast, Int.floor_add_intCast]
    have hα0 : ⌊α⌋ = 0 := floor_eq_zero_of_nonneg_of_lt_one (Int.fract_nonneg v) (Int.fract_lt_one v)
    omega
  have hterm2 : (∑ i : Fin c.s, (⌊((c.d i * n + 1 : ℕ) : ℝ) / (p : ℝ) ^ k⌋ -
      ⌊((c.d i * n + 1 - j : ℕ) : ℝ) / (p : ℝ) ^ k⌋)) =
      (∑ i : Fin c.s, (⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋)) + (c.s : ℤ) * mv := by
    have hcongr : ∀ i : Fin c.s,
        ⌊((c.d i * n + 1 : ℕ) : ℝ) / (p : ℝ) ^ k⌋ - ⌊((c.d i * n + 1 - j : ℕ) : ℝ) / (p : ℝ) ^ k⌋ =
        (⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋) + mv := fun i => by
      have ha : ((c.d i * n + 1 : ℕ) : ℝ) / (p : ℝ) ^ k =
          ((c.d i : ℝ) * t + ε) + ((c.d i * mu : ℤ) : ℝ) := by
        push_cast
        rw [show ((c.d i : ℝ) * (n : ℝ) + 1) / (p : ℝ) ^ k = (c.d i : ℝ) * u + ε by
          simp only [u, ε]; field_simp, hu_eq]; ring
      have hb : ((c.d i * n + 1 - j : ℕ) : ℝ) / (p : ℝ) ^ k =
          ((c.d i : ℝ) * t + ε - α) + ((c.d i * mu - mv : ℤ) : ℝ) := by
        rw [Nat.cast_sub (hdi_j i)]; push_cast
        rw [show ((c.d i : ℝ) * (n : ℝ) + 1 - (j : ℝ)) / (p : ℝ) ^ k = (c.d i : ℝ) * u + ε - v by
          simp only [u, v, ε]; field_simp, hu_eq, hv_eq]; ring
      rw [ha, hb, Int.floor_add_intCast, Int.floor_add_intCast]
      omega
    calc (∑ i : Fin c.s, (⌊((c.d i * n + 1 : ℕ) : ℝ) / (p : ℝ) ^ k⌋ -
            ⌊((c.d i * n + 1 - j : ℕ) : ℝ) / (p : ℝ) ^ k⌋))
        = ∑ i : Fin c.s, ((⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋) + mv) :=
          Finset.sum_congr rfl fun i _ => hcongr i
      _ = (∑ i : Fin c.s, (⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋)) +
          ∑ _i : Fin c.s, mv := Finset.sum_add_distrib
      _ = (∑ i : Fin c.s, (⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋)) + (c.s : ℤ) * mv := by simp
  have hterm3 : (∑ i : Fin c.s, (⌊((2 * (c.m i * n - j) : ℕ) : ℝ) / (p : ℝ) ^ k⌋ -
      ⌊((c.m i * n - j : ℕ) : ℝ) / (p : ℝ) ^ k⌋)) =
      (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋) + (c.M : ℤ) * mu - (c.s : ℤ) * mv := by
    have hcongr : ∀ i : Fin c.s,
        ⌊((2 * (c.m i * n - j) : ℕ) : ℝ) / (p : ℝ) ^ k⌋ - ⌊((c.m i * n - j : ℕ) : ℝ) / (p : ℝ) ^ k⌋ =
        ⌊(c.m i : ℝ) * t - α + 1 / 2⌋ + ((c.m i : ℤ) * mu - mv) := fun i => by
      have hx : ((2 * (c.m i * n - j) : ℕ) : ℝ) / (p : ℝ) ^ k =
          2 * (((c.m i * n - j : ℕ) : ℝ) / (p : ℝ) ^ k) := by push_cast; ring
      rw [hx, floor_two_mul_sub_floor]
      have hy : ((c.m i * n - j : ℕ) : ℝ) / (p : ℝ) ^ k + 1 / 2 =
          ((c.m i : ℝ) * t - α + 1 / 2) + ((c.m i * mu - mv : ℤ) : ℝ) := by
        rw [Nat.cast_sub (hmi_j i)]; push_cast
        rw [show ((c.m i : ℝ) * (n : ℝ) - (j : ℝ)) / (p : ℝ) ^ k = (c.m i : ℝ) * u - v by
          simp only [u, v]; ring, hu_eq, hv_eq]; ring
      rw [hy, Int.floor_add_intCast]
    calc (∑ i : Fin c.s, (⌊((2 * (c.m i * n - j) : ℕ) : ℝ) / (p : ℝ) ^ k⌋ -
            ⌊((c.m i * n - j : ℕ) : ℝ) / (p : ℝ) ^ k⌋))
        = ∑ i : Fin c.s, (⌊(c.m i : ℝ) * t - α + 1 / 2⌋ + ((c.m i : ℤ) * mu - mv)) :=
          Finset.sum_congr rfl fun i _ => hcongr i
      _ = (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋) +
          ∑ i : Fin c.s, ((c.m i : ℤ) * mu - mv) := Finset.sum_add_distrib
      _ = (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋) +
          ((∑ i : Fin c.s, (c.m i : ℤ)) * mu - (c.s : ℤ) * mv) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; simp
      _ = (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋) + (c.M : ℤ) * mu - (c.s : ℤ) * mv := by
            rw [sum_m_eq_M]; ring
  change (⌊((c.D * n : ℕ) : ℝ) / (p : ℝ) ^ k⌋ - mv - ⌊((c.D * n - j : ℕ) : ℝ) / (p : ℝ) ^ k⌋) +
      (∑ i : Fin c.s, (⌊((c.d i * n + 1 : ℕ) : ℝ) / (p : ℝ) ^ k⌋ -
        ⌊((c.d i * n + 1 - j : ℕ) : ℝ) / (p : ℝ) ^ k⌋)) +
      (∑ i : Fin c.s, (⌊((2 * (c.m i * n - j) : ℕ) : ℝ) / (p : ℝ) ^ k⌋ -
        ⌊((c.m i * n - j : ℕ) : ℝ) / (p : ℝ) ^ k⌋)) - (c.M : ℤ) * mu =
      phi_shift c p k n j
  rw [hterm1, hterm2, hterm3]
  unfold phi_shift
  change _ = ⌊(c.D : ℝ) * t⌋ - ⌊α⌋ - ⌊(c.D : ℝ) * t - α⌋ +
      (∑ i : Fin c.s, (⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋)) +
      (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋)
  ring

/-- Blueprint `V2` (v2, Lemma 4(a)): Uniform lower bound `φ_k ≥ -s`, vanishing for `p^k > 2 m_s n`,
and `v_p(g_n) - M v_p(n!) ≥ -s ⌊log_p(2 m_s n)⌋`. -/
theorem V2_gcd_valuation_all_primes (c : Case) (p n : ℕ) (hn : 1 ≤ n)
    (hp : Nat.Prime p) (hodd : p ≠ 2) :
    (∀ k j : ℕ, 1 ≤ k → j ≤ c.J n → -(c.s : ℤ) ≤ phi_shift c p k n j) ∧
    (∀ k j : ℕ, 1 ≤ k → j ≤ c.J n → 2 * c.ms * n < p ^ k → phi_shift c p k n j = 0) ∧
    (-(c.s : ℤ) * (Nat.log p (2 * c.ms * n) : ℤ) ≤
      (padicValNat p (gcdCoeff c n) : ℤ) - (c.M : ℤ) * (padicValNat p (Nat.factorial n) : ℤ)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hB1 := B1_param_identities c n hn
  have hpart1 : ∀ k j : ℕ, 1 ≤ k → j ≤ c.J n → -(c.s : ℤ) ≤ phi_shift c p k n j := by
    intro k j _ _
    unfold phi_shift
    set t : ℝ := Int.fract ((n : ℝ) / (p : ℝ) ^ k)
    set α : ℝ := Int.fract ((j : ℝ) / (p : ℝ) ^ k)
    set ε : ℝ := ((p : ℝ) ^ k)⁻¹
    have ht0 : 0 ≤ t := Int.fract_nonneg _
    have hα0 : 0 ≤ α := Int.fract_nonneg _
    have hα1 : α < 1 := Int.fract_lt_one _
    have hfl_α : ⌊α⌋ = 0 := floor_eq_zero_of_nonneg_of_lt_one hα0 hα1
    have hD_nn : 0 ≤ ⌊(c.D : ℝ) * t⌋ - ⌊(c.D : ℝ) * t - α⌋ := by
      have : ⌊(c.D : ℝ) * t - α⌋ ≤ ⌊(c.D : ℝ) * t⌋ := Int.floor_mono (by linarith)
      omega
    have hd_nn : 0 ≤ ∑ i : Fin c.s, (⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have : ⌊(c.d i : ℝ) * t + ε - α⌋ ≤ ⌊(c.d i : ℝ) * t + ε⌋ := Int.floor_mono (by linarith)
      omega
    have hm_ge : -(c.s : ℤ) ≤ ∑ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋ := by
      calc -(c.s : ℤ) = ∑ _i : Fin c.s, (-1 : ℤ) := by simp
        _ ≤ ∑ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋ := by
          refine Finset.sum_le_sum fun i _ => ?_
          apply Int.le_floor.mpr
          have : 0 ≤ (c.m i : ℝ) * t := by positivity
          push_cast; linarith
    change -(c.s : ℤ) ≤ ⌊(c.D : ℝ) * t⌋ - ⌊α⌋ - ⌊(c.D : ℝ) * t - α⌋ +
      (∑ i : Fin c.s, (⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋)) +
      (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋)
    omega
  have hpart2 : ∀ k j : ℕ, 1 ≤ k → j ≤ c.J n → 2 * c.ms * n < p ^ k → phi_shift c p k n j = 0 := by
    intro k j _ hj hpk
    unfold phi_shift
    have hj_Dn : j ≤ c.D * n := le_trans hj hB1.2.2.2.1
    have hdi_j : ∀ i : Fin c.s, j ≤ c.d i * n + 1 := fun i => le_trans hj (hB1.2.2.2.2 i)
    have hmi_j : ∀ i : Fin c.s, j ≤ c.m i * n := fun i => by
      have : c.D ≤ c.m i := by cases c <;> fin_cases i <;> decide
      have : c.D * n ≤ c.m i * n := Nat.mul_le_mul_right n this
      omega
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by have := hp.pos; positivity
    have hpk_R : (2 * c.ms * n : ℝ) < (p : ℝ) ^ k := by exact_mod_cast hpk
    have hn_lt : (n : ℝ) / (p : ℝ) ^ k < 1 := by
      rw [div_lt_one hpk_pos]
      have : n ≤ 2 * c.ms * n := by have : 1 ≤ 2 * c.ms := (by cases c <;> decide); nlinarith
      exact_mod_cast lt_of_le_of_lt this hpk
    have hj_lt : (j : ℝ) / (p : ℝ) ^ k < 1 := by
      rw [div_lt_one hpk_pos]
      have : c.D ≤ 2 * c.ms := by cases c <;> decide
      have : j ≤ 2 * c.ms * n := le_trans hj_Dn (Nat.mul_le_mul_right n this)
      exact_mod_cast lt_of_le_of_lt this hpk
    have ht_eq : Int.fract ((n : ℝ) / (p : ℝ) ^ k) = (n : ℝ) / (p : ℝ) ^ k :=
      Int.fract_eq_self.mpr ⟨by positivity, hn_lt⟩
    have hα_eq : Int.fract ((j : ℝ) / (p : ℝ) ^ k) = (j : ℝ) / (p : ℝ) ^ k :=
      Int.fract_eq_self.mpr ⟨by positivity, hj_lt⟩
    dsimp only
    rw [ht_eq, hα_eq]
    have hD_lt : (c.D : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) < 1 := by
      rw [show (c.D : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) = ((c.D * n : ℕ) : ℝ) / (p : ℝ) ^ k by push_cast; ring,
        div_lt_one hpk_pos]
      have : c.D ≤ 2 * c.ms := by cases c <;> decide
      have : c.D * n ≤ 2 * c.ms * n := Nat.mul_le_mul_right n this
      exact_mod_cast lt_of_le_of_lt this hpk
    have h1 : ⌊(c.D : ℝ) * ((n : ℝ) / (p : ℝ) ^ k)⌋ = 0 :=
      floor_eq_zero_of_nonneg_of_lt_one (by positivity) hD_lt
    have h2 : ⌊(j : ℝ) / (p : ℝ) ^ k⌋ = 0 :=
      floor_eq_zero_of_nonneg_of_lt_one (by positivity) hj_lt
    have h3 : ⌊(c.D : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) - (j : ℝ) / (p : ℝ) ^ k⌋ = 0 := by
      apply floor_eq_zero_of_nonneg_of_lt_one
      · have : (j : ℝ) ≤ (c.D : ℝ) * (n : ℝ) := by exact_mod_cast hj_Dn
        rw [show (c.D : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) - (j : ℝ) / (p : ℝ) ^ k =
          ((c.D : ℝ) * (n : ℝ) - (j : ℝ)) / (p : ℝ) ^ k by ring]
        exact div_nonneg (by linarith) hpk_pos.le
      · have : 0 ≤ (j : ℝ) / (p : ℝ) ^ k := by positivity
        linarith
    have h4 : ∀ i : Fin c.s,
        ⌊(c.d i : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) + ((p : ℝ) ^ k)⁻¹⌋ = 0 ∧
        ⌊(c.d i : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) + ((p : ℝ) ^ k)⁻¹ - (j : ℝ) / (p : ℝ) ^ k⌋ = 0 := by
      intro i
      have hdi_lt : (c.d i : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) + ((p : ℝ) ^ k)⁻¹ < 1 := by
        rw [show (c.d i : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) + ((p : ℝ) ^ k)⁻¹ =
          ((c.d i * n + 1 : ℕ) : ℝ) / (p : ℝ) ^ k by push_cast; field_simp, div_lt_one hpk_pos]
        have : c.d i + 1 ≤ 2 * c.ms := by cases c <;> fin_cases i <;> decide
        have : c.d i * n + 1 ≤ 2 * c.ms * n := by nlinarith
        exact_mod_cast lt_of_le_of_lt this hpk
      refine ⟨floor_eq_zero_of_nonneg_of_lt_one (by positivity) hdi_lt,
        floor_eq_zero_of_nonneg_of_lt_one ?_ (by have : 0 ≤ (j : ℝ) / (p : ℝ) ^ k := (by positivity); linarith)⟩
      have : (j : ℝ) ≤ (c.d i : ℝ) * (n : ℝ) + 1 := by exact_mod_cast hdi_j i
      rw [show (c.d i : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) + ((p : ℝ) ^ k)⁻¹ - (j : ℝ) / (p : ℝ) ^ k =
        ((c.d i : ℝ) * (n : ℝ) + 1 - (j : ℝ)) / (p : ℝ) ^ k by field_simp]
      exact div_nonneg (by linarith) hpk_pos.le
    have h5 : ∀ i : Fin c.s,
        ⌊(c.m i : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) - (j : ℝ) / (p : ℝ) ^ k + 1 / 2⌋ = 0 := by
      intro i
      apply floor_eq_zero_of_nonneg_of_lt_one
      · have : (j : ℝ) ≤ (c.m i : ℝ) * (n : ℝ) := by exact_mod_cast hmi_j i
        have : 0 ≤ ((c.m i : ℝ) * (n : ℝ) - (j : ℝ)) / (p : ℝ) ^ k := div_nonneg (by linarith) hpk_pos.le
        rw [show (c.m i : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) - (j : ℝ) / (p : ℝ) ^ k =
          ((c.m i : ℝ) * (n : ℝ) - (j : ℝ)) / (p : ℝ) ^ k by ring]
        linarith
      · have hmi_le : c.m i ≤ c.ms := by cases c <;> fin_cases i <;> decide
        have hlt_half : (c.m i : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) - (j : ℝ) / (p : ℝ) ^ k < 1 / 2 := by
          rw [show (c.m i : ℝ) * ((n : ℝ) / (p : ℝ) ^ k) - (j : ℝ) / (p : ℝ) ^ k =
            ((c.m i : ℝ) * (n : ℝ) - (j : ℝ)) / (p : ℝ) ^ k by ring, div_lt_iff₀ hpk_pos]
          have : (c.m i : ℝ) * (n : ℝ) ≤ (c.ms : ℝ) * (n : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right n hmi_le
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
          have : 2 * (c.ms : ℝ) * (n : ℝ) < (p : ℝ) ^ k := by exact_mod_cast hpk
          linarith
        linarith
    rw [h1, h2, h3]
    simp only [h4, h5, sub_self, add_zero, Finset.sum_const_zero]
  refine ⟨hpart1, hpart2, ?_⟩
  -- Part 3: gcd lower bound
  set K : ℕ := Nat.log p (2 * c.ms * n)
  set m : ℕ := c.M * padicValNat p (Nat.factorial n) - c.s * K
  have hdvd_all : ∀ j ∈ Finset.range (c.J n + 1), p ^ m ∣ (qCoeff c n j).natAbs := by
    intro j hj_mem
    have hj : j ≤ c.J n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hV1 := (V1_Phi_periodicity_and_legendre c p n j hn hj hp hodd).2.2
    have hsum_ge : -(c.s : ℤ) * (K : ℤ) ≤ ∑ k ∈ Finset.Icc 1 K, phi_shift c p k n j := by
      calc -(c.s : ℤ) * (K : ℤ)
          = ∑ _k ∈ Finset.Icc 1 K, -(c.s : ℤ) := by simp [mul_comm]
        _ ≤ ∑ k ∈ Finset.Icc 1 K, phi_shift c p k n j :=
            Finset.sum_le_sum fun k hk => hpart1 k j (Finset.mem_Icc.mp hk).1 hj
    have hZ : (m : ℤ) ≤ (padicValInt p (qCoeff c n j) : ℤ) := by
      by_cases hle : c.s * K ≤ c.M * padicValNat p (Nat.factorial n)
      · simp only [m, Nat.cast_sub hle, Nat.cast_mul]
        linarith [hV1, hsum_ge]
      · have hm0 : m = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
        rw [hm0]; positivity
    have hm_le : m ≤ padicValInt p (qCoeff c n j) := by exact_mod_cast hZ
    rw [padicValInt] at hm_le
    exact (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr (qCoeff_ne_zero c n j hn hj))).mpr hm_le
  have hdvd_gcd : p ^ m ∣ gcdCoeff c n := Finset.dvd_gcd hdvd_all
  have hB3 := B3_gcd_and_series c n hn
  have hm_le_gcd : m ≤ padicValNat p (gcdCoeff c n) := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hB3.1.ne').mp hdvd_gcd
  have hm_Z : (m : ℤ) ≤ (padicValNat p (gcdCoeff c n) : ℤ) := by exact_mod_cast hm_le_gcd
  by_cases hle : c.s * K ≤ c.M * padicValNat p (Nat.factorial n)
  · simp only [m, Nat.cast_sub hle, Nat.cast_mul] at hm_Z
    linarith
  · have hlt : (c.M : ℤ) * (padicValNat p (Nat.factorial n) : ℤ) < (c.s : ℤ) * (K : ℤ) := by
      exact_mod_cast Nat.lt_of_not_ge hle
    have hgcd_nn : (0 : ℤ) ≤ (padicValNat p (gcdCoeff c n) : ℤ) := Nat.cast_nonneg _
    linarith

/-! ### `V4` computable table checker and `V3` large-prime lower bound -/

lemma floor_sub_floor_sub_eq_ite {x α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ⌊x⌋ - ⌊x - α⌋ = if Int.fract x < α then 1 else 0 := by
  have hx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  have hr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hr1 : Int.fract x < 1 := Int.fract_lt_one x
  split_ifs with h
  · have hfl : ⌊x - α⌋ = ⌊x⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    omega
  · push Not at h
    have hfl : ⌊x - α⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    omega

lemma floor_sub_eq_floor_sub_ite {y α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ⌊y - α⌋ = ⌊y⌋ - if Int.fract y < α then 1 else 0 := by
  have h := floor_sub_floor_sub_eq_ite (x := y) hα0 hα1
  omega

lemma Phi_val_eq_fract_sum (c : Case) {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Phi_val c α t =
      (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t + 1 / 2⌋) +
      (if Int.fract ((c.D : ℝ) * t) < α then 1 else 0) +
      (∑ i : Fin c.s, (if Int.fract ((c.d i : ℝ) * t) < α then (1 : ℤ) else 0)) +
      (∑ i : Fin c.s, (if Int.fract ((c.m i : ℝ) * t + 1 / 2) < α then (-1 : ℤ) else 0)) := by
  unfold Phi_val
  have hfl_α : ⌊α⌋ = 0 := floor_eq_zero_of_nonneg_of_lt_one hα0 hα1
  have hD := floor_sub_floor_sub_eq_ite (x := (c.D : ℝ) * t) hα0 hα1
  have hd : ∀ i : Fin c.s, ⌊(c.d i : ℝ) * t⌋ - ⌊(c.d i : ℝ) * t - α⌋ =
      if Int.fract ((c.d i : ℝ) * t) < α then 1 else 0 :=
    fun i => floor_sub_floor_sub_eq_ite hα0 hα1
  have hm : ∀ i : Fin c.s, ⌊2 * ((c.m i : ℝ) * t - α)⌋ - ⌊(c.m i : ℝ) * t - α⌋ =
      ⌊(c.m i : ℝ) * t + 1 / 2⌋ + if Int.fract ((c.m i : ℝ) * t + 1 / 2) < α then -1 else 0 := by
    intro i
    rw [floor_two_mul_sub_floor,
      show (c.m i : ℝ) * t - α + 1 / 2 = ((c.m i : ℝ) * t + 1 / 2) - α by ring,
      floor_sub_eq_floor_sub_ite hα0 hα1]
    split_ifs <;> omega
  rw [hfl_α, sub_zero, hD]
  simp_rw [hd, hm]
  rw [Finset.sum_add_distrib]
  ring

/-- Computable rational version of `mu_tab_val`. -/
def mu_tab_rat (c : Case) (t : ℚ) : ℕ :=
  ((mu_table c).filter (fun p => decide (p.1 ≤ t))).foldl (fun _ p => p.2) 0

lemma mu_tab_val_eq_rat_on_Ico (c : Case) {a b : ℚ} {t : ℝ}
    (hat : (a : ℝ) ≤ t) (htb : t < (b : ℝ))
    (hno : (mu_table c).all (fun p => decide (¬(a < p.1 ∧ p.1 < b))) = true) :
    mu_tab_val c t = mu_tab_rat c a := by
  unfold mu_tab_val mu_tab_rat
  congr 1
  rw [List.filter_congr]
  intro p hp
  have hno_p : ¬(a < p.1 ∧ p.1 < b) := of_decide_eq_true ((List.all_eq_true.mp hno) p hp)
  simp only [decide_eq_decide]
  constructor
  · intro hle
    have hlt_b : p.1 < b := by
      have : (p.1 : ℝ) < (b : ℝ) := lt_of_le_of_lt hle htb
      exact_mod_cast this
    by_contra hgt
    exact hno_p ⟨lt_of_not_ge hgt, hlt_b⟩
  · intro hle
    exact le_trans (by exact_mod_cast hle) hat

/-- Affine line `(A, offset, weight)` representing `A * t + offset` with weight `±1`. -/
def phiLines (c : Case) : List (ℕ × ℚ × ℤ) :=
  (c.D, 0, 1) :: (c.dList.map (fun d => (d, 0, 1))) ++ (c.mList.map (fun m => (m, 1 / 2, -1)))

/-- Insertion sort on a list by a rational key. -/
def insertByKey {α : Type} (key : α → ℚ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertByKey key x ys

def sortByKey {α : Type} (key : α → ℚ) : List α → List α
  | [] => []
  | x :: xs => insertByKey key x (sortByKey key xs)

lemma insertByKey_perm {α : Type} (key : α → ℚ) (x : α) (l : List α) :
    (insertByKey key x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertByKey]
  | cons y ys ih =>
    unfold insertByKey
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

lemma sortByKey_perm {α : Type} (key : α → ℚ) (l : List α) :
    (sortByKey key l).Perm l := by
  induction l with
  | nil => simp [sortByKey]
  | cons x xs ih =>
    exact (insertByKey_perm key x _).trans (List.Perm.cons x ih)

def tGrid : Case → List ℚ
  | .s2 =>
    [0, 1/12, 1/10, 1/6, 1/5, 1/4, 3/10, 1/3, 2/5, 5/12, 1/2,
     7/12, 3/5, 2/3, 7/10, 3/4, 4/5, 5/6, 9/10, 11/12, 1]
  | .s3 =>
    [0, 1/30, 1/28, 1/26, 1/15, 1/14, 1/13, 1/12, 1/11, 1/10, 3/28, 1/9, 3/26, 1/8, 2/15,
     1/7, 2/13, 1/6, 5/28, 2/11, 5/26, 1/5, 3/14, 2/9, 3/13, 7/30, 1/4, 4/15, 7/26, 3/11,
     2/7, 3/10, 4/13, 9/28, 1/3, 9/26, 5/14, 4/11, 11/30, 3/8, 5/13, 11/28, 2/5, 5/12, 11/26,
     3/7, 13/30, 4/9, 5/11, 6/13, 13/28, 7/15, 1/2, 8/15, 15/28, 7/13, 6/11, 5/9, 17/30, 4/7,
     15/26, 7/12, 3/5, 17/28, 8/13, 5/8, 19/30, 7/11, 9/14, 17/26, 2/3, 19/28, 9/13, 7/10, 5/7,
     8/11, 19/26, 11/15, 3/4, 23/30, 10/13, 7/9, 11/14, 4/5, 21/26, 9/11, 23/28, 5/6, 11/13, 6/7,
     13/15, 7/8, 23/26, 8/9, 25/28, 9/10, 10/11, 11/12, 12/13, 13/14, 14/15, 25/26, 27/28, 29/30, 1]

/-- Evaluate `base + ∑_{x ∈ L, x.1 < α} x.2`. -/
noncomputable def evalStepList (base : ℤ) (L : List (ℝ × ℤ)) (α : ℝ) : ℤ :=
  base + (L.map (fun x => if x.1 < α then x.2 else 0)).sum

lemma evalStepList_perm (base : ℤ) {L₁ L₂ : List (ℝ × ℤ)} (hp : L₁.Perm L₂) (α : ℝ) :
    evalStepList base L₁ α = evalStepList base L₂ α := by
  unfold evalStepList
  rw [(hp.map _).sum_eq]

lemma evalStepList_prefix_of_sorted (base : ℤ) (L : List (ℝ × ℤ)) (α : ℝ)
    (hsort : L.Pairwise (fun x y => x.1 ≤ y.1)) :
    ∃ k : ℕ, k ≤ L.length ∧
      (∀ i : ℕ, (hi : i < L.length) → (i < k ↔ L[i].1 < α)) ∧
      evalStepList base L α = base + ((L.take k).map Prod.snd).sum := by
  induction L with
  | nil =>
    exact ⟨0, le_rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim, by simp [evalStepList]⟩
  | cons a t ih =>
    rw [List.pairwise_cons] at hsort
    by_cases ha : a.1 < α
    · obtain ⟨k, hkle, hkiff, hkeq⟩ := ih hsort.2
      refine ⟨k + 1, by simp; omega, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simp [ha]
        | succ j =>
          simp only [List.getElem_cons_succ, Nat.succ_lt_succ_iff]
          exact hkiff j (by simp at hi; omega)
      · unfold evalStepList at hkeq ⊢
        simp only [List.map_cons, List.sum_cons, if_pos ha, List.take_succ_cons]
        linarith
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · intro i hi
        simp only [Nat.not_lt_zero, false_iff]
        cases i with
        | zero => exact ha
        | succ j =>
          have hmem : t[j]'(by simp at hi; omega) ∈ t := List.getElem_mem _
          have hle := hsort.1 _ hmem
          simp only [List.getElem_cons_succ]
          linarith
      · unfold evalStepList
        have hall : ∀ x ∈ a :: t, ¬(x.1 < α) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact ha
          · have := hsort.1 x hxt; linarith
        have hzero : ((a :: t).map (fun x => if x.1 < α then x.2 else 0)).sum = 0 := by
          have : (a :: t).map (fun x => if x.1 < α then x.2 else 0) = List.replicate (a :: t).length 0 := by
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_replicate]
            rw [if_neg (hall _ (List.getElem_mem _))]
          rw [this, List.sum_replicate, smul_zero]
        rw [hzero]; simp

lemma evalStepList_eq_take_at (base : ℤ) (L : List (ℝ × ℤ))
    (hsort : L.Pairwise (fun x y => x.1 ≤ y.1))
    (hrange : ∀ x ∈ L, 0 ≤ x.1 ∧ x.1 < 1)
    (k : ℕ) (hk : k ≤ L.length)
    (hbd : k = 0 ∨ k = L.length ∨ ∃ (hk1 : k - 1 < L.length) (hk2 : k < L.length), L[k - 1].1 < L[k].1) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ evalStepList base L α = base + ((L.take k).map Prod.snd).sum := by
  have heval : ∀ α : ℝ, (∀ i (hi : i < L.length), i < k ↔ L[i].1 < α) →
      evalStepList base L α = base + ((L.take k).map Prod.snd).sum := by
    intro α hiff
    obtain ⟨k', hk', hiff', heq'⟩ := evalStepList_prefix_of_sorted base L α hsort
    have hk_eq : k' = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := (hiff k' (by omega)).mp hlt
        have h2 := (hiff' k' (by omega)).mpr h1
        omega
      · have h1 := (hiff' k (by omega)).mp hgt
        have h2 := (hiff k (by omega)).mpr h1
        omega
    rw [heq', hk_eq]
  rcases hbd with rfl | rfl | ⟨hk1, hk2, hlt⟩
  · refine ⟨0, le_rfl, zero_lt_one, heval 0 fun i hi => ?_⟩
    have h0 := (hrange _ (List.getElem_mem hi)).1
    simp only [Nat.not_lt_zero, false_iff]; linarith
  · by_cases hlen : L.length = 0
    · refine ⟨0, le_rfl, zero_lt_one, heval 0 fun i hi => (by omega)⟩
    · set α : ℝ := (L[L.length - 1].1 + 1) / 2
      have hlast := hrange _ (List.getElem_mem (show L.length - 1 < L.length by omega))
      refine ⟨α, by dsimp [α]; linarith, by dsimp [α]; linarith, heval α fun i hi => ?_⟩
      simp only [hi, true_iff]
      have hle : L[i].1 ≤ L[L.length - 1].1 := by
        by_cases heqi : i = L.length - 1
        · simp [heqi]
        · exact List.pairwise_iff_getElem.mp hsort i (L.length - 1) hi (by omega) (by omega)
      dsimp [α]; linarith
  · set α : ℝ := (L[k - 1].1 + L[k].1) / 2
    have h1 := hrange _ (List.getElem_mem hk1)
    have h2 := hrange _ (List.getElem_mem hk2)
    refine ⟨α, by dsimp [α]; linarith, by dsimp [α]; linarith, heval α fun i hi => ?_⟩
    constructor
    · intro hik
      have hle : L[i].1 ≤ L[k - 1].1 := by
        by_cases heqi : i = k - 1
        · simp [heqi]
        · exact List.pairwise_iff_getElem.mp hsort i (k - 1) hi hk1 (by omega)
      dsimp [α]; linarith
    · intro hlt_α
      by_contra hge
      push Not at hge
      have hle : L[k].1 ≤ L[i].1 := by
        by_cases heqi : k = i
        · simp [heqi]
        · exact List.pairwise_iff_getElem.mp hsort k i hk2 hi (by omega)
      dsimp [α] at hlt_α; linarith

lemma Phi_val_eq_evalStepList (c : Case) {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Phi_val c α t =
      evalStepList (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t + 1 / 2⌋)
        ((phiLines c).map (fun x => (Int.fract ((x.1 : ℝ) * t + (x.2.1 : ℝ)), x.2.2))) α := by
  rw [Phi_val_eq_fract_sum c hα0 hα1]
  unfold evalStepList phiLines
  cases c
  · change (((∑ i : Fin 2, ⌊(Case.s2.m i : ℝ) * t + 1 / 2⌋) +
        (if Int.fract ((Case.s2.D : ℝ) * t) < α then 1 else 0) +
        (∑ i : Fin 2, (if Int.fract ((Case.s2.d i : ℝ) * t) < α then (1 : ℤ) else 0)) +
        (∑ i : Fin 2, (if Int.fract ((Case.s2.m i : ℝ) * t + 1 / 2) < α then (-1 : ℤ) else 0))) =
      (∑ i : Fin 2, ⌊(Case.s2.m i : ℝ) * t + 1 / 2⌋) + _)
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [Case.D, Case.d, Case.m, Case.dList, Case.mList]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons,
      List.sum_nil, Rat.cast_zero, add_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring
  · change (((∑ i : Fin 3, ⌊(Case.s3.m i : ℝ) * t + 1 / 2⌋) +
        (if Int.fract ((Case.s3.D : ℝ) * t) < α then 1 else 0) +
        (∑ i : Fin 3, (if Int.fract ((Case.s3.d i : ℝ) * t) < α then (1 : ℤ) else 0)) +
        (∑ i : Fin 3, (if Int.fract ((Case.s3.m i : ℝ) * t + 1 / 2) < α then (-1 : ℤ) else 0))) =
      (∑ i : Fin 3, ⌊(Case.s3.m i : ℝ) * t + 1 / 2⌋) + _)
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp [Case.D, Case.d, Case.m, Case.dList, Case.mList]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons,
      List.sum_nil, Rat.cast_zero, add_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring

/-- Computable checker for a single rational point `t = a`. -/
def checkPoint (c : Case) (a : ℚ) : Bool :=
  let v : ℤ := (mu_tab_rat c a : ℤ)
  let base : ℤ := (c.mList.map (fun (m : ℕ) => ((m : ℚ) * a + 1 / 2).floor)).sum
  let raw : List (ℚ × ℤ) :=
    (phiLines c).map (fun (A, off, w) =>
      let val := (A : ℚ) * a + off
      (val - (val.floor : ℚ), w))
  let L := sortByKey Prod.fst raw
  let sortedOk := (List.range (L.length - 1)).all (fun i =>
    match L[i]?, L[i + 1]? with
    | some x, some y => decide (x.1 ≤ y.1)
    | _, _ => true)
  let isBd (k : ℕ) : Bool :=
    k == 0 || k == L.length ||
    match L[k - 1]?, L[k]? with
    | some x, some y => decide (x.1 < y.1)
    | _, _ => false
  let ks := List.range (L.length + 1)
  let geOk := ks.all (fun k => !isBd k || decide (v ≤ base + ((L.take k).map Prod.snd).sum))
  let eqOk := ks.any (fun k => isBd k && decide (base + ((L.take k).map Prod.snd).sum = v))
  sortedOk && geOk && eqOk

/-- Computable checker for an open interval `(a, b)`. -/
def checkOpenInterval (c : Case) (a b : ℚ) : Bool :=
  let noTable := (mu_table c).all (fun p => decide (¬(a < p.1 ∧ p.1 < b)))
  let v : ℤ := (mu_tab_rat c a : ℤ)
  let mid : ℚ := (a + b) / 2
  let base : ℤ := (c.mList.map (fun (m : ℕ) => ((m : ℚ) * mid + 1 / 2).floor)).sum
  -- Each tuple: (ra, rb, rm, w)
  let raw : List (ℚ × ℚ × ℚ × ℤ) :=
    (phiLines c).map (fun (A, off, w) =>
      let K := ((A : ℚ) * mid + off).floor
      ((A : ℚ) * a + off - K, (A : ℚ) * b + off - K, (A : ℚ) * mid + off - K, w))
  let boundsOk := raw.all (fun (ra, rb, _, _) => decide (0 ≤ ra ∧ rb ≤ 1))
  let L := sortByKey (fun x => x.2.2.1) raw
  let sortedOk := (List.range (L.length - 1)).all (fun i =>
    match L[i]?, L[i + 1]? with
    | some x, some y => decide (x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1)
    | _, _ => true)
  let isBd (k : ℕ) : Bool :=
    k == 0 || k == L.length ||
    match L[k - 1]?, L[k]? with
    | some x, some y => decide (x.1 < y.1 ∨ x.2.1 < y.2.1)
    | _, _ => false
  let ks := List.range (L.length + 1)
  let geOk := ks.all (fun k => !isBd k || decide (v ≤ base + ((L.take k).map (fun x => x.2.2.2)).sum))
  let eqOk := ks.any (fun k => isBd k && decide (base + ((L.take k).map (fun x => x.2.2.2)).sum = v))
  decide (a < b) && noTable && boundsOk && sortedOk && geOk && eqOk

/-- Computable checker for all intervals of a grid `g` covering `[0, 1]`. -/
def checkGrid (c : Case) (g : List ℚ) : Bool :=
  match g with
  | [] => false
  | x0 :: _ =>
    decide (x0 = 0) &&
    decide (g.getLast? = some 1) &&
    (List.range (g.length - 1)).all (fun i =>
      match g[i]?, g[i + 1]? with
      | some a, some b => checkPoint c a && checkOpenInterval c a b
      | _, _ => false)

lemma checkGrid_s2 : checkGrid .s2 (tGrid .s2) = true := by decide +kernel
lemma checkGrid_s3 : checkGrid .s3 (tGrid .s3) = true := by decide +kernel

lemma pairwise_of_adj {α : Type} {R : α → α → Prop} [IsTrans α R] (l : List α)
    (h : ∀ i : ℕ, (hi : i + 1 < l.length) → R l[i] l[i + 1]) :
    l.Pairwise R := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j
    · subst heq; exact h i hj
    · exact IsTrans.trans _ _ _ (ih (by omega) (by omega)) (h j hj)

lemma base_mList_eq (c : Case) (t : ℝ) (Kfn : ℕ → ℤ)
    (hK : ∀ m ∈ c.mList, ⌊(m : ℝ) * t + 1 / 2⌋ = Kfn m) :
    (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t + 1 / 2⌋) = (c.mList.map Kfn).sum := by
  cases c
  · change (∑ i : Fin 2, ⌊(Case.s2.m i : ℝ) * t + 1 / 2⌋) = _
    rw [Fin.sum_univ_two]
    dsimp [Case.m, Case.mList]
    have h5 := hK 5 (by simp [Case.mList]); norm_num at h5
    have h6 := hK 6 (by simp [Case.mList]); norm_num at h6
    rw [h5, h6]; simp
  · change (∑ i : Fin 3, ⌊(Case.s3.m i : ℝ) * t + 1 / 2⌋) = _
    rw [Fin.sum_univ_three]
    dsimp [Case.m, Case.mList]
    have h13 := hK 13 (by simp [Case.mList]); norm_num at h13
    have h14 := hK 14 (by simp [Case.mList]); norm_num at h14
    have h15 := hK 15 (by simp [Case.mList]); norm_num at h15
    rw [h13, h14, h15]; simp; ring

lemma checkPoint_sound (c : Case) (a : ℚ) (hok : checkPoint c a = true) :
    (∀ α : ℝ, 0 ≤ α → α < 1 → (mu_tab_rat c a : ℤ) ≤ Phi_val c α (a : ℝ)) ∧
    (∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ Phi_val c α (a : ℝ) = (mu_tab_rat c a : ℤ)) := by
  unfold checkPoint at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hsort_b, hge_b⟩, heq_b⟩ := hok
  set v : ℤ := (mu_tab_rat c a : ℤ)
  set base : ℤ := (c.mList.map (fun (m : ℕ) => ((m : ℚ) * a + 1 / 2).floor)).sum
  set raw : List (ℚ × ℤ) := (phiLines c).map (fun (A, off, w) =>
    let val := (A : ℚ) * a + off; (val - (val.floor : ℚ), w))
  set L : List (ℚ × ℤ) := sortByKey Prod.fst raw
  set LR : List (ℝ × ℤ) := L.map (fun x => ((x.1 : ℝ), x.2))
  have hbase_eq : (∑ i : Fin c.s, ⌊(c.m i : ℝ) * (a : ℝ) + 1 / 2⌋) = base := by
    refine base_mList_eq c (a : ℝ) (fun m => ((m : ℚ) * a + 1 / 2).floor) fun m _ => ?_
    have hcast : (m : ℝ) * (a : ℝ) + 1 / 2 = (((m : ℚ) * a + 1 / 2 : ℚ) : ℝ) := by push_cast; ring
    rw [hcast, Rat.floor_cast]; rfl
  have hrawR : (phiLines c).map (fun x => (Int.fract ((x.1 : ℝ) * (a : ℝ) + (x.2.1 : ℝ)), x.2.2)) =
      raw.map (fun x => ((x.1 : ℝ), x.2)) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    have hcast : (x.1 : ℝ) * (a : ℝ) + (x.2.1 : ℝ) = (((x.1 : ℚ) * a + x.2.1 : ℚ) : ℝ) := by push_cast; ring
    rw [hcast, Int.fract, Rat.floor_cast]
    push_cast; rfl
  have hpermR : LR.Perm ((phiLines c).map (fun x => (Int.fract ((x.1 : ℝ) * (a : ℝ) + (x.2.1 : ℝ)), x.2.2))) := by
    rw [hrawR]
    exact (sortByKey_perm Prod.fst raw).map _
  have hPhi_eq : ∀ α : ℝ, 0 ≤ α → α < 1 → Phi_val c α (a : ℝ) = evalStepList base LR α := by
    intro α hα0 hα1
    rw [Phi_val_eq_evalStepList c hα0 hα1, hbase_eq, evalStepList_perm base hpermR α]
  have hsortR : LR.Pairwise (fun x y => x.1 ≤ y.1) := by
    haveI : IsTrans (ℝ × ℤ) (fun x y => x.1 ≤ y.1) := ⟨fun _ _ _ => le_trans⟩
    refine pairwise_of_adj LR fun i hi => ?_
    have hiL : i + 1 < L.length := by simpa [LR] using hi
    have hmem : i ∈ List.range (L.length - 1) := List.mem_range.mpr (by omega)
    have hstep := (List.all_eq_true.mp hsort_b) i hmem
    rw [List.getElem?_eq_getElem (by omega : i < L.length), List.getElem?_eq_getElem hiL] at hstep
    have hle : L[i].1 ≤ L[i + 1].1 := of_decide_eq_true hstep
    simpa [LR] using Rat.cast_le (K := ℝ).mpr hle
  have hrangeR : ∀ x ∈ LR, 0 ≤ x.1 ∧ x.1 < 1 := by
    intro x hx
    have hmem := hpermR.subset hx
    rcases List.mem_map.mp hmem with ⟨y, _, rfl⟩
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have htake_eq : ∀ k : ℕ, ((LR.take k).map Prod.snd).sum = ((L.take k).map Prod.snd).sum := by
    intro k; simp [LR, ← List.map_take, List.map_map, Function.comp_def]
  constructor
  · intro α hα0 hα1
    rw [hPhi_eq α hα0 hα1]
    obtain ⟨k, hkle, hkiff, hkeq⟩ := evalStepList_prefix_of_sorted base LR α hsortR
    rw [hkeq, htake_eq]
    have hk_mem : k ∈ List.range (L.length + 1) := List.mem_range.mpr (by simpa [LR] using Nat.lt_succ_of_le hkle)
    have hge_k := (List.all_eq_true.mp hge_b) k hk_mem
    have hbd_k : (k == 0 || k == L.length ||
        match L[k - 1]?, L[k]? with | some x, some y => decide (x.1 < y.1) | _, _ => false) = true := by
      by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hkl : k = L.length
        · simp [hkl]
        · have hk1 : k - 1 < L.length := by simp [LR] at hkle; omega
          have hk2 : k < L.length := by simp [LR] at hkle; omega
          have hk1' : k - 1 < LR.length := by simpa [LR] using hk1
          have hk2' : k < LR.length := by simpa [LR] using hk2
          have h1 : (LR[k - 1]'hk1').1 < α := (hkiff (k - 1) hk1').mp (by omega)
          have h2 : ¬((LR[k]'hk2').1 < α) := mt (hkiff k hk2').mpr (by omega)
          have hltR : (L[k - 1].1 : ℝ) < (L[k].1 : ℝ) := by simp [LR] at h1 h2; linarith
          have hltQ : L[k - 1].1 < L[k].1 := by exact_mod_cast hltR
          rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
          simp [hltQ]
    rw [hbd_k] at hge_k
    exact of_decide_eq_true (by simpa using hge_k)
  · obtain ⟨k, hk_mem, heq_k⟩ := List.any_eq_true.mp heq_b
    rw [Bool.and_eq_true] at heq_k
    have hkle : k ≤ LR.length := by
      have := List.mem_range.mp hk_mem; simp [LR]; omega
    have hbdR : k = 0 ∨ k = LR.length ∨ ∃ (hk1 : k - 1 < LR.length) (hk2 : k < LR.length), LR[k - 1].1 < LR[k].1 := by
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · by_cases hkl : k = L.length
        · exact Or.inr (Or.inl (by simp [LR, hkl]))
        · have hk1 : k - 1 < L.length := by simp [LR] at hkle; omega
          have hk2 : k < L.length := by simp [LR] at hkle; omega
          have hb := heq_k.1
          rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hb
          simp only [Bool.or_eq_true, beq_iff_eq, hk0, hkl, false_or] at hb
          have hltQ : L[k - 1].1 < L[k].1 := of_decide_eq_true hb
          exact Or.inr (Or.inr ⟨by simpa [LR] using hk1, by simpa [LR] using hk2, by simpa [LR] using Rat.cast_lt (K := ℝ).mpr hltQ⟩)
    obtain ⟨α, hα0, hα1, heval⟩ := evalStepList_eq_take_at base LR hsortR hrangeR k hkle hbdR
    refine ⟨α, hα0, hα1, ?_⟩
    rw [hPhi_eq α hα0 hα1, heval, htake_eq]
    exact of_decide_eq_true heq_k.2

lemma affine_interp_gt_zero {a b t ra rb : ℝ} (hat : a < t) (htb : t < b)
    (hra : 0 ≤ ra) (hrb : 0 ≤ rb) (hstrict : 0 < ra ∨ 0 < rb) :
    0 < ((b - t) * ra + (t - a) * rb) / (b - a) := by
  refine div_pos ?_ (by linarith)
  rcases hstrict with h | h
  · have h1 : 0 < (b - t) * ra := mul_pos (by linarith) h
    have h2 : 0 ≤ (t - a) * rb := mul_nonneg (by linarith) hrb
    linarith
  · have h1 : 0 ≤ (b - t) * ra := mul_nonneg (by linarith) hra
    have h2 : 0 < (t - a) * rb := mul_pos (by linarith) h
    linarith

lemma checkOpenInterval_sound (c : Case) (a b : ℚ) (hok : checkOpenInterval c a b = true) :
    ∀ t : ℝ, (a : ℝ) < t → t < (b : ℝ) →
      mu_tab_val c t = mu_tab_rat c a ∧
      (∀ α : ℝ, 0 ≤ α → α < 1 → (mu_tab_rat c a : ℤ) ≤ Phi_val c α t) ∧
      (∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ Phi_val c α t = (mu_tab_rat c a : ℤ)) := by
  unfold checkOpenInterval at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hab_b, hno_b⟩, hbds_b⟩, hsort_b⟩, hge_b⟩, heq_b⟩ := hok
  have hab : a < b := of_decide_eq_true hab_b
  set v : ℤ := (mu_tab_rat c a : ℤ)
  set mid : ℚ := (a + b) / 2
  set base : ℤ := (c.mList.map (fun (m : ℕ) => ((m : ℚ) * mid + 1 / 2).floor)).sum
  set raw : List (ℚ × ℚ × ℚ × ℤ) :=
    (phiLines c).map (fun (A, off, w) =>
      let K := ((A : ℚ) * mid + off).floor
      ((A : ℚ) * a + off - K, (A : ℚ) * b + off - K, (A : ℚ) * mid + off - K, w))
  set L : List (ℚ × ℚ × ℚ × ℤ) := sortByKey (fun x => x.2.2.1) raw
  intro t hat htb
  refine ⟨mu_tab_val_eq_rat_on_Ico c hat.le htb hno_b, ?_⟩
  -- For any tuple (ra, rb, rm, w) coming from line (A, off, w), its value at t is linear interpolation!
  let valAt (x : ℚ × ℚ × ℚ × ℤ) : ℝ :=
    (((b : ℝ) - t) * (x.1 : ℝ) + (t - (a : ℝ)) * (x.2.1 : ℝ)) / ((b : ℝ) - (a : ℝ))
  have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by linarith
  have hvalAt_line : ∀ x ∈ phiLines c,
      let K := ((x.1 : ℚ) * mid + x.2.1).floor
      let ra : ℚ := (x.1 : ℚ) * a + x.2.1 - K
      let rb : ℚ := (x.1 : ℚ) * b + x.2.1 - K
      valAt (ra, rb, (x.1 : ℚ) * mid + x.2.1 - K, x.2.2) =
        (x.1 : ℝ) * t + (x.2.1 : ℝ) - (K : ℝ) ∧
      0 < (x.1 : ℝ) * t + (x.2.1 : ℝ) - (K : ℝ) ∧
      (x.1 : ℝ) * t + (x.2.1 : ℝ) - (K : ℝ) < 1 := by
    intro x hx
    set K := ((x.1 : ℚ) * mid + x.2.1).floor
    set ra : ℚ := (x.1 : ℚ) * a + x.2.1 - K
    set rb : ℚ := (x.1 : ℚ) * b + x.2.1 - K
    have hA_pos : 0 < x.1 := by
      cases c <;> simp only [phiLines, Case.D, Case.dList, Case.mList, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hmem_raw : (ra, rb, (x.1 : ℚ) * mid + x.2.1 - K, x.2.2) ∈ raw :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    have hbd := of_decide_eq_true ((List.all_eq_true.mp hbds_b) _ hmem_raw)
    have hra0 : (0 : ℝ) ≤ (ra : ℝ) := by exact_mod_cast hbd.1
    have hrb1 : (rb : ℝ) ≤ 1 := by exact_mod_cast hbd.2
    have hlin : valAt (ra, rb, (x.1 : ℚ) * mid + x.2.1 - K, x.2.2) =
        (x.1 : ℝ) * t + (x.2.1 : ℝ) - (K : ℝ) := by
      dsimp only [valAt, ra, rb]
      push_cast
      field_simp [hba_pos.ne']
      ring
    have hlt_a : (ra : ℝ) < (x.1 : ℝ) * t + (x.2.1 : ℝ) - (K : ℝ) := by
      dsimp only [ra]; push_cast
      have hAR : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hA_pos
      nlinarith
    have hlt_b : (x.1 : ℝ) * t + (x.2.1 : ℝ) - (K : ℝ) < (rb : ℝ) := by
      dsimp only [rb]; push_cast
      have hAR : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hA_pos
      nlinarith
    exact ⟨hlin, lt_of_le_of_lt hra0 hlt_a, lt_of_lt_of_le hlt_b hrb1⟩
  have hbase_eq : (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t + 1 / 2⌋) = base := by
    refine base_mList_eq c t (fun m => ((m : ℚ) * mid + 1 / 2).floor) fun m hm => ?_
    have hmem : (m, (1 / 2 : ℚ), (-1 : ℤ)) ∈ phiLines c := by
      unfold phiLines
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
    have ⟨_, hgt0, hlt1⟩ := hvalAt_line _ hmem
    rw [Int.floor_eq_iff]
    push_cast at hgt0 hlt1 ⊢
    constructor <;> linarith
  set LR : List (ℝ × ℤ) := L.map (fun x => (valAt x, x.2.2.2))
  have hrawR : (phiLines c).map (fun x => (Int.fract ((x.1 : ℝ) * t + (x.2.1 : ℝ)), x.2.2)) =
      raw.map (fun x => (valAt x, x.2.2.2)) := by
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have ⟨hlin, hgt0, hlt1⟩ := hvalAt_line x hx
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    rw [hlin, Int.fract]
    have hfl : ⌊(x.1 : ℝ) * t + (x.2.1 : ℝ)⌋ = ((x.1 : ℚ) * mid + x.2.1).floor := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [hfl]
  have hpermR : LR.Perm ((phiLines c).map (fun x => (Int.fract ((x.1 : ℝ) * t + (x.2.1 : ℝ)), x.2.2))) := by
    rw [hrawR]
    exact (sortByKey_perm (fun x => x.2.2.1) raw).map _
  have hPhi_eq : ∀ α : ℝ, 0 ≤ α → α < 1 → Phi_val c α t = evalStepList base LR α := by
    intro α hα0 hα1
    rw [Phi_val_eq_evalStepList c hα0 hα1, hbase_eq, evalStepList_perm base hpermR α]
  have hsortR : LR.Pairwise (fun x y => x.1 ≤ y.1) := by
    haveI : IsTrans (ℝ × ℤ) (fun x y => x.1 ≤ y.1) := ⟨fun _ _ _ => le_trans⟩
    refine pairwise_of_adj LR fun i hi => ?_
    have hiL : i + 1 < L.length := by simpa [LR] using hi
    have hmem : i ∈ List.range (L.length - 1) := List.mem_range.mpr (by omega)
    have hstep := (List.all_eq_true.mp hsort_b) i hmem
    rw [List.getElem?_eq_getElem (by omega : i < L.length), List.getElem?_eq_getElem hiL] at hstep
    obtain ⟨ha_le, hb_le⟩ := of_decide_eq_true hstep
    have haR : (L[i].1 : ℝ) ≤ (L[i + 1].1 : ℝ) := by exact_mod_cast ha_le
    have hbR : (L[i].2.1 : ℝ) ≤ (L[i + 1].2.1 : ℝ) := by exact_mod_cast hb_le
    simp only [LR, List.getElem_map, valAt]
    exact div_le_div_of_nonneg_right (by nlinarith) hba_pos.le
  have hrangeR : ∀ x ∈ LR, 0 ≤ x.1 ∧ x.1 < 1 := by
    intro x hx
    have hmem := hpermR.subset hx
    rcases List.mem_map.mp hmem with ⟨y, _, rfl⟩
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have htake_eq : ∀ k : ℕ, ((LR.take k).map Prod.snd).sum = ((L.take k).map (fun x => x.2.2.2)).sum := by
    intro k; simp [LR, ← List.map_take, List.map_map, Function.comp_def]
  constructor
  · intro α hα0 hα1
    rw [hPhi_eq α hα0 hα1]
    obtain ⟨k, hkle, hkiff, hkeq⟩ := evalStepList_prefix_of_sorted base LR α hsortR
    rw [hkeq, htake_eq]
    have hk_mem : k ∈ List.range (L.length + 1) := List.mem_range.mpr (by simpa [LR] using Nat.lt_succ_of_le hkle)
    have hge_k := (List.all_eq_true.mp hge_b) k hk_mem
    have hbd_k : (k == 0 || k == L.length ||
        match L[k - 1]?, L[k]? with | some x, some y => decide (x.1 < y.1 ∨ x.2.1 < y.2.1) | _, _ => false) = true := by
      by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hkl : k = L.length
        · simp [hkl]
        · have hk1 : k - 1 < L.length := by simp [LR] at hkle; omega
          have hk2 : k < L.length := by simp [LR] at hkle; omega
          have hk1' : k - 1 < LR.length := by simpa [LR] using hk1
          have hk2' : k < LR.length := by simpa [LR] using hk2
          have h1 : (LR[k - 1]'hk1').1 < α := (hkiff (k - 1) hk1').mp (by omega)
          have h2 : ¬((LR[k]'hk2').1 < α) := mt (hkiff k hk2').mpr (by omega)
          have hltR : valAt L[k - 1] < valAt L[k] := by simp [LR] at h1 h2; linarith
          have hstep := (List.all_eq_true.mp hsort_b) (k - 1) (List.mem_range.mpr (by omega))
          have hsub_add : k - 1 + 1 = k := by omega
          rw [hsub_add, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hstep
          obtain ⟨ha_le, hb_le⟩ := of_decide_eq_true hstep
          have hor : L[k - 1].1 < L[k].1 ∨ L[k - 1].2.1 < L[k].2.1 := by
            by_contra hnot
            push Not at hnot
            have heqa : L[k - 1].1 = L[k].1 := le_antisymm ha_le hnot.1
            have heqb : L[k - 1].2.1 = L[k].2.1 := le_antisymm hb_le hnot.2
            have : valAt L[k - 1] = valAt L[k] := by simp [valAt, heqa, heqb]
            linarith
          rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
          simp [hor]
    rw [hbd_k] at hge_k
    exact of_decide_eq_true (by simpa using hge_k)
  · obtain ⟨k, hk_mem, heq_k⟩ := List.any_eq_true.mp heq_b
    rw [Bool.and_eq_true] at heq_k
    have hkle : k ≤ LR.length := by
      have := List.mem_range.mp hk_mem; simp [LR]; omega
    have hbdR : k = 0 ∨ k = LR.length ∨ ∃ (hk1 : k - 1 < LR.length) (hk2 : k < LR.length), LR[k - 1].1 < LR[k].1 := by
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · by_cases hkl : k = L.length
        · exact Or.inr (Or.inl (by simp [LR, hkl]))
        · have hk1 : k - 1 < L.length := by simp [LR] at hkle; omega
          have hk2 : k < L.length := by simp [LR] at hkle; omega
          have hb := heq_k.1
          rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hb
          simp only [Bool.or_eq_true, beq_iff_eq, hk0, hkl, false_or] at hb
          have hor : L[k - 1].1 < L[k].1 ∨ L[k - 1].2.1 < L[k].2.1 := of_decide_eq_true hb
          have hstep := (List.all_eq_true.mp hsort_b) (k - 1) (List.mem_range.mpr (by omega))
          have hsub_add : k - 1 + 1 = k := by omega
          rw [hsub_add, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hstep
          obtain ⟨ha_le, hb_le⟩ := of_decide_eq_true hstep
          have hltR : valAt L[k - 1] < valAt L[k] := by
            have hdiff : valAt L[k] - valAt L[k - 1] =
                (((b : ℝ) - t) * ((L[k].1 : ℝ) - (L[k - 1].1 : ℝ)) +
                 (t - (a : ℝ)) * ((L[k].2.1 : ℝ) - (L[k - 1].2.1 : ℝ))) / ((b : ℝ) - (a : ℝ)) := by
              dsimp [valAt]; field_simp [hba_pos.ne']; ring
            have hpos := affine_interp_gt_zero hat htb
              (sub_nonneg.mpr (Rat.cast_le (K := ℝ).mpr ha_le))
              (sub_nonneg.mpr (Rat.cast_le (K := ℝ).mpr hb_le))
              (hor.imp (fun h => sub_pos.mpr (Rat.cast_lt (K := ℝ).mpr h)) (fun h => sub_pos.mpr (Rat.cast_lt (K := ℝ).mpr h)))
            linarith
          exact Or.inr (Or.inr ⟨by simpa [LR] using hk1, by simpa [LR] using hk2, by simpa [LR] using hltR⟩)
    obtain ⟨α, hα0, hα1, heval⟩ := evalStepList_eq_take_at base LR hsortR hrangeR k hkle hbdR
    refine ⟨α, hα0, hα1, ?_⟩
    rw [hPhi_eq α hα0 hα1, heval, htake_eq]
    exact of_decide_eq_true heq_k.2

lemma mu_tab_val_sound_aux (c : Case) :
    (∀ t α : ℝ, 0 ≤ t → t < 1 → 0 ≤ α → α < 1 →
      (mu_tab_val c t : ℤ) ≤ Phi_val c α t) ∧
    (∀ t : ℝ, 0 ≤ t → t < 1 →
      ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ Phi_val c α t = (mu_tab_val c t : ℤ)) := by
  have hgrid : checkGrid c (tGrid c) = true := by
    cases c
    · exact checkGrid_s2
    · exact checkGrid_s3
  set g := tGrid c
  have hg_ne : g ≠ [] := by intro h; rw [h] at hgrid; simp [checkGrid] at hgrid
  have hg_pos : 0 < g.length := List.length_pos_iff.mpr hg_ne
  cases hg_eq : g with
  | nil => exact absurd hg_eq hg_ne
  | cons x0 xs =>
    rw [hg_eq] at hgrid hg_pos
    unfold checkGrid at hgrid
    simp only [Bool.and_eq_true] at hgrid
    obtain ⟨⟨hx0, hlast⟩, hall⟩ := hgrid
    have hx0' : x0 = 0 := of_decide_eq_true hx0
    have hlast' : (x0 :: xs).getLast? = some 1 := of_decide_eq_true hlast
    have hlen_gt1 : 1 < (x0 :: xs).length := by
      cases xs with
      | nil => simp [hx0'] at hlast'
      | cons _ _ => simp
    have hlast_val : (x0 :: xs)[(x0 :: xs).length - 1] = 1 := by
      have hne : (x0 :: xs) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast'
      have := Option.some.inj hlast'
      rw [← this, List.getLast_eq_getElem]
    have hpair : (x0 :: xs).Pairwise (· < ·) := by
      refine pairwise_of_adj (x0 :: xs) fun i hi => ?_
      have hi_mem : i ∈ List.range ((x0 :: xs).length - 1) := List.mem_range.mpr (by omega)
      have hstep := (List.all_eq_true.mp hall) i hi_mem
      rw [List.getElem?_eq_getElem (by omega : i < (x0 :: xs).length), List.getElem?_eq_getElem hi] at hstep
      rw [Bool.and_eq_true] at hstep
      have hopen := hstep.2
      unfold checkOpenInterval at hopen
      dsimp only at hopen
      simp only [Bool.and_eq_true] at hopen
      exact of_decide_eq_true hopen.1.1.1.1.1
    have hfind : ∀ t : ℝ, 0 ≤ t → t < 1 →
        ∃ i : ℕ, ∃ (hi : i + 1 < (x0 :: xs).length),
          ((x0 :: xs)[i] : ℝ) ≤ t ∧ t < ((x0 :: xs)[i + 1] : ℝ) := by
      intro t ht0 ht1
      set S := (Finset.range (x0 :: xs).length).filter (fun j => ∃ hj : j < (x0 :: xs).length, ((x0 :: xs)[j] : ℝ) ≤ t)
      have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg_pos, hg_pos, by simp [hx0', ht0]⟩
      set i := S.max' ⟨0, h0_mem⟩
      have hi_mem := Finset.max'_mem S ⟨0, h0_mem⟩
      obtain ⟨hi_len, hi_le⟩ := (Finset.mem_filter.mp hi_mem).2
      have hi_ne_last : i ≠ (x0 :: xs).length - 1 := by
        intro heq
        have h1 : (x0 :: xs)[i]'hi_len = 1 := by
          have : (x0 :: xs)[i]'hi_len = (x0 :: xs)[(x0 :: xs).length - 1]'(by omega) := by congr 1
          rw [this, hlast_val]
        have hi_le' : ((x0 :: xs)[i]'hi_len : ℝ) ≤ t := hi_le
        rw [h1] at hi_le'; push_cast at hi_le'; linarith
      have hi_succ : i + 1 < (x0 :: xs).length := by omega
      have hlt_succ : t < ((x0 :: xs)[i + 1] : ℝ) := by
        by_contra hge
        push Not at hge
        have hmem_succ : i + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_succ, hi_succ, hge⟩
        have := Finset.le_max' S (i + 1) hmem_succ
        omega
      exact ⟨i, hi_succ, hi_le, hlt_succ⟩
    have hboth : ∀ t : ℝ, 0 ≤ t → t < 1 →
        (∀ α : ℝ, 0 ≤ α → α < 1 → (mu_tab_val c t : ℤ) ≤ Phi_val c α t) ∧
        (∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ Phi_val c α t = (mu_tab_val c t : ℤ)) := by
      intro t ht0 ht1
      obtain ⟨i, hi, hle, hlt⟩ := hfind t ht0 ht1
      have hstep := (List.all_eq_true.mp hall) i (List.mem_range.mpr (by omega))
      rw [List.getElem?_eq_getElem (by omega : i < (x0 :: xs).length), List.getElem?_eq_getElem hi] at hstep
      rw [Bool.and_eq_true] at hstep
      rcases eq_or_lt_of_le hle with rfl | hstrict
      · have hopen := hstep.2
        unfold checkOpenInterval at hopen
        dsimp only at hopen
        simp only [Bool.and_eq_true] at hopen
        have hmu_eq : mu_tab_val c ((x0 :: xs)[i] : ℝ) = mu_tab_rat c (x0 :: xs)[i] :=
          mu_tab_val_eq_rat_on_Ico c le_rfl hlt hopen.1.1.1.1.2
        rw [hmu_eq]
        exact checkPoint_sound c _ hstep.1
      · obtain ⟨hmu_eq, hge, hex⟩ := checkOpenInterval_sound c _ _ hstep.2 t hstrict hlt
        rw [hmu_eq]
        exact ⟨hge, hex⟩
    exact ⟨fun t α ht0 ht1 hα0 hα1 => (hboth t ht0 ht1).1 α hα0 hα1,
      fun t ht0 ht1 => (hboth t ht0 ht1).2⟩

lemma abs_mul_fract_sub_int_gt_inv_p {p l : ℕ} {t : ℝ} (hp : 2 ≤ p)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hl1 : 1 ≤ l)
    (hfarey_l : ∀ h : ℕ, h ≤ l → (4 : ℝ) / (p : ℝ) < |t - (h : ℝ) / (l : ℝ)|) (k : ℤ) :
    ((p : ℝ))⁻¹ < |(l : ℝ) * t - (k : ℝ)| := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have h1_gt : ((p : ℝ))⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; exact_mod_cast (show 1 < p by omega)
  by_cases hk0 : k < 0
  · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hlt : 0 ≤ (l : ℝ) * t := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  · by_cases hkl : (l : ℤ) < k
    · have hk_ge : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show (l : ℤ) + 1 ≤ k by omega)
      have hlt : (l : ℝ) * t < (l : ℝ) := by nlinarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · push Not at hk0 hkl
      set h : ℕ := k.toNat
      have hh_eq : (h : ℤ) = k := Int.toNat_of_nonneg hk0
      have hh_le : h ≤ l := by omega
      have hf := hfarey_l h hh_le
      have hrew : |(l : ℝ) * t - (k : ℝ)| = (l : ℝ) * |t - (h : ℝ) / (l : ℝ)| := by
        have hkR : (k : ℝ) = (h : ℝ) := by exact_mod_cast hh_eq.symm
        calc |(l : ℝ) * t - (k : ℝ)| = |(l : ℝ) * (t - (h : ℝ) / (l : ℝ))| := by
              rw [hkR]; congr 1; field_simp [hl_pos.ne']
          _ = (l : ℝ) * |t - (h : ℝ) / (l : ℝ)| := by rw [abs_mul, abs_of_pos hl_pos]
      rw [hrew]
      have hl1R : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
      have h4 : ((p : ℝ))⁻¹ < (4 : ℝ) / (p : ℝ) := by
        rw [inv_eq_one_div]; exact div_lt_div_of_pos_right (by norm_num) hp_pos
      exact lt_of_lt_of_le (lt_trans h4 hf) (le_mul_of_one_le_left (abs_nonneg _) hl1R)

/-- Blueprint `V3` (v2, Lemma 4(b)): Large-prime lower bound `v_p(g_n) - M v_p(n!) ≥ μ_s({n/p})`
away from Farey neighborhoods of denominator `≤ 2 m_s`. -/
theorem V3_gcd_valuation_large_primes (c : Case) (p n : ℕ) (hn : 1 ≤ n)
    (hp : Nat.Prime p) (hodd : p ≠ 2)
    (hplarge : Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2 < (p : ℝ))
    (hfarey : ∀ l h : ℕ, 1 ≤ l → l ≤ 2 * c.ms → h ≤ l →
      (4 : ℝ) / (p : ℝ) < |Int.fract ((n : ℝ) / (p : ℝ)) - (h : ℝ) / (l : ℝ)|) :
    (mu_tab_val c (Int.fract ((n : ℝ) / (p : ℝ))) : ℤ) ≤
      (padicValNat p (gcdCoeff c n) : ℤ) - (c.M : ℤ) * (padicValNat p (Nat.factorial n) : ℤ) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  set t : ℝ := Int.fract ((n : ℝ) / (p : ℝ))
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t < 1 := Int.fract_lt_one _
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_sq : 2 * c.ms * n < p ^ 2 := by
    have hsq_lt : Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) < (p : ℝ) := by linarith
    have hnn : 0 ≤ 2 * (c.ms : ℝ) * (n : ℝ) := by positivity
    have hltR : 2 * (c.ms : ℝ) * (n : ℝ) < (p : ℝ) ^ 2 := by
      have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hsq_lt
      rwa [Real.mul_self_sqrt hnn, ← sq] at this
    exact_mod_cast hltR
  have hlog_le1 : Nat.log p (2 * c.ms * n) ≤ 1 := by
    have hpos : 2 * c.ms * n ≠ 0 := by
      have : 0 < c.ms := by cases c <;> decide
      positivity
    have hlt2 : Nat.log p (2 * c.ms * n) < 2 := Nat.log_lt_of_lt_pow hpos hp_sq
    omega
  -- Reduce to showing ∀ j ≤ c.J n, mu_tab_val c t ≤ padicValInt p (qCoeff c n j) - M * v_p(n!)
  set target : ℕ := c.M * padicValNat p (Nat.factorial n) + mu_tab_val c t
  suffices hall : ∀ j ∈ Finset.range (c.J n + 1), p ^ target ∣ (qCoeff c n j).natAbs by
    have hdvd_gcd : p ^ target ∣ gcdCoeff c n := Finset.dvd_gcd hall
    have hB3 := B3_gcd_and_series c n hn
    have hle_gcd : target ≤ padicValNat p (gcdCoeff c n) := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hB3.1.ne').mp hdvd_gcd
    have hZ : (target : ℤ) ≤ (padicValNat p (gcdCoeff c n) : ℤ) := by exact_mod_cast hle_gcd
    simp only [target, Nat.cast_add, Nat.cast_mul] at hZ
    linarith
  intro j hj_mem
  have hj : j ≤ c.J n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
  suffices hqj : (mu_tab_val c t : ℤ) ≤
      (padicValInt p (qCoeff c n j) : ℤ) - (c.M : ℤ) * (padicValNat p (Nat.factorial n) : ℤ) by
    have hZ : (target : ℤ) ≤ (padicValInt p (qCoeff c n j) : ℤ) := by
      simp only [target, Nat.cast_add, Nat.cast_mul]; linarith
    have hnat : target ≤ padicValInt p (qCoeff c n j) := by exact_mod_cast hZ
    rw [padicValInt] at hnat
    exact (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr (qCoeff_ne_zero c n j hn hj))).mpr hnat
  have hV1 := (V1_Phi_periodicity_and_legendre c p n j hn hj hp hodd).2.2
  rw [hV1]
  by_cases hlog0 : Nat.log p (2 * c.ms * n) = 0
  · rw [hlog0]
    have hlt_p : 2 * c.ms * n < p := (Nat.log_eq_zero_iff.mp hlog0).resolve_right (by have := hp.two_le; omega)
    have hnp_lt : (n : ℝ) / (p : ℝ) < (1 / 12 : ℝ) := by
      rw [div_lt_iff₀ hp_pos]
      have hms6 : 6 ≤ c.ms := by cases c <;> decide
      have h12 : 12 * n ≤ 2 * c.ms * n := by nlinarith
      have : (12 * n : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_le_of_lt h12 hlt_p
      push_cast at this; linarith
    have ht_eq : t = (n : ℝ) / (p : ℝ) := Int.fract_eq_self.mpr ⟨by positivity, by linarith⟩
    have hmu0 : mu_tab_val c t = 0 := by
      have h12 : mu_tab_val c t = mu_tab_rat c 0 :=
        mu_tab_val_eq_rat_on_Ico c (a := 0) (b := 1 / 12) (by positivity) (by push_cast; linarith)
          (by cases c <;> decide +kernel)
      rw [h12]; cases c <;> decide +kernel
    rw [hmu0]; simp
  · have hlog1 : Nat.log p (2 * c.ms * n) = 1 := by omega
    rw [hlog1]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.sum_singleton]
    -- Now prove (mu_tab_val c t : ℤ) ≤ phi_shift c p 1 n j
    unfold phi_shift
    simp only [pow_one]
    set α : ℝ := Int.fract ((j : ℝ) / (p : ℝ))
    set ε : ℝ := ((p : ℝ))⁻¹
    have hα0 : 0 ≤ α := Int.fract_nonneg _
    have hα1 : α < 1 := Int.fract_lt_one _
    have hε_pos : 0 < ε := inv_pos.mpr hp_pos
    have hfl_α : ⌊α⌋ = 0 := floor_eq_zero_of_nonneg_of_lt_one hα0 hα1
    -- For every i, ⌊d_i * t + ε⌋ = ⌊d_i * t⌋ and Int.fract (d_i * t + ε) = Int.fract (d_i * t) + ε
    have hdi_no_jump : ∀ i : Fin c.s,
        ⌊(c.d i : ℝ) * t + ε⌋ = ⌊(c.d i : ℝ) * t⌋ ∧
        Int.fract ((c.d i : ℝ) * t + ε) = Int.fract ((c.d i : ℝ) * t) + ε := by
      intro i
      have hdi1 : 1 ≤ c.d i := by cases c <;> fin_cases i <;> decide
      have hdi_le : c.d i ≤ 2 * c.ms := by cases c <;> fin_cases i <;> decide
      have hsep := abs_mul_fract_sub_int_gt_inv_p hp.two_le ht0 ht1 hdi1
        (fun h hh => hfarey (c.d i) h hdi1 hdi_le hh) (⌊(c.d i : ℝ) * t⌋ + 1)
      have hlt_fl : (c.d i : ℝ) * t < (⌊(c.d i : ℝ) * t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hgt_fl : (⌊(c.d i : ℝ) * t⌋ : ℝ) ≤ (c.d i : ℝ) * t := Int.floor_le _
      rw [abs_sub_comm, abs_of_pos (by push_cast; linarith)] at hsep
      have hfl : ⌊(c.d i : ℝ) * t + ε⌋ = ⌊(c.d i : ℝ) * t⌋ := by
        rw [Int.floor_eq_iff]; push_cast at hsep ⊢; constructor <;> linarith
      refine ⟨hfl, ?_⟩
      simp only [Int.fract, hfl]; ring
    have hphi_rew :
        ⌊(c.D : ℝ) * t⌋ - ⌊α⌋ - ⌊(c.D : ℝ) * t - α⌋ +
        (∑ i : Fin c.s, (⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋)) +
        (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋) =
        (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t + 1 / 2⌋) +
        (if Int.fract ((c.D : ℝ) * t) < α then 1 else 0) +
        (∑ i : Fin c.s, (if Int.fract ((c.d i : ℝ) * t) + ε < α then (1 : ℤ) else 0)) +
        (∑ i : Fin c.s, (if Int.fract ((c.m i : ℝ) * t + 1 / 2) < α then (-1 : ℤ) else 0)) := by
      rw [hfl_α, sub_zero, floor_sub_floor_sub_eq_ite hα0 hα1]
      have hd_eq : ∀ i : Fin c.s, ⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋ =
          if Int.fract ((c.d i : ℝ) * t) + ε < α then 1 else 0 := fun i => by
        rw [floor_sub_floor_sub_eq_ite hα0 hα1, (hdi_no_jump i).2]
      have hm_eq : ∀ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋ =
          ⌊(c.m i : ℝ) * t + 1 / 2⌋ + if Int.fract ((c.m i : ℝ) * t + 1 / 2) < α then -1 else 0 := fun i => by
        rw [show (c.m i : ℝ) * t - α + 1 / 2 = ((c.m i : ℝ) * t + 1 / 2) - α by ring,
          floor_sub_eq_floor_sub_ite hα0 hα1]
        split_ifs <;> omega
      simp_rw [hd_eq, hm_eq]
      rw [Finset.sum_add_distrib]
      ring
    change (mu_tab_val c t : ℤ) ≤ _
    rw [hphi_rew]
    by_cases hex : ∃ i0 : Fin c.s, Int.fract ((c.d i0 : ℝ) * t) < α ∧ α ≤ Int.fract ((c.d i0 : ℝ) * t) + ε
    · obtain ⟨i0, hi0_lt, hi0_le⟩ := hex
      set α' : ℝ := Int.fract ((c.d i0 : ℝ) * t)
      have hα'0 : 0 ≤ α' := Int.fract_nonneg _
      have hα'1 : α' < 1 := Int.fract_lt_one _
      refine le_trans ((mu_tab_val_sound_aux c).1 t α' ht0 ht1 hα'0 hα'1) ?_
      rw [Phi_val_eq_fract_sum c hα'0 hα'1]
      -- Compare term by term!
      have hD_le : (if Int.fract ((c.D : ℝ) * t) < α' then (1 : ℤ) else 0) ≤
          (if Int.fract ((c.D : ℝ) * t) < α then 1 else 0) := by
        split_ifs with h1 h2
        · exact le_rfl
        · linarith
        · exact zero_le_one
        · exact le_rfl
      have hd_le : ∀ i : Fin c.s,
          (if Int.fract ((c.d i : ℝ) * t) < α' then (1 : ℤ) else 0) ≤
          (if Int.fract ((c.d i : ℝ) * t) + ε < α then 1 else 0) := by
        intro i
        by_cases hii0 : i = i0
        · subst hii0; simp [α']; split_ifs <;> omega
        · -- |fract(d_i * t) - fract(d_{i0} * t)| > ε
          have hsep_d : ε < |Int.fract ((c.d i : ℝ) * t) - α'| := by
            have hne : c.d i ≠ c.d i0 := by
              cases c <;> fin_cases i <;> fin_cases i0 <;> simp_all [Case.d]
            by_cases hgt : c.d i0 < c.d i
            · set l := c.d i - c.d i0
              have hl1 : 1 ≤ l := by omega
              have hl_le : l ≤ 2 * c.ms := by cases c <;> fin_cases i <;> fin_cases i0 <;> dsimp [l, Case.d, Case.ms] <;> omega
              have hdiff : Int.fract ((c.d i : ℝ) * t) - α' =
                  (l : ℝ) * t - ((⌊(c.d i : ℝ) * t⌋ - ⌊(c.d i0 : ℝ) * t⌋ : ℤ) : ℝ) := by
                simp only [α', Int.fract, l, Nat.cast_sub (le_of_lt hgt)]; push_cast; ring
              rw [hdiff]
              exact abs_mul_fract_sub_int_gt_inv_p hp.two_le ht0 ht1 hl1
                (fun h hh => hfarey l h hl1 hl_le hh) _
            · have hlt : c.d i < c.d i0 := by omega
              set l := c.d i0 - c.d i
              have hl1 : 1 ≤ l := by omega
              have hl_le : l ≤ 2 * c.ms := by cases c <;> fin_cases i <;> fin_cases i0 <;> dsimp [l, Case.d, Case.ms] <;> omega
              have hdiff : α' - Int.fract ((c.d i : ℝ) * t) =
                  (l : ℝ) * t - ((⌊(c.d i0 : ℝ) * t⌋ - ⌊(c.d i : ℝ) * t⌋ : ℤ) : ℝ) := by
                simp only [α', Int.fract, l, Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
              rw [abs_sub_comm, hdiff]
              exact abs_mul_fract_sub_int_gt_inv_p hp.two_le ht0 ht1 hl1
                (fun h hh => hfarey l h hl1 hl_le hh) _
          split_ifs with h1 h2
          · exact le_rfl
          · rw [abs_sub_comm, abs_of_pos (by linarith)] at hsep_d; linarith
          · exact zero_le_one
          · exact le_rfl
      have hm_le : ∀ i : Fin c.s,
          (if Int.fract ((c.m i : ℝ) * t + 1 / 2) < α' then (-1 : ℤ) else 0) ≤
          (if Int.fract ((c.m i : ℝ) * t + 1 / 2) < α then (-1 : ℤ) else 0) := by
        intro i
        have hmi_gt : c.d i0 < c.m i := by cases c <;> fin_cases i <;> fin_cases i0 <;> decide
        set l := 2 * (c.m i - c.d i0)
        have hl1 : 1 ≤ l := by omega
        have hl_le : l ≤ 2 * c.ms := by cases c <;> fin_cases i <;> fin_cases i0 <;> dsimp [l, Case.d, Case.m, Case.ms] <;> omega
        have hsep_m : ε < |Int.fract ((c.m i : ℝ) * t + 1 / 2) - α'| := by
          have h2diff : 2 * (Int.fract ((c.m i : ℝ) * t + 1 / 2) - α') =
              (l : ℝ) * t - ((2 * (⌊(c.m i : ℝ) * t + 1 / 2⌋ - ⌊(c.d i0 : ℝ) * t⌋) - 1 : ℤ) : ℝ) := by
            simp only [α', Int.fract, l, Nat.cast_mul, Nat.cast_sub (le_of_lt hmi_gt)]; push_cast; ring
          have hbig := abs_mul_fract_sub_int_gt_inv_p hp.two_le ht0 ht1 hl1
            (fun h hh => hfarey l h hl1 hl_le hh) (2 * (⌊(c.m i : ℝ) * t + 1 / 2⌋ - ⌊(c.d i0 : ℝ) * t⌋) - 1)
          -- Wait: that gives 2 * |diff| > 1/p, we need |diff| > 1/p, so use 4/p directly!
          have h4 : (2 : ℝ) * ε < |(l : ℝ) * t - ((2 * (⌊(c.m i : ℝ) * t + 1 / 2⌋ - ⌊(c.d i0 : ℝ) * t⌋) - 1 : ℤ) : ℝ)| := by
            set kZ : ℤ := 2 * (⌊(c.m i : ℝ) * t + 1 / 2⌋ - ⌊(c.d i0 : ℝ) * t⌋) - 1
            have h2eps_lt1 : 2 * ε < 1 := by
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp.two_le; exact_mod_cast (show 3 ≤ p by omega)
              dsimp [ε]; rw [show 2 * (p : ℝ)⁻¹ = 2 / (p : ℝ) by ring, div_lt_one hp_pos]; linarith
            by_cases hk0 : kZ < 0
            · have : (kZ : ℝ) ≤ -1 := by exact_mod_cast (show kZ ≤ -1 by omega)
              have : 0 ≤ (l : ℝ) * t := by positivity
              rw [abs_of_nonneg (by linarith)]; linarith
            · by_cases hkl : (l : ℤ) < kZ
              · have : (l : ℝ) + 1 ≤ (kZ : ℝ) := by exact_mod_cast (show (l : ℤ) + 1 ≤ kZ by omega)
                have : (l : ℝ) * t < (l : ℝ) := by
                  have : (0 : ℝ) < (l : ℝ) := by positivity
                  nlinarith
                rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
              · push Not at hk0 hkl
                set h : ℕ := kZ.toNat
                have hh_eq : (h : ℤ) = kZ := Int.toNat_of_nonneg hk0
                have hh_le : h ≤ l := by omega
                have hf := hfarey l h hl1 hl_le hh_le
                have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
                have hrew : |(l : ℝ) * t - (kZ : ℝ)| = (l : ℝ) * |t - (h : ℝ) / (l : ℝ)| := by
                  have hkR : (kZ : ℝ) = (h : ℝ) := by exact_mod_cast hh_eq.symm
                  calc |(l : ℝ) * t - (kZ : ℝ)| = |(l : ℝ) * (t - (h : ℝ) / (l : ℝ))| := by
                        rw [hkR]; congr 1; field_simp [hl_pos.ne']
                    _ = (l : ℝ) * |t - (h : ℝ) / (l : ℝ)| := by rw [abs_mul, abs_of_pos hl_pos]
                rw [hrew]
                have hl1R : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
                have h2lt4 : 2 * ε < (4 : ℝ) / (p : ℝ) := by
                  dsimp [ε]; rw [show 2 * (p : ℝ)⁻¹ = 2 / (p : ℝ) by ring]
                  exact div_lt_div_of_pos_right (by norm_num) hp_pos
                exact lt_of_lt_of_le (lt_trans h2lt4 hf) (le_mul_of_one_le_left (abs_nonneg _) hl1R)
          rw [← h2diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h4
          linarith
        split_ifs with h1 h2
        · exact le_rfl
        · omega
        · rw [abs_of_nonneg (by linarith)] at hsep_m; linarith
        · exact le_rfl
      have hsum_d := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin c.s))) fun i _ => hd_le i
      have hsum_m := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin c.s))) fun i _ => hm_le i
      linarith
    · push Not at hex
      refine le_trans ((mu_tab_val_sound_aux c).1 t α ht0 ht1 hα0 hα1) ?_
      rw [Phi_val_eq_fract_sum c hα0 hα1]
      have hd_eq : ∀ i : Fin c.s,
          (if Int.fract ((c.d i : ℝ) * t) < α then (1 : ℤ) else 0) =
          (if Int.fract ((c.d i : ℝ) * t) + ε < α then 1 else 0) := by
        intro i
        split_ifs with h1 h2
        · rfl
        · linarith [hex i h1]
        · linarith
        · rfl
      simp_rw [hd_eq]
      exact le_rfl

/-- Blueprint `V4` (v2, §3, §5 item 1, Table A.1): `μ_s^{tab}` from Table A.1 equals
`min_{0 ≤ α < 1} Φ_s(α, t)` on `[0, 1)`, and all jumps `Δ_i` are strictly positive. -/
theorem V4_mu_table_sound (c : Case) :
    (∀ t α : ℝ, 0 ≤ t → t < 1 → 0 ≤ α → α < 1 →
      (mu_tab_val c t : ℤ) ≤ Phi_val c α t) ∧
    (∀ t : ℝ, 0 ≤ t → t < 1 →
      ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ Phi_val c α t = (mu_tab_val c t : ℤ)) ∧
    (∀ p ∈ mu_jumps c, 0 < p.2) :=
  ⟨(mu_tab_val_sound_aux c).1, (mu_tab_val_sound_aux c).2, by cases c <;> decide⟩

/-- Blueprint `V5` (v2, Proposition 5 first half): For `n ≥ 5`, excluded primes in `V3`
divide positive integers `ℓ n + r'` (`1 ≤ ℓ ≤ 2 m_s`, `|r'| ≤ 4ℓ`), giving `∑ log p = O(log n)`. -/
theorem V5_excluded_primes_log_sum (c : Case) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 5 ≤ n →
      ∑ p ∈ ((Finset.range (c.B * n + 1)).filter Nat.Prime).filter (fun p : ℕ =>
        Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2 < (p : ℝ) ∧
        ∃ l h : ℕ, 1 ≤ l ∧ l ≤ 2 * c.ms ∧ h ≤ l ∧
          |Int.fract ((n : ℝ) / (p : ℝ)) - (h : ℝ) / (l : ℝ)| ≤ (4 : ℝ) / (p : ℝ)),
        Real.log (p : ℝ) ≤ C * Real.log (n : ℝ) := by
  set L : ℕ := 2 * c.ms
  have hL_pos : 0 < L := by cases c <;> decide
  refine ⟨(L * (8 * L + 1) : ℝ) * (2 * (L : ℝ) + 1) + 1, by positivity, ?_⟩
  intro n hn
  set S := ((Finset.range (c.B * n + 1)).filter Nat.Prime).filter (fun p : ℕ =>
    Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2 < (p : ℝ) ∧
    ∃ l h : ℕ, 1 ≤ l ∧ l ≤ 2 * c.ms ∧ h ≤ l ∧
      |Int.fract ((n : ℝ) / (p : ℝ)) - (h : ℝ) / (l : ℝ)| ≤ (4 : ℝ) / (p : ℝ))
  set P : ℕ := ∏ l ∈ Finset.Icc 1 L, ∏ s ∈ Finset.range (8 * l + 1), (l * n + s - 4 * l)
  have hfac_pos : ∀ l ∈ Finset.Icc 1 L, ∀ s ∈ Finset.range (8 * l + 1), 0 < l * n + s - 4 * l := by
    intro l hl s _
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have : 5 * l ≤ l * n := by nlinarith
    omega
  have hP_pos : 0 < P := Finset.prod_pos fun l hl => Finset.prod_pos fun s hs => hfac_pos l hl s hs
  have hp_dvd_P : ∀ p ∈ S, p ∣ P := by
    intro p hpS
    have hp_mem := Finset.mem_filter.mp hpS
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp_mem.1).2
    obtain ⟨_, l, h, hl1, hlL, hhl, habs⟩ := hp_mem.2
    set q : ℕ := n / p
    set r : ℕ := l * q + h
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
    have hfl : ⌊(n : ℝ) / (p : ℝ)⌋ = (q : ℤ) := (nat_div_eq_floor_real n p).symm
    have hfr : Int.fract ((n : ℝ) / (p : ℝ)) = (n : ℝ) / (p : ℝ) - (q : ℝ) := by
      rw [Int.fract, hfl]; push_cast; rfl
    have hmul : |(l : ℝ) * (n : ℝ) - (r : ℝ) * (p : ℝ)| ≤ 4 * (l : ℝ) := by
      have heq : (l : ℝ) * (n : ℝ) - (r : ℝ) * (p : ℝ) =
          ((l : ℝ) * (p : ℝ)) * (Int.fract ((n : ℝ) / (p : ℝ)) - (h : ℝ) / (l : ℝ)) := by
        rw [hfr]; dsimp [r]; push_cast; field_simp [hp_pos.ne', hl_pos.ne']; ring
      rw [heq, abs_mul, abs_of_pos (mul_pos hl_pos hp_pos)]
      calc (l : ℝ) * (p : ℝ) * |Int.fract ((n : ℝ) / (p : ℝ)) - (h : ℝ) / (l : ℝ)|
          ≤ (l : ℝ) * (p : ℝ) * ((4 : ℝ) / (p : ℝ)) := by gcongr
        _ = 4 * (l : ℝ) := by field_simp [hp_pos.ne']
    have hZ : -((4 * l : ℕ) : ℤ) ≤ (r : ℤ) * (p : ℤ) - (l : ℤ) * (n : ℤ) ∧
        (r : ℤ) * (p : ℤ) - (l : ℤ) * (n : ℤ) ≤ ((4 * l : ℕ) : ℤ) := by
      have h1 := abs_le.mp hmul
      constructor
      · have : -((4 * l : ℕ) : ℝ) ≤ (r : ℝ) * (p : ℝ) - (l : ℝ) * (n : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : (r : ℝ) * (p : ℝ) - (l : ℝ) * (n : ℝ) ≤ ((4 * l : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    set s : ℕ := ((r : ℤ) * (p : ℤ) - (l : ℤ) * (n : ℤ) + 4 * (l : ℤ)).toNat
    have hs_eq : (s : ℤ) = (r : ℤ) * (p : ℤ) - (l : ℤ) * (n : ℤ) + 4 * (l : ℤ) := by
      exact Int.toNat_of_nonneg (by push_cast at hZ; linarith)
    have hs_lt : s < 8 * l + 1 := by
      have : (s : ℤ) ≤ 8 * (l : ℤ) := by push_cast at hZ; linarith
      omega
    have hfac_eq : l * n + s - 4 * l = r * p := by
      have h5l : 4 * l ≤ l * n + s := by
        have h5l' : 5 * l ≤ l * n := by nlinarith
        omega
      have hZ_eq : ((l * n + s - 4 * l : ℕ) : ℤ) = ((r * p : ℕ) : ℤ) := by
        rw [Nat.cast_sub h5l]; push_cast; linarith
      exact_mod_cast hZ_eq
    have hdvd_inner : p ∣ ∏ s' ∈ Finset.range (8 * l + 1), (l * n + s' - 4 * l) := by
      refine dvd_trans (show p ∣ l * n + s - 4 * l by rw [hfac_eq]; exact dvd_mul_left p r) ?_
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hs_lt)
    exact dvd_trans hdvd_inner (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hl1, hlL⟩))
  have hprod_dvd : (∏ p ∈ S, p) ∣ P :=
    Finset.prod_primes_dvd (s := S) P (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.prime) hp_dvd_P
  have hprod_le : ∏ p ∈ S, p ≤ P := Nat.le_of_dvd hP_pos hprod_dvd
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
  have hlog_le : ∑ p ∈ S, Real.log (p : ℝ) ≤ Real.log (P : ℝ) := by
    have hsum_eq : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod fun p hp => by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos.ne']
    rw [hsum_eq]
    exact Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_le)
  have hlog_P : Real.log (P : ℝ) =
      ∑ l ∈ Finset.Icc 1 L, ∑ s ∈ Finset.range (8 * l + 1), Real.log ((l * n + s - 4 * l : ℕ) : ℝ) := by
    dsimp only [P]
    rw [Nat.cast_prod, Real.log_prod fun l hl => by
      exact_mod_cast (Finset.prod_pos fun s hs => hfac_pos l hl s hs).ne']
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Nat.cast_prod, Real.log_prod fun s hs => by exact_mod_cast (hfac_pos l hl s hs).ne']
  have hlog_n_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2 := (N1_log_rat_enclosure_sound 2 (by norm_num) 6).1
    have hlo : (1 / 2 : ℚ) ≤ (logEnclose 2 6).lo := by decide +kernel
    have hloR : (1 / 2 : ℝ) ≤ ((logEnclose 2 6).lo : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hlo; norm_num at this; exact this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_trans hloR h2
    have hlog4 : (1 : ℝ) ≤ Real.log (4 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    exact le_trans hlog4 (Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ n by omega)))
  have hterm_le : ∀ l ∈ Finset.Icc 1 L, ∀ s ∈ Finset.range (8 * l + 1),
      Real.log ((l * n + s - 4 * l : ℕ) : ℝ) ≤ (2 * (L : ℝ) + 1) * Real.log (n : ℝ) := by
    intro l hl s hs
    have hlL : l ≤ L := (Finset.mem_Icc.mp hl).2
    have hs_le : s ≤ 8 * l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hle_nat : l * n + s - 4 * l ≤ (2 * L) * n := by
      have h1 : l * n + s - 4 * l ≤ l * n + 4 * l := by omega
      have h2 : l * n + 4 * l = l * (n + 4) := by ring
      have h3 : l * (n + 4) ≤ L * (2 * n) := by nlinarith
      linarith
    have hle_R : ((l * n + s - 4 * l : ℕ) : ℝ) ≤ (2 * (L : ℝ)) * (n : ℝ) := by exact_mod_cast hle_nat
    calc Real.log ((l * n + s - 4 * l : ℕ) : ℝ)
        ≤ Real.log ((2 * (L : ℝ)) * (n : ℝ)) :=
          Real.log_le_log (by exact_mod_cast hfac_pos l hl s hs) hle_R
      _ = Real.log (2 * (L : ℝ)) + Real.log (n : ℝ) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ (2 * (L : ℝ)) + Real.log (n : ℝ) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (L : ℝ) by positivity)
          linarith
      _ ≤ (2 * (L : ℝ)) * Real.log (n : ℝ) + Real.log (n : ℝ) := by nlinarith
      _ = (2 * (L : ℝ) + 1) * Real.log (n : ℝ) := by ring
  calc ∑ p ∈ S, Real.log (p : ℝ)
      ≤ Real.log (P : ℝ) := hlog_le
    _ = ∑ l ∈ Finset.Icc 1 L, ∑ s ∈ Finset.range (8 * l + 1), Real.log ((l * n + s - 4 * l : ℕ) : ℝ) := hlog_P
    _ ≤ ∑ l ∈ Finset.Icc 1 L, ∑ _s ∈ Finset.range (8 * l + 1), (2 * (L : ℝ) + 1) * Real.log (n : ℝ) :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun s hs => hterm_le l hl s hs
    _ ≤ ∑ _l ∈ Finset.Icc 1 L, ((8 * L + 1 : ℝ) * ((2 * (L : ℝ) + 1) * Real.log (n : ℝ))) := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hlL : (l : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).2
        have hnn : 0 ≤ (2 * (L : ℝ) + 1) * Real.log (n : ℝ) := by positivity
        have hle8 : ((8 * l + 1 : ℕ) : ℝ) ≤ 8 * (L : ℝ) + 1 := by push_cast; linarith
        exact mul_le_mul_of_nonneg_right hle8 hnn
    _ = (L * (8 * L + 1) : ℝ) * (2 * (L : ℝ) + 1) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    _ ≤ ((L * (8 * L + 1) : ℝ) * (2 * (L : ℝ) + 1) + 1) * Real.log (n : ℝ) := by nlinarith

/-! ### `V6`: Pre-PNT lower bound on `E_arith c n` -/

lemma foldl_snd_le (M : ℕ) :
    ∀ (l : List (ℚ × ℕ)) (acc : ℕ), acc ≤ M → (∀ p ∈ l, p.2 ≤ M) →
      l.foldl (fun _ p => p.2) acc ≤ M := by
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons a t ih =>
    intro acc _ hall
    exact ih a.2 (hall a (by simp)) (fun p hp => hall p (by simp [hp]))

lemma mu_tab_val_le_39 (c : Case) (t : ℝ) : mu_tab_val c t ≤ 39 := by
  unfold mu_tab_val
  refine foldl_snd_le 39 _ 0 (by norm_num) fun p hp => ?_
  have hmem : p ∈ mu_table c := (List.mem_filter.mp hp).1
  have hall : ∀ q ∈ mu_table c, q.2 ≤ 39 := by cases c <;> decide
  exact hall p hmem

lemma abs_h_step_le_42 (c : Case) (x : ℝ) : |h_step c x| ≤ 42 := by
  unfold h_step
  split_ifs with hx
  · have hmu_nn : (0 : ℝ) ≤ (mu_tab_val c (Int.fract x⁻¹) : ℝ) := Nat.cast_nonneg _
    have hmu_le : (mu_tab_val c (Int.fract x⁻¹) : ℝ) ≤ 39 := by exact_mod_cast mu_tab_val_le_39 c _
    have hc_nn : 0 ≤ c_step c x := by
      unfold c_step; split_ifs <;> positivity
    have hc_le : c_step c x ≤ 3 := by
      unfold c_step; split_ifs
      · cases c <;> norm_num [Case.s]
      · cases c <;> norm_num [Case.s]
      · norm_num
    rw [abs_le]; constructor <;> linarith
  · norm_num

lemma multiplicity_prod_prime_pow (S : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) [hp : Fact p.Prime]
    (hS : ∀ q ∈ S, Nat.Prime q) :
    multiplicity p (∏ q ∈ S, q ^ f q) = if p ∈ S then f p else 0 := by
  classical
  rw [multiplicity_prod S (fun q => q ^ f q) p (fun q hq => pow_ne_zero _ (hS q hq).pos.ne')]
  have hterm : ∀ q ∈ S, multiplicity p (q ^ f q) = if q = p then f q else 0 := by
    intro q hq
    split_ifs with hqp
    · subst hqp; exact Nat.multiplicity_prime_pow (f q)
    · have : Fact (Nat.Prime q) := ⟨hS q hq⟩
      exact multiplicity_prime_prime_pow (f q) (Ne.symm hqp)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

lemma multiplicity_D_den_exact (c : Case) (n p : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime p) :
    multiplicity p (D_den c n) =
      (if p = 2 then 2 * c.s * (Nat.log 2 (c.D * n + 1) + 1) else 0) +
      (if p ≤ c.B * n ∧ 3 ≤ p ∧ p * p ≤ 2 * c.D * n then c.s * Nat.log p (2 * c.D * n) else 0) +
      (if p ≤ c.B * n ∧ 2 * c.D * n < p * p ∧ p ≤ c.d1 * n + 1 then c.s else 0) +
      (if p ≤ c.B * n ∧ c.d1 * n + 1 < p then c.s - 1 else 0) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  set primes := (Finset.range (c.B * n + 1)).filter Nat.Prime
  set S1 := primes.filter (fun q => 3 ≤ q ∧ q * q ≤ 2 * c.D * n)
  set S2 := primes.filter (fun q => 2 * c.D * n < q * q ∧ q ≤ c.d1 * n + 1)
  set S3 := primes.filter (fun q => c.d1 * n + 1 < q ∧ q ≤ c.B * n)
  have hP0_ne : 2 ^ (2 * c.s * (Nat.log 2 (c.D * n + 1) + 1)) ≠ 0 := by positivity
  have hP1_ne : (∏ q ∈ S1, q ^ (c.s * Nat.log q (2 * c.D * n))) ≠ 0 :=
    (Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.pos _).ne'
  have hP2_ne : (∏ q ∈ S2, q ^ c.s) ≠ 0 :=
    (Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.pos _).ne'
  have hP3_ne : (∏ q ∈ S3, q ^ (c.s - 1)) ≠ 0 :=
    (Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.pos _).ne'
  change multiplicity p (2 ^ (2 * c.s * (Nat.log 2 (c.D * n + 1) + 1)) *
    (∏ q ∈ S1, q ^ (c.s * Nat.log q (2 * c.D * n))) *
    (∏ q ∈ S2, q ^ c.s) *
    (∏ q ∈ S3, q ^ (c.s - 1))) = _
  rw [Nat.multiplicity_mul (mul_ne_zero (mul_ne_zero hP0_ne hP1_ne) hP2_ne) hP3_ne,
    Nat.multiplicity_mul (mul_ne_zero hP0_ne hP1_ne) hP2_ne,
    Nat.multiplicity_mul hP0_ne hP1_ne]
  have h0 : multiplicity p (2 ^ (2 * c.s * (Nat.log 2 (c.D * n + 1) + 1))) =
      if p = 2 then 2 * c.s * (Nat.log 2 (c.D * n + 1) + 1) else 0 := by
    split_ifs with hp2
    · subst hp2; exact Nat.multiplicity_prime_pow _
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact multiplicity_prime_prime_pow _ hp2
  have h1 : multiplicity p (∏ q ∈ S1, q ^ (c.s * Nat.log q (2 * c.D * n))) =
      if p ≤ c.B * n ∧ 3 ≤ p ∧ p * p ≤ 2 * c.D * n then c.s * Nat.log p (2 * c.D * n) else 0 := by
    rw [multiplicity_prod_prime_pow S1 _ p (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)]
    congr 1; simp only [S1, primes, Finset.mem_filter, Finset.mem_range, eq_iff_iff]
    constructor
    · rintro ⟨⟨hlt, _⟩, h3, hsq⟩; exact ⟨by omega, h3, hsq⟩
    · rintro ⟨hle, h3, hsq⟩; exact ⟨⟨by omega, hp⟩, h3, hsq⟩
  have h2 : multiplicity p (∏ q ∈ S2, q ^ c.s) =
      if p ≤ c.B * n ∧ 2 * c.D * n < p * p ∧ p ≤ c.d1 * n + 1 then c.s else 0 := by
    rw [multiplicity_prod_prime_pow S2 _ p (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)]
    congr 1; simp only [S2, primes, Finset.mem_filter, Finset.mem_range, eq_iff_iff]
    constructor
    · rintro ⟨⟨hlt, _⟩, hsq, hd1⟩; exact ⟨by omega, hsq, hd1⟩
    · rintro ⟨hle, hsq, hd1⟩; exact ⟨⟨by omega, hp⟩, hsq, hd1⟩
  have h3 : multiplicity p (∏ q ∈ S3, q ^ (c.s - 1)) =
      if p ≤ c.B * n ∧ c.d1 * n + 1 < p then c.s - 1 else 0 := by
    rw [multiplicity_prod_prime_pow S3 _ p (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)]
    congr 1; simp only [S3, primes, Finset.mem_filter, Finset.mem_range, eq_iff_iff]
    constructor
    · rintro ⟨⟨hlt, _⟩, hd1, _⟩; exact ⟨by omega, hd1⟩
    · rintro ⟨hle, hd1⟩; exact ⟨⟨by omega, hp⟩, hd1, hle⟩
  rw [h0, h1, h2, h3]

lemma nat_log_mul_log_le {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    (Nat.log p m : ℝ) * Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
  have hpow : (p : ℝ) ^ (Nat.log p m) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self p (by omega : m ≠ 0)
  have hpos : (0 : ℝ) < (p : ℝ) ^ (Nat.log p m) := by positivity
  have hlog := Real.log_le_log hpos hpow
  rwa [Real.log_pow] at hlog

set_option maxHeartbeats 800000 in
/-- Blueprint `V6` (v2, Proposition 5 pre-PNT inequality; Appendix A, eq. (A.4)):
`E_s(n) ≥ -M log 2 + (1/n) ∑_p h_s(p/n) log p - K_s (log n / √n)` for large `n`. -/
theorem V6_E_arith_lower_by_prime_sum (c : Case) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      -(c.M : ℝ) * Real.log 2 +
        (n : ℝ)⁻¹ * ∑ p ∈ (Finset.range (c.B * n + 1)).filter Nat.Prime,
          h_step c ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) -
        K * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤ E_arith c n := by
  obtain ⟨CV5, hCV5_pos, hV5⟩ := V5_excluded_primes_log_sum c
  refine ⟨200 + 2500 + 50 * CV5, by positivity, 5, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_n_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2 := (N1_log_rat_enclosure_sound 2 (by norm_num) 6).1
    have hlo : (1 / 2 : ℚ) ≤ (logEnclose 2 6).lo := by decide +kernel
    have hloR : (1 / 2 : ℝ) ≤ ((logEnclose 2 6).lo : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hlo; norm_num at this; exact this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_trans hloR h2
    have hlog4 : (1 : ℝ) ≤ Real.log (4 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    exact le_trans hlog4 (Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ n by omega)))
  have hB3 := B3_gcd_and_series c n hn1
  have hD_pos : 0 < D_den c n := D_den_pos c n
  have hfac_pos : 0 < Nat.factorial n := Nat.factorial_pos n
  -- Expand n * E_arith c n as prime valuation sum
  have hnE : (n : ℝ) * E_arith c n =
      Real.log (gcdCoeff c n : ℝ) - (c.M : ℝ) * Real.log (Nat.factorial n : ℝ) -
        Real.log (D_den c n : ℝ) := by
    unfold E_arith
    rw [mul_inv_cancel_left₀ hn_pos.ne']
    rw [Real.log_div (by exact_mod_cast hB3.1.ne') (by positivity),
      Real.log_mul (by positivity) (by exact_mod_cast hD_pos.ne'),
      Real.log_pow]
    ring
  set M_max : ℕ := max (gcdCoeff c n) (c.B * n)
  have hB_ge1 : 1 ≤ c.B := by cases c <;> decide
  have hBn_le : c.B * n ≤ M_max := le_max_right _ _
  have hlog_gcd : Real.log (gcdCoeff c n : ℝ) =
      ∑ p ∈ (Finset.range (M_max + 1)).filter Nat.Prime,
        (multiplicity p (gcdCoeff c n) : ℝ) * Real.log (p : ℝ) :=
    log_eq_sum_multiplicity M_max (gcdCoeff c n) hB3.1 (fun p _ hdvd =>
      le_trans (Nat.le_of_dvd hB3.1 hdvd) (le_max_left _ _))
  have hlog_fac : Real.log (Nat.factorial n : ℝ) =
      ∑ p ∈ (Finset.range (M_max + 1)).filter Nat.Prime,
        (multiplicity p (Nat.factorial n) : ℝ) * Real.log (p : ℝ) :=
    log_eq_sum_multiplicity M_max (Nat.factorial n) hfac_pos (fun p hp hdvd =>
      le_trans (hp.dvd_factorial.mp hdvd) (le_trans (by nlinarith) hBn_le))
  have hlog_D : Real.log (D_den c n : ℝ) =
      ∑ p ∈ (Finset.range (M_max + 1)).filter Nat.Prime,
        (multiplicity p (D_den c n) : ℝ) * Real.log (p : ℝ) := by
    refine log_eq_sum_multiplicity M_max (D_den c n) hD_pos fun p hp hdvd => ?_
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hm_pos : 1 ≤ multiplicity p (D_den c n) := one_le_multiplicity_of_dvd hD_pos.ne' hdvd
    have hex := multiplicity_D_den_exact c n p hn1 hp
    by_cases hpB : p ≤ c.B * n
    · exact le_trans hpB hBn_le
    · have hp2 : p ≠ 2 := by
        have : 2 ≤ c.B * n := by cases c <;> dsimp [Case.B] <;> omega
        omega
      simp only [hp2, hpB, false_and, ↓reduceIte, add_zero] at hex
      omega
  set P_B := (Finset.range (c.B * n + 1)).filter Nat.Prime
  -- Drop primes p > c.B * n
  have hnE_ge : ∑ p ∈ P_B,
      (((multiplicity p (gcdCoeff c n) : ℝ) - (c.M : ℝ) * (multiplicity p (Nat.factorial n) : ℝ) -
        (multiplicity p (D_den c n) : ℝ)) * Real.log (p : ℝ)) ≤ (n : ℝ) * E_arith c n := by
    rw [hnE, hlog_gcd, hlog_fac, hlog_D, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hrew : ∀ p : ℕ,
        (multiplicity p (gcdCoeff c n) : ℝ) * Real.log (p : ℝ) -
          (c.M : ℝ) * ((multiplicity p (Nat.factorial n) : ℝ) * Real.log (p : ℝ)) -
          (multiplicity p (D_den c n) : ℝ) * Real.log (p : ℝ) =
        ((multiplicity p (gcdCoeff c n) : ℝ) - (c.M : ℝ) * (multiplicity p (Nat.factorial n) : ℝ) -
          (multiplicity p (D_den c n) : ℝ)) * Real.log (p : ℝ) := fun p => by ring
    simp_rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      simp only [P_B, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p hp hnot
      have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have : Fact (Nat.Prime p) := ⟨hpr⟩
      have hpB : ¬ p ≤ c.B * n := fun hle => hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
      have hp2 : p ≠ 2 := by have : 2 ≤ c.B * n := (by cases c <;> dsimp [Case.B] <;> omega); omega
      have hfac0 : multiplicity p (Nat.factorial n) = 0 :=
        multiplicity_eq_zero_of_not_dvd (fun h => hpB (le_trans (hpr.dvd_factorial.mp h) (by nlinarith)))
      have hD0 : multiplicity p (D_den c n) = 0 := by
        rw [multiplicity_D_den_exact c n p hn1 hpr]
        simp [hp2, hpB]
      rw [hfac0, hD0]
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hgcd_nn : (0 : ℝ) ≤ (multiplicity p (gcdCoeff c n) : ℝ) := Nat.cast_nonneg _
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      exact mul_nonneg hgcd_nn hlog_nn
  -- Now bound the deficit Δ := (-M n log 2 + ∑_{p ∈ P_B} h_step(p/n) log p) - ∑_{p ∈ P_B} (v_p(g) - M v_p(n!) - v_p(D)) log p
  let deficit (p : ℕ) : ℝ :=
    (h_step c ((p : ℝ) / (n : ℝ)) -
      ((multiplicity p (gcdCoeff c n) : ℝ) - (c.M : ℝ) * (multiplicity p (Nat.factorial n) : ℝ) -
        (multiplicity p (D_den c n) : ℝ))) * Real.log (p : ℝ)
  suffices hdef_bound : -(c.M : ℝ) * (n : ℝ) * Real.log 2 + ∑ p ∈ P_B, deficit p ≤
      (200 + 2500 + 50 * CV5) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) by
    have hLHS : -(c.M : ℝ) * Real.log 2 +
        (n : ℝ)⁻¹ * ∑ p ∈ P_B, h_step c ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) -
        (200 + 2500 + 50 * CV5) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) =
        (n : ℝ)⁻¹ * (-(c.M : ℝ) * (n : ℝ) * Real.log 2 +
          ∑ p ∈ P_B, h_step c ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) -
          (200 + 2500 + 50 * CV5) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
      have h1 : (n : ℝ)⁻¹ * (-(c.M : ℝ) * (n : ℝ) * Real.log 2) = -(c.M : ℝ) * Real.log 2 := by
        field_simp [hn_pos.ne']
      have h2 : (n : ℝ)⁻¹ * ((200 + 2500 + 50 * CV5) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) =
          (200 + 2500 + 50 * CV5) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc (n : ℝ)⁻¹ * ((200 + 2500 + 50 * CV5) * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
            = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ * ((200 + 2500 + 50 * CV5) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by rw [hsq]
          _ = (200 + 2500 + 50 * CV5) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by field_simp [hsq_pos.ne']
      rw [mul_sub, mul_add, h1, h2]
    have hsum_split : ∑ p ∈ P_B, deficit p =
        (∑ p ∈ P_B, h_step c ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)) -
        (∑ p ∈ P_B, ((multiplicity p (gcdCoeff c n) : ℝ) - (c.M : ℝ) * (multiplicity p (Nat.factorial n) : ℝ) -
          (multiplicity p (D_den c n) : ℝ)) * Real.log (p : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by dsimp [deficit]; ring
    rw [hLHS]
    have hle : -(c.M : ℝ) * (n : ℝ) * Real.log 2 +
        ∑ p ∈ P_B, h_step c ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) -
        (200 + 2500 + 50 * CV5) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * E_arith c n := by
      linarith [hnE_ge, hdef_bound, hsum_split]
    calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * E_arith c n) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
      _ = E_arith c n := inv_mul_cancel_left₀ hn_pos.ne' _
  -- Partition P_B into {2}, P_small, P_excl, P_good
  have h2_mem : 2 ∈ P_B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_two⟩
    cases c <;> dsimp [Case.B] <;> omega
  set P_odd := P_B.erase 2
  set P_small := P_odd.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2)
  set P_large := P_odd.filter (fun p : ℕ => Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2 < (p : ℝ))
  set isExcl : ℕ → Prop := fun p =>
    ∃ l h : ℕ, 1 ≤ l ∧ l ≤ 2 * c.ms ∧ h ≤ l ∧
      |Int.fract ((n : ℝ) / (p : ℝ)) - (h : ℝ) / (l : ℝ)| ≤ (4 : ℝ) / (p : ℝ)
  set P_excl := P_large.filter isExcl
  set P_good := P_large.filter (fun p => ¬ isExcl p)
  have hsum_part : ∑ p ∈ P_B, deficit p =
      deficit 2 + (∑ p ∈ P_small, deficit p) + (∑ p ∈ P_excl, deficit p) + (∑ p ∈ P_good, deficit p) := by
    rw [← Finset.add_sum_erase P_B deficit h2_mem]
    have h1 : ∑ p ∈ P_odd, deficit p = (∑ p ∈ P_small, deficit p) + (∑ p ∈ P_large, deficit p) := by
      rw [← Finset.sum_filter_add_sum_filter_not P_odd (fun p : ℕ => (p : ℝ) ≤ Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2)]
      congr 2; ext p; simp [P_large]
    have h2 : ∑ p ∈ P_large, deficit p = (∑ p ∈ P_excl, deficit p) + (∑ p ∈ P_good, deficit p) :=
      (Finset.sum_filter_add_sum_filter_not P_large isExcl deficit).symm
    linarith
  -- Bound 1: p = 2
  have hbound_2 : -(c.M : ℝ) * (n : ℝ) * Real.log 2 + deficit 2 ≤ 150 * Real.log (n : ℝ) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv2_gcd : multiplicity 2 (gcdCoeff c n) = 0 := by
      apply multiplicity_eq_zero_of_not_dvd; intro h2; obtain ⟨k, hk⟩ := hB3.2.1; omega
    have hv2_fac : multiplicity 2 (Nat.factorial n) ≤ n := by
      have h := Nat.Prime.sub_one_mul_multiplicity_factorial Nat.prime_two (n := n)
      simp only [Nat.reduceSub, one_mul] at h; omega
    have hv2_D : multiplicity 2 (D_den c n) = 2 * c.s * (Nat.log 2 (c.D * n + 1) + 1) := by
      rw [multiplicity_D_den_exact c n 2 hn1 Nat.prime_two]
      have hD_ge : 8 ≤ 2 * c.D * n := by cases c <;> dsimp [Case.D] <;> omega
      have hd1_ge : 4 ≤ c.d1 * n := by cases c <;> dsimp [Case.d1] <;> omega
      simp only [↓reduceIte, show ¬(3 ≤ 2) by omega, false_and, show ¬(2 * c.D * n < 2 * 2) by omega,
        show ¬(c.d1 * n + 1 < 2) by omega, and_false, add_zero]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hh2 : h_step c ((2 : ℝ) / (n : ℝ)) ≤ 42 := (abs_le.mp (abs_h_step_le_42 c _)).2
    have hcs_le : (2 * c.s : ℝ) ≤ 6 := by cases c <;> norm_num [Case.s]
    have hlog_Dn1 : (Nat.log 2 (c.D * n + 1) : ℝ) * Real.log 2 ≤ Real.log ((c.D * n + 1 : ℕ) : ℝ) :=
      nat_log_mul_log_le le_rfl (by omega)
    have hDn1_le : ((c.D * n + 1 : ℕ) : ℝ) ≤ 15 * (n : ℝ) := by
      have : c.D ≤ 12 := by cases c <;> decide
      have : c.D * n + 1 ≤ 15 * n := by nlinarith
      exact_mod_cast this
    have hlog_15n : Real.log ((c.D * n + 1 : ℕ) : ℝ) ≤ 15 + Real.log (n : ℝ) := by
      calc Real.log ((c.D * n + 1 : ℕ) : ℝ) ≤ Real.log (15 * (n : ℝ)) :=
            Real.log_le_log (by positivity) hDn1_le
        _ = Real.log 15 + Real.log (n : ℝ) := Real.log_mul (by norm_num) hn_pos.ne'
        _ ≤ 15 + Real.log (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15)]
    dsimp only [deficit]
    rw [hv2_gcd, hv2_D]
    have hfac_R : (multiplicity 2 (Nat.factorial n) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hv2_fac
    have hM_nn : (0 : ℝ) ≤ (c.M : ℝ) := Nat.cast_nonneg _
    have h1 : -(c.M : ℝ) * (n : ℝ) * Real.log 2 +
        (h_step c ((2 : ℝ) / (n : ℝ)) - ((0 : ℝ) - (c.M : ℝ) * (multiplicity 2 (Nat.factorial n) : ℝ) -
          ((2 * c.s * (Nat.log 2 (c.D * n + 1) + 1) : ℕ) : ℝ))) * Real.log 2 ≤
        (42 + 6 * ((Nat.log 2 (c.D * n + 1) : ℝ) + 1)) * Real.log 2 := by
      have hterm1 : (c.M : ℝ) * ((multiplicity 2 (Nat.factorial n) : ℝ) - (n : ℝ)) * Real.log 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hM_nn (by linarith)) hlog2_pos.le
      have h2s : ((2 * c.s * (Nat.log 2 (c.D * n + 1) + 1) : ℕ) : ℝ) =
          (2 * (c.s : ℝ)) * ((Nat.log 2 (c.D * n + 1) : ℝ) + 1) := by push_cast; ring
      rw [h2s]
      have hnn : 0 ≤ (Nat.log 2 (c.D * n + 1) : ℝ) + 1 := by positivity
      have h2s_le : (2 * (c.s : ℝ)) * ((Nat.log 2 (c.D * n + 1) : ℝ) + 1) ≤
          6 * ((Nat.log 2 (c.D * n + 1) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hcs_le hnn
      have hsum_le : (h_step c ((2 : ℝ) / (n : ℝ)) +
          (2 * (c.s : ℝ)) * ((Nat.log 2 (c.D * n + 1) : ℝ) + 1)) * Real.log 2 ≤
          (42 + 6 * ((Nat.log 2 (c.D * n + 1) : ℝ) + 1)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hlog2_pos.le
      linarith [hterm1, hsum_le]
    simp only [Nat.cast_zero]
    have h2 : (42 + 6 * ((Nat.log 2 (c.D * n + 1) : ℝ) + 1)) * Real.log 2 =
        48 * Real.log 2 + 6 * ((Nat.log 2 (c.D * n + 1) : ℝ) * Real.log 2) := by ring
    linarith [h1, h2, hlog2_le1, hlog_Dn1, hlog_15n, hlog_n_ge1]
  -- Bound 2: P_small
  have hbound_small : ∑ p ∈ P_small, deficit p ≤ 2500 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have hterm : ∀ p ∈ P_small, deficit p ≤ 300 * Real.log (n : ℝ) := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have hp_odd := Finset.mem_erase.mp hp_mem.1
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp_odd.2).2
      have hne2 : p ≠ 2 := hp_odd.1
      have : Fact (Nat.Prime p) := ⟨hp_prime⟩
      have hV2 := (V2_gcd_valuation_all_primes c p n hn1 hp_prime hne2).2.2
      rw [Nat.padicValNat_def, Nat.padicValNat_def] at hV2
      have hV2R : -((c.s : ℝ) * (Nat.log p (2 * c.ms * n) : ℝ)) ≤
          (multiplicity p (gcdCoeff c n) : ℝ) - (c.M : ℝ) * (multiplicity p (Nat.factorial n) : ℝ) := by
        have hZ' : -(((c.s * Nat.log p (2 * c.ms * n) : ℕ) : ℤ)) ≤
            (multiplicity p (gcdCoeff c n) : ℤ) - (c.M : ℤ) * (multiplicity p (Nat.factorial n) : ℤ) := by
          rw [Nat.cast_mul, ← neg_mul]; exact hV2
        have hR' : -(((c.s * Nat.log p (2 * c.ms * n) : ℕ) : ℝ)) ≤
            (multiplicity p (gcdCoeff c n) : ℝ) - (c.M : ℝ) * (multiplicity p (Nat.factorial n) : ℝ) := by
          exact_mod_cast hZ'
        rw [Nat.cast_mul] at hR'; exact hR'
      have hD_le : multiplicity p (D_den c n) ≤ c.s * (Nat.log p (2 * c.ms * n) + 1) := by
        rw [multiplicity_D_den_exact c n p hn1 hp_prime]
        have hD_le_ms : 2 * c.D * n ≤ 2 * c.ms * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 (by cases c <;> decide : c.D ≤ c.ms))
        have hlog_mono : Nat.log p (2 * c.D * n) ≤ Nat.log p (2 * c.ms * n) := Nat.log_mono_right hD_le_ms
        simp only [hne2, ↓reduceIte, zero_add]
        cases c <;> dsimp [Case.s] at * <;> split_ifs <;> omega
      have hD_R : (multiplicity p (D_den c n) : ℝ) ≤ (c.s : ℝ) * ((Nat.log p (2 * c.ms * n) : ℝ) + 1) := by
        exact_mod_cast hD_le
      have hh_le : h_step c ((p : ℝ) / (n : ℝ)) ≤ 42 := (abs_le.mp (abs_h_step_le_42 c _)).2
      have hlog_p_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hlog_p_le : Real.log (p : ℝ) ≤ Real.log (30 * (n : ℝ)) := by
        refine Real.log_le_log (by exact_mod_cast hp_prime.pos) ?_
        have hpB : p ≤ c.B * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp_odd.2).1)
        have : c.B ≤ 30 := by cases c <;> decide
        have : p ≤ 30 * n := by nlinarith
        exact_mod_cast this
      have hlog_mul : (Nat.log p (2 * c.ms * n) : ℝ) * Real.log (p : ℝ) ≤ Real.log (30 * (n : ℝ)) := by
        have h1 := nat_log_mul_log_le hp_prime.two_le (by cases c <;> dsimp [Case.ms] <;> omega : 1 ≤ 2 * c.ms * n)
        have h2 : ((2 * c.ms * n : ℕ) : ℝ) ≤ 30 * (n : ℝ) := by
          have : 2 * c.ms ≤ 30 := by cases c <;> decide
          have : 2 * c.ms * n ≤ 30 * n := Nat.mul_le_mul_right n this
          exact_mod_cast this
        exact le_trans h1 (Real.log_le_log (by cases c <;> dsimp [Case.ms] <;> positivity) h2)
      have hlog_30n : Real.log (30 * (n : ℝ)) ≤ 5 * Real.log (n : ℝ) := by
        rw [Real.log_mul (by norm_num) hn_pos.ne']
        have h30 : Real.log 30 ≤ 4 := by
          have h1 : (30 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
          have h2 : Real.log 30 ≤ 5 * Real.log 2 := by
            have := Real.log_le_log (by norm_num) h1; rwa [Real.log_pow] at this
          have h3 : Real.log 2 ≤ 7 / 10 := by
            have := (N1_log_rat_enclosure_sound 2 (by norm_num) 6).2
            have hq : (logEnclose 2 6).hi ≤ 7 / 10 := by decide +kernel
            have hqR : ((logEnclose 2 6).hi : ℝ) ≤ 7 / 10 := by
              have := (Rat.cast_le (K := ℝ)).mpr hq; norm_num at this; exact this
            exact le_trans this hqR
          linarith
        linarith
      have hcs_le : (c.s : ℝ) ≤ 3 := by cases c <;> norm_num [Case.s]
      have h1 : deficit p ≤ (42 + 2 * (c.s : ℝ) * (Nat.log p (2 * c.ms * n) : ℝ) + (c.s : ℝ)) * Real.log (p : ℝ) := by
        dsimp only [deficit]
        refine mul_le_mul_of_nonneg_right ?_ hlog_p_nn
        linarith
      have h2 : (42 + 2 * (c.s : ℝ) * (Nat.log p (2 * c.ms * n) : ℝ) + (c.s : ℝ)) * Real.log (p : ℝ) =
          (42 + (c.s : ℝ)) * Real.log (p : ℝ) + 2 * (c.s : ℝ) * ((Nat.log p (2 * c.ms * n) : ℝ) * Real.log (p : ℝ)) := by ring
      rw [h2] at h1
      have hA : (42 + (c.s : ℝ)) * Real.log (p : ℝ) ≤ 45 * Real.log (30 * (n : ℝ)) :=
        mul_le_mul (by linarith) hlog_p_le hlog_p_nn (by norm_num)
      have hB : 2 * (c.s : ℝ) * ((Nat.log p (2 * c.ms * n) : ℝ) * Real.log (p : ℝ)) ≤ 6 * Real.log (30 * (n : ℝ)) :=
        mul_le_mul (by linarith) hlog_mul (by positivity) (by norm_num)
      linarith [h1, hA, hB, hlog_30n]
    have hcard : (P_small.card : ℝ) ≤ 8 * Real.sqrt (n : ℝ) := by
      have hsub : P_small ⊆ Finset.range (Nat.floor (Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2) + 1) := by
        intro p hp
        have hle := (Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr hle))
      have hc1 : P_small.card ≤ Nat.floor (Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2) + 1 :=
        le_trans (Finset.card_le_card hsub) (by simp)
      have hc2 : (P_small.card : ℝ) ≤ Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 3 := by
        have h1 : (P_small.card : ℝ) ≤ (Nat.floor (Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2) : ℝ) + 1 := by exact_mod_cast hc1
        have h2 : (Nat.floor (Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2) : ℝ) ≤ Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2 :=
          Nat.floor_le (by positivity)
        linarith
      have hsq30 : Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) ≤ 6 * Real.sqrt (n : ℝ) := by
        rw [show 2 * (c.ms : ℝ) * (n : ℝ) = (2 * (c.ms : ℝ)) * (n : ℝ) by ring, Real.sqrt_mul (by positivity)]
        have hms : 2 * (c.ms : ℝ) ≤ 36 := by cases c <;> norm_num [Case.ms]
        have h6 : Real.sqrt (2 * (c.ms : ℝ)) ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        exact mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
      have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
        linarith
      linarith
    calc ∑ p ∈ P_small, deficit p
        ≤ ∑ _p ∈ P_small, 300 * Real.log (n : ℝ) := Finset.sum_le_sum hterm
      _ = (P_small.card : ℝ) * (300 * Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * Real.sqrt (n : ℝ)) * (300 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn1)))
      _ ≤ 2500 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by nlinarith
  -- Bound 3: P_excl
  have hbound_excl : ∑ p ∈ P_excl, deficit p ≤ 50 * CV5 * Real.log (n : ℝ) := by
    have hterm : ∀ p ∈ P_excl, deficit p ≤ 50 * Real.log (p : ℝ) := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have hp_lg := Finset.mem_filter.mp hp_mem.1
      have hp_odd := Finset.mem_erase.mp hp_lg.1
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp_odd.2).2
      have hne2 : p ≠ 2 := hp_odd.1
      have : Fact (Nat.Prime p) := ⟨hp_prime⟩
      have hp_sq : 2 * c.ms * n < p ^ 2 := by
        have hsq_lt : Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) < (p : ℝ) := by linarith [hp_lg.2]
        have hltR : 2 * (c.ms : ℝ) * (n : ℝ) < (p : ℝ) ^ 2 := by
          have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hsq_lt
          rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
        exact_mod_cast hltR
      have hlog_le1 : Nat.log p (2 * c.ms * n) ≤ 1 := by
        have hpos : 2 * c.ms * n ≠ 0 := by cases c <;> dsimp [Case.ms] <;> positivity
        have : Nat.log p (2 * c.ms * n) < 2 := Nat.log_lt_of_lt_pow hpos hp_sq
        omega
      have hV2 := (V2_gcd_valuation_all_primes c p n hn1 hp_prime hne2).2.2
      rw [Nat.padicValNat_def, Nat.padicValNat_def] at hV2
      have hV2R : -(c.s : ℝ) ≤
          (multiplicity p (gcdCoeff c n) : ℝ) - (c.M : ℝ) * (multiplicity p (Nat.factorial n) : ℝ) := by
        have hZ : -(c.s : ℤ) ≤ (multiplicity p (gcdCoeff c n) : ℤ) - (c.M : ℤ) * (multiplicity p (Nat.factorial n) : ℤ) := by
          have h1 : (Nat.log p (2 * c.ms * n) : ℤ) ≤ 1 := by exact_mod_cast hlog_le1
          have h2 : (0 : ℤ) ≤ (c.s : ℤ) := Nat.cast_nonneg _
          nlinarith
        exact_mod_cast hZ
      have hD_le : multiplicity p (D_den c n) ≤ c.s := by
        rw [multiplicity_D_den_exact c n p hn1 hp_prime]
        have h2D_lt : 2 * c.D * n < p * p := by
          have : c.D ≤ c.ms := by cases c <;> decide
          have : 2 * c.D * n ≤ 2 * c.ms * n := by nlinarith
          nlinarith
        simp only [hne2, ↓reduceIte, zero_add, show ¬(p * p ≤ 2 * c.D * n) by omega, and_false]
        split_ifs <;> omega
      have hD_R : (multiplicity p (D_den c n) : ℝ) ≤ (c.s : ℝ) := by exact_mod_cast hD_le
      have hh_le : h_step c ((p : ℝ) / (n : ℝ)) ≤ 42 := (abs_le.mp (abs_h_step_le_42 c _)).2
      have hcs_le : (c.s : ℝ) ≤ 3 := by cases c <;> norm_num [Case.s]
      have hlog_p_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      dsimp only [deficit]
      exact mul_le_mul_of_nonneg_right (by linarith) hlog_p_nn
    have hsub_V5 : P_excl ⊆ P_B.filter (fun p : ℕ =>
        Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2 < (p : ℝ) ∧ isExcl p) := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_erase.mp h2.1
      exact Finset.mem_filter.mpr ⟨h3.2, h2.2, h1.2⟩
    calc ∑ p ∈ P_excl, deficit p
        ≤ ∑ p ∈ P_excl, 50 * Real.log (p : ℝ) := Finset.sum_le_sum hterm
      _ = 50 * ∑ p ∈ P_excl, Real.log (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 50 * ∑ p ∈ P_B.filter (fun p : ℕ => Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) + 2 < (p : ℝ) ∧ isExcl p),
            Real.log (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_V5 fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le)
      _ ≤ 50 * (CV5 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left (hV5 n hn) (by norm_num)
      _ = 50 * CV5 * Real.log (n : ℝ) := by ring
  -- Bound 4: P_good
  have hbound_good : ∑ p ∈ P_good, deficit p ≤ 20 * Real.log (n : ℝ) := by
    have hterm : ∀ p ∈ P_good, deficit p ≤ if p = c.d1 * n + 1 then Real.log (p : ℝ) else 0 := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have hp_lg := Finset.mem_filter.mp hp_mem.1
      have hp_odd := Finset.mem_erase.mp hp_lg.1
      have hp_B := Finset.mem_filter.mp hp_odd.2
      have hp_prime : Nat.Prime p := hp_B.2
      have hp_le_Bn : p ≤ c.B * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_B.1)
      have hne2 : p ≠ 2 := hp_odd.1
      have : Fact (Nat.Prime p) := ⟨hp_prime⟩
      have hfarey : ∀ l h : ℕ, 1 ≤ l → l ≤ 2 * c.ms → h ≤ l →
          (4 : ℝ) / (p : ℝ) < |Int.fract ((n : ℝ) / (p : ℝ)) - (h : ℝ) / (l : ℝ)| := by
        intro l h hl1 hlL hhl
        by_contra hle
        exact hp_mem.2 ⟨l, h, hl1, hlL, hhl, le_of_not_gt hle⟩
      have hV3 := V3_gcd_valuation_large_primes c p n hn1 hp_prime hne2 hp_lg.2 hfarey
      rw [Nat.padicValNat_def, Nat.padicValNat_def] at hV3
      have hV3R : (mu_tab_val c (Int.fract ((n : ℝ) / (p : ℝ))) : ℝ) ≤
          (multiplicity p (gcdCoeff c n) : ℝ) - (c.M : ℝ) * (multiplicity p (Nat.factorial n) : ℝ) := by
        exact_mod_cast hV3
      have hpn_pos : 0 < (p : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast hp_prime.pos) hn_pos
      have hh_eq : h_step c ((p : ℝ) / (n : ℝ)) =
          (mu_tab_val c (Int.fract ((n : ℝ) / (p : ℝ))) : ℝ) - c_step c ((p : ℝ) / (n : ℝ)) := by
        unfold h_step
        rw [if_pos hpn_pos, inv_div]
      have hp_sq : 2 * c.D * n < p * p := by
        have hsq_lt : Real.sqrt (2 * (c.ms : ℝ) * (n : ℝ)) < (p : ℝ) := by linarith [hp_lg.2]
        have hltR : 2 * (c.ms : ℝ) * (n : ℝ) < (p : ℝ) ^ 2 := by
          have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hsq_lt
          rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
        have hms_sq : 2 * c.ms * n < p ^ 2 := by exact_mod_cast hltR
        have : c.D ≤ c.ms := by cases c <;> decide
        have : 2 * c.D * n ≤ 2 * c.ms * n := by nlinarith
        nlinarith
      have hD_ex := multiplicity_D_den_exact c n p hn1 hp_prime
      simp only [hne2, ↓reduceIte, zero_add, show ¬(p * p ≤ 2 * c.D * n) by omega, and_false,
        hp_le_Bn, true_and, hp_sq] at hD_ex
      have hlog_p_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hdiff_c : (multiplicity p (D_den c n) : ℝ) - c_step c ((p : ℝ) / (n : ℝ)) ≤
          if p = c.d1 * n + 1 then 1 else 0 := by
        rw [hD_ex]
        unfold c_step
        by_cases hle1 : p ≤ c.d1 * n
        · have h1 : p ≤ c.d1 * n + 1 := by omega
          have h2 : ¬(c.d1 * n + 1 < p) := by omega
          have h3 : p ≠ c.d1 * n + 1 := by omega
          have h4 : (p : ℝ) / (n : ℝ) ≤ (c.d1 : ℝ) := (div_le_iff₀ hn_pos).mpr (by exact_mod_cast hle1)
          simp [h1, h2, h3, hpn_pos, h4]
        · by_cases heq1 : p = c.d1 * n + 1
          · have h1 : p ≤ c.d1 * n + 1 := by omega
            have h2 : ¬(c.d1 * n + 1 < p) := by omega
            have hgt : (c.d1 : ℝ) < (p : ℝ) / (n : ℝ) := by
              rw [lt_div_iff₀ hn_pos]; exact_mod_cast (show c.d1 * n < p by omega)
            have hleB : (p : ℝ) / (n : ℝ) ≤ (c.B : ℝ) := (div_le_iff₀ hn_pos).mpr (by exact_mod_cast hp_le_Bn)
            have hcs1 : 1 ≤ c.s := by cases c <;> decide
            simp only [h1, h2, ↓reduceIte, add_zero, hpn_pos, not_le.mpr hgt, and_false, hgt, hleB, and_self]
            rw [if_pos heq1, Nat.cast_sub hcs1]; push_cast; linarith
          · have h1 : ¬(p ≤ c.d1 * n + 1) := by omega
            have h2 : c.d1 * n + 1 < p := by omega
            have hgt : (c.d1 : ℝ) < (p : ℝ) / (n : ℝ) := by
              rw [lt_div_iff₀ hn_pos]; exact_mod_cast (show c.d1 * n < p by omega)
            have hleB : (p : ℝ) / (n : ℝ) ≤ (c.B : ℝ) := (div_le_iff₀ hn_pos).mpr (by exact_mod_cast hp_le_Bn)
            simp [h1, h2, heq1, hpn_pos, not_le.mpr hgt, hgt, hleB]
      dsimp only [deficit]
      rw [hh_eq]
      have hmul : ((mu_tab_val c (Int.fract ((n : ℝ) / (p : ℝ))) : ℝ) - c_step c ((p : ℝ) / (n : ℝ)) -
          ((multiplicity p (gcdCoeff c n) : ℝ) - (c.M : ℝ) * (multiplicity p (Nat.factorial n) : ℝ) -
            (multiplicity p (D_den c n) : ℝ))) * Real.log (p : ℝ) ≤
          (if p = c.d1 * n + 1 then (1 : ℝ) else 0) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_p_nn
      simpa using hmul
    calc ∑ p ∈ P_good, deficit p
        ≤ ∑ p ∈ P_good, (if p = c.d1 * n + 1 then Real.log (p : ℝ) else 0) := Finset.sum_le_sum hterm
      _ ≤ Real.log ((c.d1 * n + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ c.d1 * n + 1 by omega))
      _ ≤ 20 * Real.log (n : ℝ) := by
          have hle : ((c.d1 * n + 1 : ℕ) : ℝ) ≤ 15 * (n : ℝ) := by
            have : c.d1 ≤ 11 := by cases c <;> decide
            have : c.d1 * n + 1 ≤ 15 * n := by nlinarith
            exact_mod_cast this
          calc Real.log ((c.d1 * n + 1 : ℕ) : ℝ) ≤ Real.log (15 * (n : ℝ)) :=
                Real.log_le_log (by positivity) hle
            _ = Real.log 15 + Real.log (n : ℝ) := Real.log_mul (by norm_num) hn_pos.ne'
            _ ≤ 15 + Real.log (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15)]
            _ ≤ 20 * Real.log (n : ℝ) := by nlinarith
  -- Combine all 4 bounds using 1 ≤ √n
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
  rw [hsum_part]
  have hcomb : -(c.M : ℝ) * (n : ℝ) * Real.log 2 + deficit 2 +
      (∑ p ∈ P_small, deficit p) + (∑ p ∈ P_excl, deficit p) + (∑ p ∈ P_good, deficit p) ≤
      (200 + 50 * CV5) * Real.log (n : ℝ) + 2500 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    linarith [hbound_2, hbound_small, hbound_excl, hbound_good]
  have hnn : 0 ≤ (200 + 50 * CV5) * Real.log (n : ℝ) := by positivity
  nlinarith

/-! ### `V7`: Properties and exact integral of `h_step` -/

lemma foldl_snd_eq_head_of_all_gt {a : ℚ} {v : ℕ} {t : ℝ} :
    ∀ (rest : List (ℚ × ℕ)), (∀ p ∈ rest, t < (p.1 : ℝ)) →
      (((a, v) :: rest).filter (fun p => (p.1 : ℝ) ≤ t)).foldl (fun _ p => p.2) 0 =
        if (a : ℝ) ≤ t then v else 0 := by
  intro rest hgt
  have hfilt : rest.filter (fun p => (p.1 : ℝ) ≤ t) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp; simp only [decide_eq_true_eq, not_le]; exact hgt p hp
  simp only [List.filter_cons, hfilt]
  by_cases h : (a : ℝ) ≤ t <;> simp [h]

lemma foldl_snd_cons_of_nonempty (x : ℚ × ℕ) (l : List (ℚ × ℕ)) (h : l ≠ []) (acc : ℕ) :
    (x :: l).foldl (fun _ p => p.2) acc = l.foldl (fun _ p => p.2) 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons y ys => simp [List.foldl]

lemma mu_tab_foldl_eq_jumps :
    ∀ (rest : List (ℚ × ℕ)) (a : ℚ) (v : ℕ) (t : ℝ),
      ((a, v) :: rest).Pairwise (fun x y => x.1 < y.1) →
      ((a, v) :: rest).Pairwise (fun x y => x.2 ≤ y.2) →
      (a : ℝ) ≤ t →
      (((((a, v) :: rest).filter (fun p => (p.1 : ℝ) ≤ t)).foldl (fun _ p => p.2) 0 : ℕ) : ℝ) =
        (v : ℝ) +
          ((((a, v) :: rest).zip rest).map (fun ((_, v0), (b, v1)) =>
            if (b : ℝ) ≤ t then ((v1 - v0 : ℕ) : ℝ) else 0)).sum := by
  intro rest
  induction rest with
  | nil =>
    intro a v t _ _ hat
    simp [hat]
  | cons bw rest' ih =>
    rcases bw with ⟨b, w⟩
    intro a v t hlt hle hat
    rw [List.pairwise_cons] at hlt hle
    have hvw : v ≤ w := hle.1 (b, w) (by simp)
    by_cases hbt : (b : ℝ) ≤ t
    · have hih := ih b w t hlt.2 hle.2 hbt
      have hne : ((b, w) :: rest').filter (fun p => (p.1 : ℝ) ≤ t) ≠ [] := by
        simp [hbt]
      have hLHS : (((a, v) :: (b, w) :: rest').filter (fun p => (p.1 : ℝ) ≤ t)).foldl (fun _ p => p.2) 0 =
          (((b, w) :: rest').filter (fun p => (p.1 : ℝ) ≤ t)).foldl (fun _ p => p.2) 0 := by
        rw [List.filter_cons_of_pos (by simp [hat])]
        exact foldl_snd_cons_of_nonempty (a, v) _ hne 0
      rw [hLHS, hih]
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, if_pos hbt, Nat.cast_sub hvw]
      ring
    · have hgt_all : ∀ p ∈ (b, w) :: rest', t < (p.1 : ℝ) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact lt_of_not_ge hbt
        · have hbp : b < p.1 := (List.pairwise_cons.mp hlt.2).1 p hp'
          have : (b : ℝ) < (p.1 : ℝ) := by exact_mod_cast hbp
          linarith [lt_of_not_ge hbt]
      have hLHS := foldl_snd_eq_head_of_all_gt (a := a) (v := v) ((b, w) :: rest') hgt_all
      rw [hLHS, if_pos hat]
      have hRHS_zero : ((((a, v) :: (b, w) :: rest').zip ((b, w) :: rest')).map
          (fun ((_, v0), (b', v1)) => if (b' : ℝ) ≤ t then ((v1 - v0 : ℕ) : ℝ) else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro r hr
        rcases List.mem_map.mp hr with ⟨⟨⟨_, v0⟩, ⟨b', v1⟩⟩, hmem, rfl⟩
        have hmem_r : (b', v1) ∈ (b, w) :: rest' := (List.of_mem_zip hmem).2
        have hlt_t := hgt_all (b', v1) hmem_r
        simp [not_le.mpr hlt_t]
      rw [hRHS_zero, add_zero]

lemma mu_tab_val_eq_jumps_sum (c : Case) {t : ℝ} (ht0 : 0 ≤ t) :
    (mu_tab_val c t : ℝ) =
      ((mu_jumps c).map (fun p => if (p.1 : ℝ) ≤ t then (p.2 : ℝ) else 0)).sum := by
  have hpair_lt : (mu_table c).Pairwise (fun x y => x.1 < y.1) := by cases c <;> decide +kernel
  have hpair_le : (mu_table c).Pairwise (fun x y => x.2 ≤ y.2) := by cases c <;> decide +kernel
  cases c
  · have h := mu_tab_foldl_eq_jumps ((mu_table .s2).drop 1) 0 0 t hpair_lt hpair_le (by simpa using ht0)
    simpa [mu_tab_val, mu_jumps, mu_table] using h
  · have h := mu_tab_foldl_eq_jumps ((mu_table .s3).drop 1) 0 0 t hpair_lt hpair_le (by simpa using ht0)
    simpa [mu_tab_val, mu_jumps, mu_table] using h

noncomputable def indFrac (b : ℝ) (x : ℝ) : ℝ :=
  if 0 < x ∧ b ≤ Int.fract x⁻¹ then 1 else 0

lemma indFrac_intervalIntegrable_step (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (B : ℝ) (hB : b⁻¹ ≤ B) :
    (∀ k : ℕ, 1 ≤ k →
      IntervalIntegrable (indFrac b) MeasureTheory.volume (((k + 1 : ℕ) : ℝ)⁻¹) ((k : ℝ)⁻¹) ∧
      (∫ x in (((k + 1 : ℕ) : ℝ)⁻¹)..((k : ℝ)⁻¹), indFrac b x) =
        ((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹) ∧
    (IntervalIntegrable (indFrac b) MeasureTheory.volume 1 B ∧
      (∫ x in (1 : ℝ)..B, indFrac b x) = b⁻¹ - 1) := by
  constructor
  · intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkb_pos : (0 : ℝ) < (k : ℝ) + b := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : (((k + 1 : ℕ) : ℝ)⁻¹) < ((k : ℝ) + b)⁻¹ := by
      push_cast; exact inv_strictAnti₀ hkb_pos (by linarith)
    have h2 : ((k : ℝ) + b)⁻¹ < ((k : ℝ)⁻¹) := inv_strictAnti₀ hk_pos (by linarith)
    have hI1 : IntervalIntegrable (indFrac b) MeasureTheory.volume (((k + 1 : ℕ) : ℝ)⁻¹) ((k : ℝ) + b)⁻¹ ∧
        (∫ x in (((k + 1 : ℕ) : ℝ)⁻¹)..(((k : ℝ) + b)⁻¹), indFrac b x) = ((k : ℝ) + b)⁻¹ - (((k + 1 : ℕ) : ℝ)⁻¹) := by
      have hae : ∀ x ∈ Set.Ioc (((k + 1 : ℕ) : ℝ)⁻¹) (((k : ℝ) + b)⁻¹), indFrac b x = 1 := by
        intro x hx
        have hx_pos : 0 < x := lt_trans (by positivity) hx.1
        have hinv_lo : (k : ℝ) + b ≤ x⁻¹ := (le_inv_comm₀ hx_pos hkb_pos).mp hx.2
        have hinv_hi : x⁻¹ < (k : ℝ) + 1 := by
          have := (inv_lt_comm₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hx_pos).mp hx.1
          push_cast at this; exact this
        have hfl : ⌊x⁻¹⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hfr : Int.fract x⁻¹ = x⁻¹ - (k : ℝ) := by rw [Int.fract, hfl]; push_cast; rfl
        unfold indFrac; rw [if_pos ⟨hx_pos, by rw [hfr]; linarith⟩]
      have hae_eq : (fun _ : ℝ => (1 : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (((k + 1 : ℕ) : ℝ)⁻¹) (((k : ℝ) + b)⁻¹))] indFrac b := by
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun x hx => (hae x hx).symm
      refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mp intervalIntegrable_const).congr hae_eq), ?_⟩
      have hint : (∫ x in (((k + 1 : ℕ) : ℝ)⁻¹)..(((k : ℝ) + b)⁻¹), indFrac b x) =
          ∫ _ in (((k + 1 : ℕ) : ℝ)⁻¹)..(((k : ℝ) + b)⁻¹), (1 : ℝ) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [Set.uIoc_of_le h1.le] at hx; exact hae x hx)
      rw [hint, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hI2 : IntervalIntegrable (indFrac b) MeasureTheory.volume (((k : ℝ) + b)⁻¹) ((k : ℝ)⁻¹) ∧
        (∫ x in (((k : ℝ) + b)⁻¹)..((k : ℝ)⁻¹), indFrac b x) = 0 := by
      have hae : ∀ x ∈ Set.Ioo (((k : ℝ) + b)⁻¹) ((k : ℝ)⁻¹), indFrac b x = 0 := by
        intro x hx
        have hx_pos : 0 < x := lt_trans (by positivity) hx.1
        have hinv_lo : (k : ℝ) < x⁻¹ := (lt_inv_comm₀ hx_pos hk_pos).mp hx.2
        have hinv_hi : x⁻¹ < (k : ℝ) + b := (inv_lt_comm₀ hkb_pos hx_pos).mp hx.1
        have hfl : ⌊x⁻¹⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hfr : Int.fract x⁻¹ = x⁻¹ - (k : ℝ) := by rw [Int.fract, hfl]; push_cast; rfl
        unfold indFrac; rw [if_neg]; rintro ⟨_, hle⟩; rw [hfr] at hle; linarith
      have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (k : ℝ)⁻¹ := by rw [MeasureTheory.ae_iff]; simp
      have hae_eq : (fun _ : ℝ => (0 : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (((k : ℝ) + b)⁻¹) ((k : ℝ)⁻¹))] indFrac b := by
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hne] with x hx hmem
        exact (hae x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩).symm
      refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h2.le).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le h2.le).mp intervalIntegrable_const).congr hae_eq), ?_⟩
      have hint : (∫ x in (((k : ℝ) + b)⁻¹)..((k : ℝ)⁻¹), indFrac b x) =
          ∫ _ in (((k : ℝ) + b)⁻¹)..((k : ℝ)⁻¹), (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [hne] with x hx hmem
          rw [Set.uIoc_of_le h2.le] at hmem
          exact hae x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩)
      rw [hint, intervalIntegral.integral_zero]
    refine ⟨hI1.1.trans hI2.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1.1 hI2.1, hI1.2, hI2.2, add_zero]
    push_cast; rfl
  · have h1 : (1 : ℝ) < b⁻¹ := (one_lt_inv₀ hb0).mpr hb1
    have hI1 : IntervalIntegrable (indFrac b) MeasureTheory.volume 1 b⁻¹ ∧
        (∫ x in (1 : ℝ)..b⁻¹, indFrac b x) = b⁻¹ - 1 := by
      have hae : ∀ x ∈ Set.Ioc (1 : ℝ) b⁻¹, indFrac b x = 1 := by
        intro x hx
        have hx_pos : 0 < x := by linarith [hx.1]
        have hinv_lo : b ≤ x⁻¹ := (le_inv_comm₀ hx_pos hb0).mp hx.2
        have hinv_hi : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx.1
        have hfr : Int.fract x⁻¹ = x⁻¹ := Int.fract_eq_self.mpr ⟨by positivity, hinv_hi⟩
        unfold indFrac; rw [if_pos ⟨hx_pos, by rw [hfr]; exact hinv_lo⟩]
      have hae_eq : (fun _ : ℝ => (1 : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) b⁻¹)] indFrac b := by
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun x hx => (hae x hx).symm
      refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mp intervalIntegrable_const).congr hae_eq), ?_⟩
      have hint : (∫ x in (1 : ℝ)..b⁻¹, indFrac b x) = ∫ _ in (1 : ℝ)..b⁻¹, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [Set.uIoc_of_le h1.le] at hx; exact hae x hx)
      rw [hint, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hI2 : IntervalIntegrable (indFrac b) MeasureTheory.volume b⁻¹ B ∧
        (∫ x in b⁻¹..B, indFrac b x) = 0 := by
      have hae : ∀ x ∈ Set.Ioc b⁻¹ B, indFrac b x = 0 := by
        intro x hx
        have hx_pos : 0 < x := lt_trans (by positivity) hx.1
        have hinv_lt : x⁻¹ < b := (inv_lt_comm₀ hb0 hx_pos).mp hx.1
        have hfr : Int.fract x⁻¹ = x⁻¹ := Int.fract_eq_self.mpr ⟨by positivity, lt_trans hinv_lt hb1⟩
        unfold indFrac; rw [if_neg]; rintro ⟨_, hle⟩; rw [hfr] at hle; linarith
      have hae_eq : (fun _ : ℝ => (0 : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc b⁻¹ B)] indFrac b := by
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun x hx => (hae x hx).symm
      refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mp intervalIntegrable_const).congr hae_eq), ?_⟩
      have hint : (∫ x in b⁻¹..B, indFrac b x) = ∫ _ in b⁻¹..B, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [Set.uIoc_of_le hB] at hx; exact hae x hx)
      rw [hint, intervalIntegral.integral_zero]
    refine ⟨hI1.1.trans hI2.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1.1 hI2.1, hI1.2, hI2.2, add_zero]

lemma indFrac_integral_eq_tsum (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (B : ℝ) (hB : b⁻¹ ≤ B) :
    IntervalIntegrable (indFrac b) MeasureTheory.volume 0 B ∧
    (∫ x in (0 : ℝ)..B, indFrac b x) = ∑' k : ℕ, (((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (inv_pos.mpr hb0) hB
  obtain ⟨hstep, htop⟩ := indFrac_intervalIntegrable_step b hb0 hb1 B hB
  have hind : ∀ K : ℕ,
      IntervalIntegrable (indFrac b) MeasureTheory.volume (((K + 1 : ℕ) : ℝ)⁻¹) B ∧
      (∫ x in (((K + 1 : ℕ) : ℝ)⁻¹)..B, indFrac b x) =
        ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹) := by
    intro K
    induction K with
    | zero =>
      simpa using htop
    | succ K ih =>
      obtain ⟨hI_step, heq_step⟩ := hstep (K + 1) (by omega)
      refine ⟨hI_step.trans ih.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hI_step ih.1, heq_step, ih.2]
      conv_rhs => rw [show K.succ + 1 = (K + 1) + 1 from rfl, Finset.sum_range_succ]
      rw [add_comm]
  have hint_0B : IntervalIntegrable (indFrac b) MeasureTheory.volume 0 B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB_pos.le]
    have hcover : Set.Ioc (0 : ℝ) B = ⋃ K : ℕ, Set.Ioc (((K + 1 : ℕ) : ℝ)⁻¹) B := by
      ext x; simp only [Set.mem_Ioc, Set.mem_iUnion]
      constructor
      · rintro ⟨hx0, hxB⟩
        obtain ⟨K, hK⟩ := exists_nat_gt x⁻¹
        refine ⟨K, ?_, hxB⟩
        exact (inv_lt_comm₀ (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ)) hx0).mpr (by push_cast; linarith)
      · rintro ⟨K, hlo, hxB⟩
        exact ⟨lt_trans (by positivity) hlo, hxB⟩
    have haesm : MeasureTheory.AEStronglyMeasurable (indFrac b) (MeasureTheory.volume.restrict (Set.Ioc 0 B)) := by
      rw [hcover, aestronglyMeasurable_iUnion_iff]
      intro K
      have hle : (((K + 1 : ℕ) : ℝ)⁻¹) ≤ B := by
        have h1 : (((K + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ K + 1 by omega))
        have h2 : (1 : ℝ) < b⁻¹ := (one_lt_inv₀ hb0).mpr hb1
        linarith
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hind K).1).aestronglyMeasurable
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 B) MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hB_pos.le).mp intervalIntegrable_const
    refine hconst.mono' haesm ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x _ => by
      unfold indFrac; split_ifs <;> simp
  refine ⟨hint_0B, ?_⟩
  -- Pass to limit as K → ∞
  have htend_lhs : Filter.Tendsto (fun K : ℕ => ∫ x in (((K + 1 : ℕ) : ℝ)⁻¹)..B, indFrac b x)
      Filter.atTop (nhds (∫ x in (0 : ℝ)..B, indFrac b x)) := by
    have hinv0 : Filter.Tendsto (fun K : ℕ => (((K + 1 : ℕ) : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop).congr
          (fun K => by push_cast; rfl))
    rw [Metric.tendsto_atTop] at hinv0 ⊢
    intro ε hε
    obtain ⟨K0, hK0⟩ := hinv0 ε hε
    refine ⟨K0, fun K hK => ?_⟩
    have hle : (((K + 1 : ℕ) : ℝ)⁻¹) ≤ B := by
      have h1 : (((K + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ K + 1 by omega))
      have h2 : (1 : ℝ) < b⁻¹ := (one_lt_inv₀ hb0).mpr hb1
      linarith
    have hint_0K : IntervalIntegrable (indFrac b) MeasureTheory.volume 0 (((K + 1 : ℕ) : ℝ)⁻¹) :=
      hint_0B.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨by positivity, hle⟩)))
    have hsplit : (∫ x in (((K + 1 : ℕ) : ℝ)⁻¹)..B, indFrac b x) - (∫ x in (0 : ℝ)..B, indFrac b x) =
        -(∫ x in (0 : ℝ)..(((K + 1 : ℕ) : ℝ)⁻¹), indFrac b x) := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hint_0K (hind K).1]
    rw [Real.dist_eq, hsplit, abs_neg]
    have hnorm : ‖∫ x in (0 : ℝ)..(((K + 1 : ℕ) : ℝ)⁻¹), indFrac b x‖ ≤ 1 * |(((K + 1 : ℕ) : ℝ)⁻¹) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => by unfold indFrac; split_ifs <;> simp)
    have hKpos : (0 : ℝ) < (((K + 1 : ℕ) : ℝ)⁻¹) := by positivity
    rw [Real.norm_eq_abs, one_mul, sub_zero, abs_of_pos hKpos] at hnorm
    have hK_dist := hK0 K hK
    rw [Real.dist_eq, sub_zero, abs_of_pos hKpos] at hK_dist
    linarith
  have htend_rhs : Filter.Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹))
      Filter.atTop (nhds (∑' k : ℕ, (((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹))) :=
    ((digamma_summable hb0 hb1).hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have heq_fn : (fun K : ℕ => ∫ x in (((K + 1 : ℕ) : ℝ)⁻¹)..B, indFrac b x) =
      fun K : ℕ => ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + b)⁻¹ - ((k : ℝ) + 1)⁻¹) :=
    funext fun K => (hind K).2
  rw [heq_fn] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

lemma c_step_integral (c : Case) :
    IntervalIntegrable (c_step c) MeasureTheory.volume 0 (c.B : ℝ) ∧
    (∫ x in (0 : ℝ)..(c.B : ℝ), c_step c x) = (c.dStar : ℝ) := by
  have hd1_pos : (0 : ℝ) < (c.d1 : ℝ) := by cases c <;> norm_num [Case.d1]
  have hd1_lt_B : (c.d1 : ℝ) < (c.B : ℝ) := by cases c <;> norm_num [Case.d1, Case.B]
  have hI1 : IntervalIntegrable (c_step c) MeasureTheory.volume 0 (c.d1 : ℝ) ∧
      (∫ x in (0 : ℝ)..(c.d1 : ℝ), c_step c x) = (c.s : ℝ) * (c.d1 : ℝ) := by
    have hae : ∀ x ∈ Set.Ioc (0 : ℝ) (c.d1 : ℝ), c_step c x = (c.s : ℝ) := fun x hx => by
      unfold c_step; rw [if_pos ⟨hx.1, hx.2⟩]
    have hae_eq : (fun _ : ℝ => (c.s : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (c.d1 : ℝ))] c_step c := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun x hx => (hae x hx).symm
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hd1_pos.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hd1_pos.le).mp intervalIntegrable_const).congr hae_eq), ?_⟩
    have hint : (∫ x in (0 : ℝ)..(c.d1 : ℝ), c_step c x) = ∫ _ in (0 : ℝ)..(c.d1 : ℝ), (c.s : ℝ) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
        rw [Set.uIoc_of_le hd1_pos.le] at hx; exact hae x hx)
    rw [hint, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hI2 : IntervalIntegrable (c_step c) MeasureTheory.volume (c.d1 : ℝ) (c.B : ℝ) ∧
      (∫ x in (c.d1 : ℝ)..(c.B : ℝ), c_step c x) = ((c.s - 1 : ℕ) : ℝ) * ((c.B : ℝ) - (c.d1 : ℝ)) := by
    have hae : ∀ x ∈ Set.Ioc (c.d1 : ℝ) (c.B : ℝ), c_step c x = ((c.s - 1 : ℕ) : ℝ) := fun x hx => by
      unfold c_step; rw [if_neg (by rintro ⟨_, hle⟩; linarith [hx.1]), if_pos ⟨hx.1, hx.2⟩]
    have hae_eq : (fun _ : ℝ => ((c.s - 1 : ℕ) : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (c.d1 : ℝ) (c.B : ℝ))] c_step c := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun x hx => (hae x hx).symm
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hd1_lt_B.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hd1_lt_B.le).mp intervalIntegrable_const).congr hae_eq), ?_⟩
    have hint : (∫ x in (c.d1 : ℝ)..(c.B : ℝ), c_step c x) = ∫ _ in (c.d1 : ℝ)..(c.B : ℝ), ((c.s - 1 : ℕ) : ℝ) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
        rw [Set.uIoc_of_le hd1_lt_B.le] at hx; exact hae x hx)
    rw [hint, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  refine ⟨hI1.1.trans hI2.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1.1 hI2.1, hI1.2, hI2.2]
  cases c <;> norm_num [Case.s, Case.d1, Case.B, Case.dStar]

set_option maxHeartbeats 800000 in
/-- Blueprint `V7` (v2, Proposition 5 second half): `h_s` satisfies the hypotheses of `M3`
and `-M log 2 + ∫_0^{B_s} h_s(x) dx = G_s - d*`. -/
theorem V7_h_step_properties_and_integral (c : Case) :
    (∃ H : ℝ, 0 ≤ H ∧ ∀ x : ℝ, 0 < x → |h_step c x| ≤ H) ∧
    (∀ x : ℝ, (c.B : ℝ) < x → h_step c x = 0) ∧
    (∀ η : ℝ, 0 < η → η < (c.B : ℝ) →
      ∃ pts : List ℝ, pts.Pairwise (· < ·) ∧ pts.head? = some η ∧ pts.getLast? = some (c.B : ℝ) ∧
        ∀ i : ℕ, (hi : i + 1 < pts.length) →
          ∃ v : ℝ, ∀ x : ℝ, pts[i] < x → x < pts[i + 1] → h_step c x = v) ∧
    -(c.M : ℝ) * Real.log 2 + (∫ x in (0 : ℝ)..(c.B : ℝ), h_step c x) =
      G_const c - (c.dStar : ℝ) := by
  refine ⟨⟨42, by norm_num, fun x _ => abs_h_step_le_42 c x⟩, ?_, ?_, ?_⟩
  · -- Part 2: Support (x > c.B → h_step c x = 0)
    intro x hx
    have hB_pos : (0 : ℝ) < (c.B : ℝ) := by cases c <;> norm_num [Case.B]
    have hx_pos : 0 < x := lt_trans hB_pos hx
    have hc0 : c_step c x = 0 := by
      unfold c_step
      have hd1_le : (c.d1 : ℝ) ≤ (c.B : ℝ) := by cases c <;> norm_num [Case.d1, Case.B]
      rw [if_neg (by rintro ⟨_, h⟩; linarith), if_neg (by rintro ⟨_, h⟩; linarith)]
    have hinv_lt : x⁻¹ < ((1 / (c.B : ℚ) : ℚ) : ℝ) := by
      push_cast; rw [one_div]; exact inv_strictAnti₀ hB_pos hx
    have hinv_lt1 : x⁻¹ < 1 := by
      have : ((1 / (c.B : ℚ) : ℚ) : ℝ) < 1 := by cases c <;> norm_num [Case.B]
      linarith
    have hfr : Int.fract x⁻¹ = x⁻¹ := Int.fract_eq_self.mpr ⟨by positivity, hinv_lt1⟩
    have hmu0 : mu_tab_val c (Int.fract x⁻¹) = 0 := by
      rw [hfr]
      have hrat := mu_tab_val_eq_rat_on_Ico c (a := 0) (b := 1 / (c.B : ℚ)) (by positivity) hinv_lt
        (by cases c <;> decide +kernel)
      rw [hrat]; cases c <;> decide +kernel
    unfold h_step
    rw [if_pos hx_pos, hmu0, hc0]; simp
  · -- Part 3: Piecewise constant on [η, B]
    intro η hη hηB
    set Kmax : ℕ := Nat.floor η⁻¹ + 2
    set S_raw : Finset ℝ :=
      {η, (c.B : ℝ), (c.d1 : ℝ)} ∪
      (Finset.range (Kmax + 1)).biUnion (fun k =>
        (mu_table c).toFinset.image (fun p => (((k : ℝ) + (p.1 : ℝ))⁻¹)))
    set S : Finset ℝ := S_raw.filter (fun y => η ≤ y ∧ y ≤ (c.B : ℝ))
    set pts : List ℝ := S.sort (· ≤ ·)
    have hη_mem : η ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), le_rfl, hηB.le⟩
    have hB_mem : (c.B : ℝ) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hηB.le, le_rfl⟩
    have hpair_le : pts.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hnodup : pts.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hpair_lt : pts.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem] at hpair_le ⊢
      intro i j hi hj hij
      refine lt_of_le_of_ne (hpair_le i j hi hj hij) fun heq => ?_
      have := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    have hpts_ne : pts ≠ [] := by
      intro h; have hmem : η ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr hη_mem; rw [h] at hmem; simp at hmem
    have hhead : pts.head? = some η := by
      cases hpt : pts with
      | nil => exact absurd hpt hpts_ne
      | cons a t =>
        simp only [List.head?, Option.some.injEq]
        have ha_pts : a ∈ pts := by rw [hpt]; simp
        have ha_mem : a ∈ S := (Finset.mem_sort (· ≤ ·)).mp ha_pts
        have hη_le_a : η ≤ a := (Finset.mem_filter.mp ha_mem).2.1
        have ha_le_η : a ≤ η := by
          have hmem : η ∈ a :: t := by rw [← hpt]; exact (Finset.mem_sort (· ≤ ·)).mpr hη_mem
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact le_rfl
          · rw [hpt, List.pairwise_cons] at hpair_le; exact hpair_le.1 η ht
        exact le_antisymm ha_le_η hη_le_a
    have hlast : pts.getLast? = some (c.B : ℝ) := by
      rw [List.getLast?_eq_some_getLast hpts_ne, Option.some.injEq]
      have hl_mem : pts.getLast hpts_ne ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hpts_ne)
      have hl_le_B : pts.getLast hpts_ne ≤ (c.B : ℝ) := (Finset.mem_filter.mp hl_mem).2.2
      have hB_le_l : (c.B : ℝ) ≤ pts.getLast hpts_ne := by
        have hmem_B : (c.B : ℝ) ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr hB_mem
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem_B
        rw [List.getLast_eq_getElem]
        by_cases hjeq : j = pts.length - 1
        · subst hjeq; rw [hj_eq]
        · rw [← hj_eq]; exact (List.pairwise_iff_getElem.mp hpair_le) j (pts.length - 1) hj (by omega) (by omega)
      exact le_antisymm hl_le_B hB_le_l
    refine ⟨pts, hpair_lt, hhead, hlast, fun i hi => ?_⟩
    obtain ⟨x0, hx0_eq⟩ : ∃ z : ℝ, z = (pts[i] + pts[i + 1]) / 2 := ⟨_, rfl⟩
    have hlt_i : pts[i] < pts[i + 1] := list_pairwise_lt_get hpair_lt (by omega) hi (by omega)
    have hno_S : ∀ y ∈ S, ¬(pts[i] < y ∧ y < pts[i + 1]) := by
      intro y hy h12
      have h1 : pts[i] < y := h12.1
      have h2 : y < pts[i + 1] := h12.2
      have hy_pts : y ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr hy
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hy_pts
      have hij : i < j := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have : pts[j] = pts[i] := by congr 1
          linarith
        · linarith [list_pairwise_lt_get hpair_lt hj (by omega) hlt]
      have hji : j < i + 1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have : pts[i + 1] = pts[j] := by congr 1
          linarith
        · linarith [list_pairwise_lt_get hpair_lt hi hj hlt]
      omega
    have hpi_mem : pts[i] ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := pts) (by omega))
    have hpi1_mem : pts[i + 1] ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := pts) hi)
    have hpi_ge_η : η ≤ pts[i] := (Finset.mem_filter.mp hpi_mem).2.1
    have hpi1_le_B : pts[i + 1] ≤ (c.B : ℝ) := (Finset.mem_filter.mp hpi1_mem).2.2
    have hx0_lo : pts[i] < x0 := by linarith
    have hx0_hi : x0 < pts[i + 1] := by linarith
    have hx0_pos : 0 < x0 := lt_trans (lt_of_lt_of_le hη hpi_ge_η) hx0_lo
    refine ⟨h_step c x0, fun x hx1 hx2 => ?_⟩
    have hx_pos : 0 < x := lt_trans (lt_of_lt_of_le hη hpi_ge_η) hx1
    have hno_raw : ∀ y ∈ S_raw, ¬(pts[i] < y ∧ y < pts[i + 1]) := fun y hy h12 =>
      hno_S y (Finset.mem_filter.mpr ⟨hy, le_trans hpi_ge_η h12.1.le, le_trans h12.2.le hpi1_le_B⟩) h12
    -- 1. c_step is constant on (pts[i], pts[i+1])
    have hc_eq : c_step c x = c_step c x0 := by
      have hd1_not : ¬(pts[i] < (c.d1 : ℝ) ∧ (c.d1 : ℝ) < pts[i + 1]) :=
        hno_raw (c.d1 : ℝ) (Finset.mem_union_left _ (by simp))
      have hle_B_x : x ≤ (c.B : ℝ) := le_trans hx2.le hpi1_le_B
      have hle_B_x0 : x0 ≤ (c.B : ℝ) := le_trans hx0_hi.le hpi1_le_B
      unfold c_step
      by_cases h1 : (c.d1 : ℝ) ≤ pts[i]
      · simp [hx_pos, hx0_pos, hle_B_x, hle_B_x0, show ¬(x ≤ (c.d1 : ℝ)) by linarith,
          show ¬(x0 ≤ (c.d1 : ℝ)) by linarith, show (c.d1 : ℝ) < x by linarith,
          show (c.d1 : ℝ) < x0 by linarith]
      · have h2 : pts[i + 1] ≤ (c.d1 : ℝ) := by
          by_contra hlt; push Not at hlt; exact hd1_not ⟨lt_of_not_ge h1, hlt⟩
        simp [hx_pos, hx0_pos, show x ≤ (c.d1 : ℝ) by linarith, show x0 ≤ (c.d1 : ℝ) by linarith]
    -- 2. Floor of x⁻¹ equals floor of x0⁻¹
    obtain ⟨k0, hk0_eq⟩ : ∃ k : ℕ, k = Nat.floor x0⁻¹ := ⟨_, rfl⟩
    have hk0_le : k0 ≤ Nat.floor η⁻¹ := by
      rw [hk0_eq]; exact Nat.floor_mono (inv_anti₀ hη (le_trans hpi_ge_η hx0_lo.le))
    have h0_mem_tab : ((0 : ℚ), (0 : ℕ)) ∈ mu_table c := by cases c <;> decide +kernel
    have hk1_mem : (((k0 + 1 : ℕ) : ℝ)⁻¹) ∈ S_raw := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k0 + 1, Finset.mem_range.mpr (by omega), ?_⟩)
      exact Finset.mem_image.mpr ⟨(0, 0), List.mem_toFinset.mpr h0_mem_tab, by simp⟩
    have hfl_x : ⌊x⁻¹⌋ = (k0 : ℤ) := by
      have hx0_inv_lt : x0⁻¹ < (k0 : ℝ) + 1 := by rw [hk0_eq]; exact Nat.lt_floor_add_one x0⁻¹
      have hinv_k1_lt_x0 : (((k0 + 1 : ℕ) : ℝ)⁻¹) < x0 := by
        rw [inv_lt_comm₀ (by positivity) hx0_pos]; push_cast; exact hx0_inv_lt
      have hk1_le_pi : (((k0 + 1 : ℕ) : ℝ)⁻¹) ≤ pts[i] := by
        by_contra hgt; push Not at hgt
        exact hno_raw _ hk1_mem ⟨hgt, lt_trans hinv_k1_lt_x0 hx0_hi⟩
      have hx_inv_lt : x⁻¹ < (k0 : ℝ) + 1 := by
        have hlt : (((k0 + 1 : ℕ) : ℝ)⁻¹) < x := lt_of_le_of_lt hk1_le_pi hx1
        have := (inv_lt_comm₀ (by positivity : (0 : ℝ) < ((k0 + 1 : ℕ) : ℝ)) hx_pos).mp hlt
        push_cast at this; exact this
      have hx_inv_ge : (k0 : ℝ) ≤ x⁻¹ := by
        by_cases hk0_zero : k0 = 0
        · subst hk0_zero; positivity
        · have hk0_pos : (0 : ℝ) < (k0 : ℝ) := by positivity
          have hk0_mem : ((k0 : ℝ)⁻¹) ∈ S_raw := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k0, Finset.mem_range.mpr (by omega), ?_⟩)
            exact Finset.mem_image.mpr ⟨(0, 0), List.mem_toFinset.mpr h0_mem_tab, by simp⟩
          have hx0_le_k0inv : x0 ≤ (k0 : ℝ)⁻¹ :=
            (le_inv_comm₀ hx0_pos hk0_pos).mpr (by rw [hk0_eq]; exact Nat.floor_le (by positivity))
          have hpi1_le_k0inv : pts[i + 1] ≤ (k0 : ℝ)⁻¹ := by
            by_contra hgt; push Not at hgt
            exact hno_raw _ hk0_mem ⟨lt_of_lt_of_le hx0_lo hx0_le_k0inv, hgt⟩
          exact (le_inv_comm₀ hx_pos hk0_pos).mp (le_trans hx2.le hpi1_le_k0inv)
      exact Int.floor_eq_iff.mpr ⟨by push_cast; exact hx_inv_ge, by push_cast; exact hx_inv_lt⟩
    have hfl_x0 : ⌊x0⁻¹⌋ = (k0 : ℤ) := by rw [hk0_eq]; exact (Int.natCast_floor_eq_floor (by positivity)).symm
    -- 3. mu_tab_val is constant on (pts[i], pts[i+1])
    have hmu_eq : mu_tab_val c (Int.fract x⁻¹) = mu_tab_val c (Int.fract x0⁻¹) := by
      unfold mu_tab_val
      congr 1
      refine List.filter_congr fun p hp => ?_
      simp only [decide_eq_decide]
      have hp0 : (0 : ℝ) ≤ (p.1 : ℝ) := by
        have : ∀ q ∈ mu_table c, (0 : ℚ) ≤ q.1 := by cases c <;> decide +kernel
        exact_mod_cast this p hp
      by_cases hzero : (k0 : ℝ) + (p.1 : ℝ) = 0
      · have hp1_0 : (p.1 : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) k0]
        simp [hp1_0, Int.fract_nonneg]
      · have hpos_kp : (0 : ℝ) < (k0 : ℝ) + (p.1 : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
        have hkp_mem : (((k0 : ℝ) + (p.1 : ℝ))⁻¹) ∈ S_raw := by
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k0, Finset.mem_range.mpr (by omega), ?_⟩)
          exact Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩
        have hnot_in := hno_raw _ hkp_mem
        have hiff_x : (p.1 : ℝ) ≤ Int.fract x⁻¹ ↔ x ≤ ((k0 : ℝ) + (p.1 : ℝ))⁻¹ := by
          rw [Int.fract, hfl_x, Int.cast_natCast, le_sub_iff_add_le', ← le_inv_comm₀ hx_pos hpos_kp]
        have hiff_x0 : (p.1 : ℝ) ≤ Int.fract x0⁻¹ ↔ x0 ≤ ((k0 : ℝ) + (p.1 : ℝ))⁻¹ := by
          rw [Int.fract, hfl_x0, Int.cast_natCast, le_sub_iff_add_le', ← le_inv_comm₀ hx0_pos hpos_kp]
        rw [hiff_x, hiff_x0]
        by_cases hle : ((k0 : ℝ) + (p.1 : ℝ))⁻¹ ≤ pts[i]
        · constructor <;> intro h <;> linarith
        · have hge : pts[i + 1] ≤ ((k0 : ℝ) + (p.1 : ℝ))⁻¹ := by
            by_contra hlt; push Not at hlt; exact hnot_in ⟨lt_of_not_ge hle, hlt⟩
          constructor <;> intro _ <;> linarith
    unfold h_step
    rw [if_pos hx_pos, if_pos hx0_pos, hmu_eq, hc_eq]
  · -- Part 4: Integral identity -M log 2 + ∫_0^B h_step c x = G_const c - dStar
    have hB_pos : (0 : ℝ) < (c.B : ℝ) := by cases c <;> norm_num [Case.B]
    have hjumps_ok : ∀ p ∈ mu_jumps c, ((c.B : ℝ)⁻¹ ≤ (p.1 : ℝ) ∧ (0 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1) := by
      intro p hp
      have hQ : (1 / (c.B : ℚ) ≤ p.1 ∧ (0 : ℚ) < p.1 ∧ p.1 < 1) := by
        have hall : ∀ q ∈ mu_jumps c, 1 / (c.B : ℚ) ≤ q.1 ∧ (0 : ℚ) < q.1 ∧ q.1 < 1 := by
          cases c <;> decide +kernel
        exact hall p hp
      refine ⟨?_, by exact_mod_cast hQ.2.1, by exact_mod_cast hQ.2.2⟩
      have : ((1 / (c.B : ℚ) : ℚ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hQ.1
      simpa [one_div] using this
    -- Integral of ∑_{(b, Δ) ∈ l} Δ * indFrac b
    have hlist_int : ∀ l : List (ℚ × ℕ),
        (∀ p ∈ l, ((c.B : ℝ)⁻¹ ≤ (p.1 : ℝ) ∧ (0 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1)) →
        IntervalIntegrable (fun x : ℝ => (l.map (fun p => (p.2 : ℝ) * indFrac (p.1 : ℝ) x)).sum)
          MeasureTheory.volume 0 (c.B : ℝ) ∧
        (∫ x in (0 : ℝ)..(c.B : ℝ), (l.map (fun p => (p.2 : ℝ) * indFrac (p.1 : ℝ) x)).sum) =
          (l.map (fun p => (p.2 : ℝ) * ∑' k : ℕ, (((k : ℝ) + (p.1 : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹))).sum := by
      intro l
      induction l with
      | nil =>
        intro _
        exact ⟨intervalIntegrable_const, by simp⟩
      | cons a t ih =>
        intro hall
        have ha := hall a (by simp)
        have hB_ge : ((a.1 : ℝ)⁻¹) ≤ (c.B : ℝ) := (inv_le_comm₀ hB_pos ha.2.1).mp ha.1
        obtain ⟨hIa, heqa⟩ := indFrac_integral_eq_tsum (a.1 : ℝ) ha.2.1 ha.2.2 (c.B : ℝ) hB_ge
        obtain ⟨hIt, heqt⟩ := ih fun p hp => hall p (by simp [hp])
        refine ⟨(hIa.const_mul (a.2 : ℝ)).add hIt, ?_⟩
        simp only [List.map_cons, List.sum_cons]
        rw [intervalIntegral.integral_add (hIa.const_mul (a.2 : ℝ)) hIt,
          intervalIntegral.integral_const_mul, heqa, heqt]
    obtain ⟨hImu, heqmu⟩ := hlist_int (mu_jumps c) hjumps_ok
    obtain ⟨hIc, heqc⟩ := c_step_integral c
    have hcongr : ∀ x ∈ Set.Ioc (0 : ℝ) (c.B : ℝ),
        h_step c x = ((mu_jumps c).map (fun p => (p.2 : ℝ) * indFrac (p.1 : ℝ) x)).sum - c_step c x := by
      intro x hx
      unfold h_step
      rw [if_pos hx.1, mu_tab_val_eq_jumps_sum c (Int.fract_nonneg x⁻¹)]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      unfold indFrac
      by_cases h : (p.1 : ℝ) ≤ Int.fract x⁻¹ <;> simp [hx.1, h]
    have hint_eq : (∫ x in (0 : ℝ)..(c.B : ℝ), h_step c x) =
        (∫ x in (0 : ℝ)..(c.B : ℝ),
          ((mu_jumps c).map (fun p => (p.2 : ℝ) * indFrac (p.1 : ℝ) x)).sum - c_step c x) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
        rw [Set.uIoc_of_le hB_pos.le] at hx; exact hcongr x hx)
    rw [hint_eq, intervalIntegral.integral_sub hImu hIc, heqmu, heqc]
    unfold G_const
    ring

/-! ### `M4` and `V8-AVG`: Odd logarithmic average liminf and infinitely many good odd `n` -/

lemma harmonic_sum_ge (X : ℕ) (hX : 1 ≤ X) :
    Real.log ((X : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 X, ((n : ℝ))⁻¹ := by
  induction X with
  | zero => omega
  | succ X ih =>
    by_cases h0 : X = 0
    · subst h0; simp only [Nat.cast_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, inv_one]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    · have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) + 1 := by positivity
      have hX2_pos : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ X + 1)]
      have hstep : Real.log (((X + 1 : ℕ) : ℝ) + 1) - Real.log ((X : ℝ) + 1) ≤ (((X + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← Real.log_div hX2_pos.ne' hX_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hX2_pos hX_pos)
        have h2 : (((X + 1 : ℕ) : ℝ) + 1) / ((X : ℝ) + 1) - 1 = (((X + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hX1]

lemma odd_harmonic_avg_tendsto :
    Filter.Tendsto
      (fun X : ℕ => (2 / Real.log (X : ℝ)) * ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹)
      Filter.atTop (nhds 1) := by
  have hlog_atTop : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv_zero : Filter.Tendsto (fun X : ℕ => (10 : ℝ) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  rw [Metric.tendsto_atTop] at hdiv_zero ⊢
  intro ε hε
  obtain ⟨X1, hX1⟩ := hdiv_zero ε hε
  refine ⟨max X1 4, fun X hX => ?_⟩
  have hX_ge_X1 : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX4 : 4 ≤ X := le_trans (le_max_right _ _) hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set m : ℕ := (X + 1) / 2
  have hm2 : 2 ≤ m := by omega
  have hodd_eq : ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹ =
      ∑ k ∈ Finset.range m, ((2 * (k : ℝ) + 1))⁻¹ := by
    symm
    refine Finset.sum_bij (fun k _ => 2 * k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
    · intro k1 _ k2 _ h; omega
    · intro n hn
      obtain ⟨hIcc, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hn
      have := (Finset.mem_Icc.mp hIcc).2
      exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    · intro k _; push_cast; rfl
  -- Compare ∑_{k=0}^{m-1} 1/(2k+1) with (1/2) ∑_{j=1}^m 1/j
  have hhi : ∑ k ∈ Finset.range m, ((2 * (k : ℝ) + 1))⁻¹ ≤
      1 + (1 / 2) * ∑ j ∈ Finset.Icc 1 m, ((j : ℝ))⁻¹ := by
    have hsplit : ∑ k ∈ Finset.range m, ((2 * (k : ℝ) + 1))⁻¹ =
        1 + ∑ k ∈ Finset.Icc 1 (m - 1), ((2 * (k : ℝ) + 1))⁻¹ := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_add, inv_one, add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro _ _ _ _ h; omega
      · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; push_cast; ring_nf
    rw [hsplit]
    gcongr
    calc ∑ k ∈ Finset.Icc 1 (m - 1), ((2 * (k : ℝ) + 1))⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 (m - 1), (1 / 2) * ((k : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          rw [show (1 / 2 : ℝ) * ((k : ℝ))⁻¹ = (2 * (k : ℝ))⁻¹ by field_simp]
          exact inv_anti₀ (by linarith) (by linarith)
      _ = (1 / 2) * ∑ k ∈ Finset.Icc 1 (m - 1), ((k : ℝ))⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ (1 / 2) * ∑ j ∈ Finset.Icc 1 m, ((j : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => by positivity)) (by norm_num)
  have hlo : (1 / 2) * ∑ j ∈ Finset.Icc 1 m, ((j : ℝ))⁻¹ ≤
      ∑ k ∈ Finset.range m, ((2 * (k : ℝ) + 1))⁻¹ := by
    rw [Finset.mul_sum]
    have hbij : ∑ j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) * ((j : ℝ))⁻¹ =
        ∑ k ∈ Finset.range m, (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹ := by
      symm
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro _ _ _ _ h; omega
      · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hbij]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [show (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹ = (2 * ((k + 1 : ℕ) : ℝ))⁻¹ by field_simp]
    exact inv_anti₀ (by linarith) (by push_cast; linarith)
  have hm_lo : (X : ℝ) / 2 ≤ (m : ℝ) := by
    have : X ≤ 2 * m := by omega
    have : (X : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
    linarith
  have hm_hi : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show m ≤ X by omega)
  have hlog_m_lo : Real.log (X : ℝ) - Real.log 2 ≤ Real.log ((m : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog_m_hi : Real.log (m : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by positivity) hm_hi
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs_diff : |(∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹) - (1 / 2) * Real.log (X : ℝ)| ≤ 5 := by
    rw [hodd_eq, abs_le]
    have hH_le := harmonic_sum_le m (by omega)
    have hH_ge := harmonic_sum_ge m (by omega)
    constructor <;> linarith
  have hdist : |(2 / Real.log (X : ℝ)) * (∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹) - 1| ≤
      10 / Real.log (X : ℝ) := by
    have hrew : (2 / Real.log (X : ℝ)) * (∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹) - 1 =
        (2 / Real.log (X : ℝ)) * ((∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹) - (1 / 2) * Real.log (X : ℝ)) := by
      field_simp [hlogX_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (div_pos (by norm_num) hlogX_pos)]
    calc (2 / Real.log (X : ℝ)) * |_| ≤ (2 / Real.log (X : ℝ)) * 5 :=
          mul_le_mul_of_nonneg_left habs_diff (by positivity)
      _ = 10 / Real.log (X : ℝ) := by ring
  have hX1_b := hX1 X hX_ge_X1
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hX1_b
  rw [Real.dist_eq]
  linarith

lemma sum_log_div_n_mul_sqrt_bdd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ C := by
  have hs : Summable (fun n : ℕ => (4 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left 4
  have hterm : ∀ n : ℕ, 1 ≤ n →
      Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 4 * ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)
      rw [Real.log_rpow hn_pos] at h1
      linarith
    have hden : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((5 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, show (1 : ℝ) / 4 + 5 / 4 = 1 + 1 / 2 by norm_num,
        Real.rpow_add hn_pos, Real.rpow_one]
    rw [hden, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hn_pos _))]
    have hinv : ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((5 : ℝ) / 4)) =
        (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hne : (n : ℝ) ^ ((5 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hne]
    calc Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := hlog
      _ = 4 * ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((5 : ℝ) / 4)) := by
          rw [mul_assoc, hinv]
  refine ⟨∑' n : ℕ, (4 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹, tsum_nonneg (fun _ => by positivity), fun X => ?_⟩
  calc ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 X, (4 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ :=
        Finset.sum_le_sum fun n hn => hterm n (Finset.mem_Icc.mp hn).1
    _ ≤ ∑' n : ℕ, (4 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ :=
        hs.sum_le_tsum _ (fun _ _ => by positivity)

/-- Blueprint `M4` (Appendix A, eq. (A.5)): Logarithmic average lower bound for `E_s(n)`
along odd `n`: `liminf_{X → ∞} (2 / log X) ∑_{n ≤ X, n odd} E_s(n) / n ≥ G_s - d*`. -/
theorem M4_odd_E_arith_log_average_liminf (c : Case) :
    ∀ δ : ℝ, 0 < δ → ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      G_const c - (c.dStar : ℝ) - δ ≤
        (2 / Real.log (X : ℝ)) *
          ∑ n ∈ (Finset.Icc 1 X).filter Odd, E_arith c n / (n : ℝ) := by
  obtain ⟨K, hK_pos, N, hV6⟩ := V6_E_arith_lower_by_prime_sum c
  obtain ⟨⟨H, hH0, hbdd⟩, hsupp, hstep, hint_eq⟩ := V7_h_step_properties_and_integral c
  have hB_pos : (0 : ℝ) < (c.B : ℝ) := by cases c <;> norm_num [Case.B]
  have hM3 := M3_odd_logarithmic_average (h_step c) (c.B : ℝ) H hB_pos hH0 hbdd hsupp hstep
  obtain ⟨Cerr, hCerr0, hCerr⟩ := sum_log_div_n_mul_sqrt_bdd
  -- Finite initial discrepancy on n < N
  let rhsTerm (n : ℕ) : ℝ :=
    -(c.M : ℝ) * Real.log 2 / (n : ℝ) +
      ((n : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.range (c.B * n + 1)).filter Nat.Prime,
        h_step c ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) -
      K * (Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)))
  set Cinit : ℝ := ∑ n ∈ (Finset.Icc 1 N).filter Odd, |E_arith c n / (n : ℝ) - rhsTerm n|
  have hCinit0 : 0 ≤ Cinit := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Combined lower-bound sequence tends to G_const c - c.dStar
  let L_seq (X : ℕ) : ℝ :=
    -(c.M : ℝ) * Real.log 2 * ((2 / Real.log (X : ℝ)) * ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹) +
      oddLogAvg (c.B : ℝ) (h_step c) X -
      (2 * (Cinit + K * Cerr)) / Real.log (X : ℝ)
  have htend_L : Filter.Tendsto L_seq Filter.atTop (nhds (G_const c - (c.dStar : ℝ))) := by
    have ht1 : Filter.Tendsto
        (fun X : ℕ => -(c.M : ℝ) * Real.log 2 *
          ((2 / Real.log (X : ℝ)) * ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹))
        Filter.atTop (nhds (-(c.M : ℝ) * Real.log 2)) := by
      simpa using odd_harmonic_avg_tendsto.const_mul (-(c.M : ℝ) * Real.log 2)
    have ht2 : Filter.Tendsto (oddLogAvg (c.B : ℝ) (h_step c)) Filter.atTop
        (nhds (∫ x in (0 : ℝ)..(c.B : ℝ), h_step c x)) := hM3
    have ht3 : Filter.Tendsto (fun X : ℕ => (2 * (Cinit + K * Cerr)) / Real.log (X : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hcomb := (ht1.add ht2).sub ht3
    rw [sub_zero, hint_eq] at hcomb
    exact hcomb
  intro δ hδ
  rw [Metric.tendsto_atTop] at htend_L
  obtain ⟨X1, hX1⟩ := htend_L δ hδ
  refine ⟨max X1 (max 3 N), fun X hX => ?_⟩
  have hX_ge_X1 : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := by omega
  have hXN : N ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  -- Compare actual average with L_seq X
  have hsum_ge : ∑ n ∈ (Finset.Icc 1 X).filter Odd, rhsTerm n - Cinit ≤
      ∑ n ∈ (Finset.Icc 1 X).filter Odd, E_arith c n / (n : ℝ) := by
    have hdiff : ∑ n ∈ (Finset.Icc 1 X).filter Odd, (rhsTerm n - E_arith c n / (n : ℝ)) ≤ Cinit := by
      have hpart := Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 X).filter Odd) (fun n => n ≤ N)
        (fun n => rhsTerm n - E_arith c n / (n : ℝ))
      rw [← hpart]
      have h1 : ∑ n ∈ ((Finset.Icc 1 X).filter Odd).filter (fun n => n ≤ N),
          (rhsTerm n - E_arith c n / (n : ℝ)) ≤ Cinit := by
        calc _ ≤ ∑ n ∈ ((Finset.Icc 1 X).filter Odd).filter (fun n => n ≤ N),
                |E_arith c n / (n : ℝ) - rhsTerm n| :=
              Finset.sum_le_sum fun n _ => by rw [abs_sub_comm]; exact le_abs_self _
          _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter Odd, |E_arith c n / (n : ℝ) - rhsTerm n| :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
                simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
                exact ⟨⟨hn.1.1.1, hn.2⟩, hn.1.2⟩) (fun _ _ _ => abs_nonneg _)
      have h2 : ∑ n ∈ ((Finset.Icc 1 X).filter Odd).filter (fun n => ¬n ≤ N),
          (rhsTerm n - E_arith c n / (n : ℝ)) ≤ 0 := by
        refine Finset.sum_nonpos fun n hn => ?_
        have hgt : N ≤ n := by have := (Finset.mem_filter.mp hn).2; omega
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have h6 := hV6 n hgt
        have hdiv := div_le_div_of_nonneg_right h6 hn_pos.le
        have hrew : (-(c.M : ℝ) * Real.log 2 +
            (n : ℝ)⁻¹ * ∑ p ∈ (Finset.range (c.B * n + 1)).filter Nat.Prime,
              h_step c ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ) -
            K * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) / (n : ℝ) = rhsTerm n := by
          dsimp only [rhsTerm]; field_simp [hn_pos.ne']
        linarith
      linarith
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hrhs_sum : ∑ n ∈ (Finset.Icc 1 X).filter Odd, rhsTerm n =
      -(c.M : ℝ) * Real.log 2 * (∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹) +
      (∑ n ∈ (Finset.Icc 1 X).filter Odd,
        ((n : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.range (Nat.floor ((c.B : ℝ) * (n : ℝ)) + 1)).filter Nat.Prime,
          h_step c ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)) -
      K * (∑ n ∈ (Finset.Icc 1 X).filter Odd, Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
    have hfl : ∀ n : ℕ, Nat.floor ((c.B : ℝ) * (n : ℝ)) = c.B * n := fun n => by
      rw [← Nat.cast_mul, Nat.floor_natCast]
    simp_rw [hfl, rhsTerm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ n ∈ (Finset.Icc 1 X).filter Odd, -(c.M : ℝ) * Real.log 2 / (n : ℝ)) =
        ∑ n ∈ (Finset.Icc 1 X).filter Odd, -(c.M : ℝ) * Real.log 2 * ((n : ℝ))⁻¹ :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [h1]
  have herr_le : ∑ n ∈ (Finset.Icc 1 X).filter Odd, Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ Cerr := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1)) (by positivity)
      _ ≤ Cerr := hCerr X
  have hL_le : L_seq X ≤ (2 / Real.log (X : ℝ)) * ∑ n ∈ (Finset.Icc 1 X).filter Odd, E_arith c n / (n : ℝ) := by
    have h1 : (2 / Real.log (X : ℝ)) * (∑ n ∈ (Finset.Icc 1 X).filter Odd, rhsTerm n - Cinit) ≤
        (2 / Real.log (X : ℝ)) * ∑ n ∈ (Finset.Icc 1 X).filter Odd, E_arith c n / (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    refine le_trans ?_ h1
    rw [hrhs_sum]
    dsimp only [L_seq, oddLogAvg]
    have hcoeff_nn : 0 ≤ 2 / Real.log (X : ℝ) := by positivity
    have hKerr : K * (∑ n ∈ (Finset.Icc 1 X).filter Odd, Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
        K * Cerr := mul_le_mul_of_nonneg_left herr_le hK_pos.le
    have hrew : (2 / Real.log (X : ℝ)) * (-(c.M : ℝ) * Real.log 2 *
          (∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹) +
          (∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.range (Nat.floor ((c.B : ℝ) * (n : ℝ)) + 1)).filter Nat.Prime,
              h_step c ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)) -
          K * (∑ n ∈ (Finset.Icc 1 X).filter Odd, Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) - Cinit) -
        (-(c.M : ℝ) * Real.log 2 * ((2 / Real.log (X : ℝ)) * ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹) +
          (2 / Real.log (X : ℝ)) * (∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.range (Nat.floor ((c.B : ℝ) * (n : ℝ)) + 1)).filter Nat.Prime,
              h_step c ((p : ℝ) / (n : ℝ)) * Real.log (p : ℝ)) -
          2 * (Cinit + K * Cerr) / Real.log (X : ℝ)) =
        (2 / Real.log (X : ℝ)) * (K * Cerr - K * (∑ n ∈ (Finset.Icc 1 X).filter Odd,
          Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)))) := by ring
    have hdiff_nn : 0 ≤ (2 / Real.log (X : ℝ)) * (K * Cerr - K * (∑ n ∈ (Finset.Icc 1 X).filter Odd,
          Real.log (n : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)))) :=
      mul_nonneg hcoeff_nn (by linarith)
    linarith
  have hX1_b := hX1 X hX_ge_X1
  rw [Real.dist_eq, abs_lt] at hX1_b
  linarith

/-- Blueprint `V8-AVG` (v2, Remark 6.1): There exists `ε > 0` such that `E_s(n) > A_s + ε`
holds for arbitrarily large odd `n`. -/
theorem V8_AVG_infinitely_many_good_odd (c : Case) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Odd n ∧ A_const c + ε < E_arith c n := by
  have hgap_pos : 0 < G_const c - (c.dStar : ℝ) - A_const c := (N5_key_inequalities c).1
  set gap : ℝ := G_const c - (c.dStar : ℝ) - A_const c
  set ε : ℝ := gap / 3
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  refine ⟨ε, hε_pos, fun N => ?_⟩
  by_contra hno
  push Not at hno
  -- ∀ n ≥ N, Odd n → E_arith c n ≤ A_const c + ε
  set C_N : ℝ := ∑ n ∈ (Finset.Icc 1 N).filter Odd, |E_arith c n - (A_const c + ε)| / (n : ℝ)
  have hCN0 : 0 ≤ C_N := Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  -- Upper bound sequence tends to A_const c + ε
  let U_seq (X : ℕ) : ℝ :=
    (2 * C_N) / Real.log (X : ℝ) +
      (A_const c + ε) * ((2 / Real.log (X : ℝ)) * ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹)
  have htend_U : Filter.Tendsto U_seq Filter.atTop (nhds (A_const c + ε)) := by
    have ht1 : Filter.Tendsto (fun X : ℕ => (2 * C_N) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have ht2 : Filter.Tendsto
        (fun X : ℕ => (A_const c + ε) *
          ((2 / Real.log (X : ℝ)) * ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹))
        Filter.atTop (nhds (A_const c + ε)) := by
      simpa using odd_harmonic_avg_tendsto.const_mul (A_const c + ε)
    simpa [U_seq] using ht1.add ht2
  rw [Metric.tendsto_atTop] at htend_U
  obtain ⟨X1, hX1⟩ := htend_U (gap / 6) (by linarith)
  obtain ⟨X2, hX2⟩ := M4_odd_E_arith_log_average_liminf c (gap / 3) (by linarith)
  set X : ℕ := max X1 (max X2 (max 3 N))
  have hX_ge1 : X1 ≤ X := by omega
  have hX_ge2 : X2 ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlo := hX2 X hX_ge2
  have hhi_lim := hX1 X hX_ge1
  rw [Real.dist_eq, abs_lt] at hhi_lim
  -- Bound the actual sum from above by U_seq X
  have hsum_le : ∑ n ∈ (Finset.Icc 1 X).filter Odd, E_arith c n / (n : ℝ) ≤
      C_N + (A_const c + ε) * ∑ n ∈ (Finset.Icc 1 X).filter Odd, ((n : ℝ))⁻¹ := by
    have hdiff : ∑ n ∈ (Finset.Icc 1 X).filter Odd, (E_arith c n / (n : ℝ) - (A_const c + ε) * ((n : ℝ))⁻¹) ≤ C_N := by
      have hpart := Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 X).filter Odd) (fun n => n ≤ N)
        (fun n => E_arith c n / (n : ℝ) - (A_const c + ε) * ((n : ℝ))⁻¹)
      rw [← hpart]
      have h1 : ∑ n ∈ ((Finset.Icc 1 X).filter Odd).filter (fun n => n ≤ N),
          (E_arith c n / (n : ℝ) - (A_const c + ε) * ((n : ℝ))⁻¹) ≤ C_N := by
        calc _ ≤ ∑ n ∈ ((Finset.Icc 1 X).filter Odd).filter (fun n => n ≤ N),
                |E_arith c n - (A_const c + ε)| / (n : ℝ) :=
              Finset.sum_le_sum fun n _ => by
                rw [show E_arith c n / (n : ℝ) - (A_const c + ε) * ((n : ℝ))⁻¹ =
                    (E_arith c n - (A_const c + ε)) / (n : ℝ) by ring]
                exact div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
          _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter Odd, |E_arith c n - (A_const c + ε)| / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
                simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
                exact ⟨⟨hn.1.1.1, hn.2⟩, hn.1.2⟩) (fun _ _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      have h2 : ∑ n ∈ ((Finset.Icc 1 X).filter Odd).filter (fun n => ¬n ≤ N),
          (E_arith c n / (n : ℝ) - (A_const c + ε) * ((n : ℝ))⁻¹) ≤ 0 := by
        refine Finset.sum_nonpos fun n hn => ?_
        have hgt : N ≤ n := by have := (Finset.mem_filter.mp hn).2; omega
        have hodd : Odd n := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
        have hle := hno n hgt hodd
        rw [show E_arith c n / (n : ℝ) - (A_const c + ε) * ((n : ℝ))⁻¹ =
            (E_arith c n - (A_const c + ε)) / (n : ℝ) by ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hdiff
    linarith
  have havg_le : (2 / Real.log (X : ℝ)) * ∑ n ∈ (Finset.Icc 1 X).filter Odd, E_arith c n / (n : ℝ) ≤ U_seq X := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlogX_pos.le)
    refine le_trans h1 (le_of_eq ?_)
    dsimp only [U_seq]; ring
  dsimp only [gap, ε] at hlo hhi_lim havg_le ⊢
  linarith

end CatalanIrrationality
