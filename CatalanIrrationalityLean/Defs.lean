import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core definitions for the irrationality of `∑ C_m⁻²` and `∑ C_m⁻³`

Frozen M0 definitions matching `catalan_s2_s3_lean_blueprint.md` and
`catalan_s2_s3_irrationality_20261210_v2.tex` (Remark 6.1 / pure Mathlib path,
no complex analysis, no `LeanCert`, no `native_decide`).
-/

namespace CatalanIrrationality

open scoped BigOperators Nat

/-- The two target exponent cases: `s = 2` (squared) and `s = 3` (cubed). -/
inductive Case
  | s2
  | s3

/-- Exponent `s ∈ {2, 3}`. -/
def Case.s : Case → ℕ
  | .s2 => 2
  | .s3 => 3

/-- Parameter `D` (`4` for `s = 2`, `12` for `s = 3`). -/
def Case.D : Case → ℕ
  | .s2 => 4
  | .s3 => 12

/-- Parameter tuple `(d_1, …, d_s)`. -/
def Case.dList : Case → List ℕ
  | .s2 => [4, 3]
  | .s3 => [11, 10, 9]

/-- Parameter tuple `(m_1, …, m_s)`. -/
def Case.mList : Case → List ℕ
  | .s2 => [5, 6]
  | .s3 => [13, 14, 15]

/-- Indexed parameter `d_i` for `i : Fin c.s`. -/
def Case.d : (c : Case) → Fin c.s → ℕ
  | .s2, ⟨0, _⟩ => 4
  | .s2, ⟨1, _⟩ => 3
  | .s3, ⟨0, _⟩ => 11
  | .s3, ⟨1, _⟩ => 10
  | .s3, ⟨2, _⟩ => 9

/-- Indexed parameter `m_i` for `i : Fin c.s`. -/
def Case.m : (c : Case) → Fin c.s → ℕ
  | .s2, ⟨0, _⟩ => 5
  | .s2, ⟨1, _⟩ => 6
  | .s3, ⟨0, _⟩ => 13
  | .s3, ⟨1, _⟩ => 14
  | .s3, ⟨2, _⟩ => 15

def Case.d1 : Case → ℕ
  | .s2 => 4
  | .s3 => 11

def Case.ds : Case → ℕ
  | .s2 => 3
  | .s3 => 9

def Case.m1 : Case → ℕ
  | .s2 => 5
  | .s3 => 13

def Case.m2 : Case → ℕ
  | .s2 => 6
  | .s3 => 14

def Case.ms : Case → ℕ
  | .s2 => 6
  | .s3 => 15

/-- `M = ∑_i m_i` (`11` for `s = 2`, `42` for `s = 3`). -/
def Case.M : Case → ℕ
  | .s2 => 11
  | .s3 => 42

/-- Upper cutoff `B_s` in `𝒟_n` (`6` for `s = 2`, `12` for `s = 3`). -/
def Case.B : Case → ℕ
  | .s2 => 6
  | .s3 => 12

/-- Denominator constant `d* = s d_1 + (s - 1)(B_s - d_1)` (`10` resp. `35`). -/
def Case.dStar : Case → ℕ
  | .s2 => 10
  | .s3 => 35

/-- Degree `J = d_s n + 1` of the approximant polynomial `Q_n`. -/
def Case.J (c : Case) (n : ℕ) : ℕ := c.ds * n + 1

/-- Weight polynomial `W_s(x)` over `ℚ`: `1 + 4x` (`s = 2`) and `1 + 2x + 4x²` (`s = 3`). -/
def W_rat : Case → ℚ → ℚ
  | .s2, x => 1 + 4 * x
  | .s3, x => 1 + 2 * x + 4 * x ^ 2

/-- Weight polynomial `W_s(x)` as a formal polynomial in `ℚ[X]`. -/
noncomputable def W_poly : Case → Polynomial ℚ
  | .s2 => Polynomial.C 1 + Polynomial.C 4 * Polynomial.X
  | .s3 => Polynomial.C 1 + Polynomial.C 2 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 2

/-- Weight polynomial `W_s(x)` over `ℝ`. -/
def W_real : Case → ℝ → ℝ
  | .s2, x => 1 + 4 * x
  | .s3, x => 1 + 2 * x + 4 * x ^ 2

/-- `b_m = C(2m, m)⁻ˢ` over `ℚ`. -/
def bTerm (c : Case) (m : ℕ) : ℚ :=
  ((Nat.centralBinom m : ℚ) ^ c.s)⁻¹

/-- Target Catalan reciprocal power sum `S_s = ∑_{m≥0} C_m⁻ˢ`. -/
noncomputable def S_sum (c : Case) : ℝ :=
  ∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ c.s

/-- Reduced weighted central binomial sum `ξ_s = ∑_{m≥0} W_s(m) C(2m, m)⁻ˢ`. -/
noncomputable def xi_sum (c : Case) : ℝ :=
  ∑' m : ℕ, W_real c (m : ℝ) * (((Nat.centralBinom m : ℝ) ^ c.s)⁻¹)

/-- Falling factorial `N! / (N - j)!` as a natural number product. -/
def fallingProd (N j : ℕ) : ℕ :=
  ∏ r ∈ Finset.range j, (N - r)

/-- Odd double factorial `(2r - 1)!!`, with `0 ↦ 1`. -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | r + 1 => (2 * r + 1)‼

/-- Raw integer coefficient `q_j` of `Q_n` (v2, eq. (2)). -/
def qCoeff (c : Case) (n j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j * (Nat.choose (c.D * n) j : ℤ) * (2 : ℤ) ^ (c.s * j) *
    (∏ i : Fin c.s, (fallingProd (c.d i * n + 1) j : ℤ)) *
    (∏ i : Fin c.s, (oddDoubleFact (c.m i * n - j) : ℤ))

/-- Greatest common divisor `g_n = gcd_{0 ≤ j ≤ J} |q_j|`. -/
def gcdCoeff (c : Case) (n : ℕ) : ℕ :=
  (Finset.range (c.J n + 1)).gcd (fun j => (qCoeff c n j).natAbs)

/-- Reduced integer coefficient `Q_j = q_j / g_n`. -/
def QCoeff (c : Case) (n j : ℕ) : ℤ :=
  qCoeff c n j / (gcdCoeff c n : ℤ)

/-- `Q_n(4⁻ˢ)` as a rational number. -/
def Q_eval (c : Case) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (c.J n + 1), (QCoeff c n j : ℚ) * ((4 : ℚ) ^ (c.s * j))⁻¹

/-- `P_n(4⁻ˢ)` as a rational number (degree `≤ Dn` truncation of `Q_n F` at `4⁻ˢ`). -/
def P_eval (c : Case) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (c.D * n + 1),
    W_rat c (m : ℚ) * bTerm c m *
      ∑ j ∈ Finset.range (min (c.J n) (c.D * n - m) + 1),
        (QCoeff c n j : ℚ) * ((4 : ℚ) ^ (c.s * j))⁻¹

/-- Coefficient `c_k` of the remainder series `L_n(4⁻ˢ) = ∑_{k > Dn} c_k` (v2, eq. (3)). -/
def cCoeff (c : Case) (n k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (c.J n + 1),
    (QCoeff c n j : ℚ) * ((4 : ℚ) ^ (c.s * j))⁻¹ * W_rat c ((k - j : ℕ) : ℚ) * bTerm c (k - j)

/-- Linear form remainder `L_n(4⁻ˢ) = Q_n(4⁻ˢ) ξ_s - P_n(4⁻ˢ)`. -/
noncomputable def L_val (c : Case) (n : ℕ) : ℝ :=
  (Q_eval c n : ℝ) * xi_sum c - (P_eval c n : ℝ)

/-- Finite-difference polynomial `P_k(X) ∈ ℚ[X]` for Appendix B (eq. (B.1)). -/
noncomputable def diffPoly (c : Case) (n k : ℕ) : Polynomial ℚ :=
  (W_poly c).comp (Polynomial.C (k : ℚ) - Polynomial.X) *
    ∏ i : Fin c.s,
      (Polynomial.C ((Nat.factorial (c.d i * n + 1) : ℚ)) *
        (∏ u ∈ Finset.Icc (c.d i * n + 2) k, (Polynomial.C (u : ℚ) - Polynomial.X)) *
        (∏ u ∈ Finset.Ico k (c.m i * n), (Polynomial.C ((2 * u + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.X)))

/-- Pole order `ν(n, t) = #{i : m_i n ≤ t}` of `G_k` at `z_t = t + 1/2`. -/
def poleOrder (c : Case) (n t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin c.s => c.m i * n ≤ t)).card

/-- Regularized factor `U_k(δ) = δ^ν G_k(t + 1/2 + δ)` evaluated over `ℚ`
with the vanishing denominator factors `2t + 1 - 2z = -2δ` factored out explicitly. -/
def U_reg (c : Case) (n k t : ℕ) (δ : ℚ) : ℚ :=
  let z : ℚ := (t : ℚ) + (1 / 2 : ℚ) + δ
  ((2 : ℚ) ^ (c.s * k))⁻¹ * W_rat c ((k : ℚ) - z) *
    (∏ i : Fin c.s,
      ((Nat.factorial (c.d i * n + 1) : ℚ) *
        (∏ u ∈ Finset.Icc (c.d i * n + 2) k, ((u : ℚ) - z)) *
        (if k ≤ c.m i * n then
          ∏ u ∈ Finset.Ico k (c.m i * n), ((2 * u + 1 : ℚ) - 2 * z)
        else
          (∏ u ∈ (Finset.Ico (c.m i * n) k).erase t, ((2 * u + 1 : ℚ) - 2 * z)⁻¹) *
            (if c.m i * n ≤ t ∧ t < k then (-1 / 2 : ℚ) else 1)))) *
    (∏ j ∈ Finset.range (c.D * n + 1), (z - (j : ℚ))⁻¹)

/-- Algebraic local coefficient `[(δ)^(ν - 1)] U_k(δ)` for `ν ≤ 3`,
giving `R(k, t) = -(Dn)! * Res_{z = t + 1/2} G_k(z)` purely over `ℚ`.
For `ν = 1` this is `-(Dn)! U_k(0)`; for `ν = 2, 3` it is given by the formal
logarithmic derivative expansion of `U_k` at `δ = 0`. -/
def U_logDeriv1 (c : Case) (n k t : ℕ) : ℚ :=
  let z0 : ℚ := (t : ℚ) + (1 / 2 : ℚ)
  let x : ℚ := (k : ℚ) - z0
  let wDeriv : ℚ := match c with
    | .s2 => -4 / (1 + 4 * x)
    | .s3 => -(2 + 8 * x) / (1 + 2 * x + 4 * x ^ 2)
  wDeriv +
    (∑ i : Fin c.s,
      ((∑ u ∈ Finset.Icc (c.d i * n + 2) k, (-1 : ℚ) / ((u : ℚ) - z0)) +
      (if k ≤ c.m i * n then
        ∑ u ∈ Finset.Ico k (c.m i * n), (-2 : ℚ) / ((2 * u + 1 : ℚ) - 2 * z0)
      else
        ∑ u ∈ (Finset.Ico (c.m i * n) k).erase t, (2 : ℚ) / ((2 * u + 1 : ℚ) - 2 * z0)))) -
    ∑ j ∈ Finset.range (c.D * n + 1), (1 : ℚ) / (z0 - (j : ℚ))

/-- Second logarithmic derivative `(U_k'/U_k)'(0)` over `ℚ` for `ν = 3`. -/
def U_logDeriv2 (c : Case) (n k t : ℕ) : ℚ :=
  let z0 : ℚ := (t : ℚ) + (1 / 2 : ℚ)
  let x : ℚ := (k : ℚ) - z0
  let wDeriv2 : ℚ := match c with
    | .s2 => -(16 : ℚ) / (1 + 4 * x) ^ 2
    | .s3 => (8 * (1 + 2 * x + 4 * x ^ 2) - (2 + 8 * x) ^ 2) / (1 + 2 * x + 4 * x ^ 2) ^ 2
  wDeriv2 -
    (∑ i : Fin c.s,
      ((∑ u ∈ Finset.Icc (c.d i * n + 2) k, (1 : ℚ) / ((u : ℚ) - z0) ^ 2) +
      (if k ≤ c.m i * n then
        ∑ u ∈ Finset.Ico k (c.m i * n), (4 : ℚ) / ((2 * u + 1 : ℚ) - 2 * z0) ^ 2
      else
        ∑ u ∈ (Finset.Ico (c.m i * n) k).erase t, (-4 : ℚ) / ((2 * u + 1 : ℚ) - 2 * z0) ^ 2))) +
    ∑ j ∈ Finset.range (c.D * n + 1), (1 : ℚ) / (z0 - (j : ℚ)) ^ 2

/-- Purely algebraic residue term `R(k, t) ∈ ℚ` (v2, eq. (5)), valid for all `ν ∈ {1, 2, 3}`. -/
def R_rat (c : Case) (n k t : ℕ) : ℚ :=
  let u0 := U_reg c n k t 0
  let coeff : ℚ :=
    match poleOrder c n t with
    | 1 => u0
    | 2 => u0 * U_logDeriv1 c n k t
    | 3 => u0 * ((U_logDeriv1 c n k t) ^ 2 + U_logDeriv2 c n k t) / 2
    | _ => 0
  (-1 : ℚ) * (Nat.factorial (c.D * n) : ℚ) * coeff

/-- Denominator clearing integer `𝒟_n` (v2, Lemma 3). -/
def D_den (c : Case) (n : ℕ) : ℕ :=
  let primes := (Finset.range (c.B * n + 1)).filter Nat.Prime
  2 ^ (2 * c.s * (Nat.log 2 (c.D * n + 1) + 1)) *
    (∏ p ∈ primes.filter (fun p => 3 ≤ p ∧ p * p ≤ 2 * c.D * n),
      p ^ (c.s * Nat.log p (2 * c.D * n))) *
    (∏ p ∈ primes.filter (fun p => 2 * c.D * n < p * p ∧ p ≤ c.d1 * n + 1),
      p ^ c.s) *
    (∏ p ∈ primes.filter (fun p => c.d1 * n + 1 < p ∧ p ≤ c.B * n),
      p ^ (c.s - 1))

/-- Binary digit sum `σ(m)` of a natural number `m`. -/
def binDigitSum (m : ℕ) : ℕ :=
  (Nat.digits 2 m).sum

/-- Valuation profile `Φ_s(α, u)` (v2, §3). -/
noncomputable def Phi_val (c : Case) (α u : ℝ) : ℤ :=
  ⌊(c.D : ℝ) * u⌋ - ⌊α⌋ - ⌊(c.D : ℝ) * u - α⌋ +
    (∑ i : Fin c.s, (⌊(c.d i : ℝ) * u⌋ - ⌊(c.d i : ℝ) * u - α⌋)) +
    (∑ i : Fin c.s, (⌊2 * ((c.m i : ℝ) * u - α)⌋ - ⌊(c.m i : ℝ) * u - α⌋))

/-- Shifted summand `φ_k` in Legendre's expansion of `v_p(q_j) - M v_p(n!)` (v2, Lemma 4). -/
noncomputable def phi_shift (c : Case) (p k n j : ℕ) : ℤ :=
  let t : ℝ := Int.fract ((n : ℝ) / (p : ℝ) ^ k)
  let α : ℝ := Int.fract ((j : ℝ) / (p : ℝ) ^ k)
  let ε : ℝ := ((p : ℝ) ^ k)⁻¹
  ⌊(c.D : ℝ) * t⌋ - ⌊α⌋ - ⌊(c.D : ℝ) * t - α⌋ +
    (∑ i : Fin c.s, (⌊(c.d i : ℝ) * t + ε⌋ - ⌊(c.d i : ℝ) * t + ε - α⌋)) +
    (∑ i : Fin c.s, ⌊(c.m i : ℝ) * t - α + 1 / 2⌋)

/-- Table A.1 jump data `(b_i, v_i)` for the step function `μ_s`. -/
def mu_table : Case → List (ℚ × ℕ)
  | .s2 =>
    [(0, 0), (1/6, 1), (1/4, 3), (1/3, 4), (1/2, 6), (2/3, 7), (3/4, 9)]
  | .s3 =>
    [(0, 0), (1/12, 2), (1/11, 3), (1/10, 4), (1/9, 5), (1/8, 6), (1/6, 7),
     (2/11, 8), (1/5, 9), (1/4, 11), (3/11, 12), (3/10, 13), (1/3, 14),
     (4/11, 15), (3/8, 16), (2/5, 17), (4/9, 18), (5/11, 19), (1/2, 22),
     (6/11, 23), (7/12, 25), (5/8, 26), (7/11, 27), (2/3, 28), (7/10, 30),
     (3/4, 32), (7/9, 33), (9/11, 34), (5/6, 36), (8/9, 37), (9/10, 38),
     (10/11, 39)]

/-- Table-defined step function `μ_s^{tab}(t)` on `[0, 1)`. -/
noncomputable def mu_tab_val (c : Case) (t : ℝ) : ℕ :=
  ((mu_table c).filter (fun p => (p.1 : ℝ) ≤ t)).foldl (fun _ p => p.2) 0

/-- Jump list `(b_i, Δ_i)` derived from `mu_table c`. -/
def mu_jumps (c : Case) : List (ℚ × ℕ) :=
  let tab := mu_table c
  (tab.zip (tab.drop 1)).map (fun ((_, v0), (b, v1)) => (b, v1 - v0))

/-- Denominator step function `c_s(x) = s 1_{(0, d_1]} + (s - 1) 1_{(d_1, B_s]}`. -/
noncomputable def c_step (c : Case) (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ (c.d1 : ℝ) then (c.s : ℝ)
  else if (c.d1 : ℝ) < x ∧ x ≤ (c.B : ℝ) then ((c.s - 1 : ℕ) : ℝ)
  else 0

/-- Combined arithmetic step function `h_s(x) = μ_s^{tab}({1/x}) - c_s(x)` for `x > 0`. -/
noncomputable def h_step (c : Case) (x : ℝ) : ℝ :=
  if 0 < x then (mu_tab_val c (Int.fract x⁻¹) : ℝ) - c_step c x else 0

/-- Arithmetic saving exponent `E_s(n) = (1/n) log(g_n / ((n!)^M 𝒟_n))` (v2, eq. (6)). -/
noncomputable def E_arith (c : Case) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * Real.log ((gcdCoeff c n : ℝ) / (((Nat.factorial n : ℝ) ^ c.M) * (D_den c n : ℝ)))

/-- Arithmetic constant `G_s` (v2, eq. (6)). -/
noncomputable def G_const (c : Case) : ℝ :=
  -(c.M : ℝ) * Real.log 2 +
    ((mu_jumps c).map (fun (b, Δ) =>
      (Δ : ℝ) * ∑' k : ℕ, ((((k : ℝ) + (b : ℝ))⁻¹) - ((k : ℝ) + 1)⁻¹))).sum

/-- `ℓ(x) = x log |x|` with `ℓ(0) = 0`. -/
noncomputable def ell (x : ℝ) : ℝ :=
  x * Real.log |x|

/-- Analytic exponential growth function `Ψ_s(w)` (v2, eq. (7)). -/
noncomputable def Psi (c : Case) (w : ℝ) : ℝ :=
  ell (c.D : ℝ) + ell (w - (c.D : ℝ)) - ell w - (c.s : ℝ) * w * Real.log 2 +
    ∑ i : Fin c.s,
      (ell (c.d i : ℝ) - ell ((c.d i : ℝ) - w) + ell ((c.m i : ℝ) - w) +
        ((c.m i : ℝ) - w) * Real.log 2)

/-- Rational derivative ratio `ρ_s(w)` (v2, §4). -/
noncomputable def rho (c : Case) (w : ℝ) : ℝ :=
  ((w - (c.D : ℝ)) / w) * ∏ i : Fin c.s, ((w - (c.d i : ℝ)) / |w - (c.m i : ℝ)|)

/-- Positive telescoping factor `H_s` (v2, eq. (8)). -/
noncomputable def H_const (c : Case) : ℝ :=
  ∑' h : ℕ,
    ((4 : ℝ) ^ (c.s * h))⁻¹ *
      (∏ j ∈ Finset.range h, (1 + (1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ))) ^ c.s) *
      (W_real c ((h + 1 : ℕ) - (1 / 2 : ℝ)) / W_real c (1 / 2 : ℝ))

/-- Analytic upper bound `A_s = sup_{w ≥ m_1} Ψ_s(w)` and tail bound `B_s* = sup_{w ≥ m_2} Ψ_s(w)`. -/
noncomputable def A_const (c : Case) : ℝ := sSup (Psi c '' Set.Ici (c.m1 : ℝ))
noncomputable def Bstar_const (c : Case) : ℝ := sSup (Psi c '' Set.Ici (c.m2 : ℝ))

/-- Proved rational bounds from Table 5.1. -/
def G_bound : Case → ℚ
  | .s2 => 124946 / 10000
  | .s3 => 875052 / 10000

def A_bound : Case → ℚ
  | .s2 => 15131 / 10000
  | .s3 => 523274 / 10000

def Bstar_bound : Case → ℚ
  | .s2 => 8197 / 10000
  | .s3 => 515358 / 10000

def Psi_m1_bound : Case → ℚ
  | .s2 => 14869 / 10000
  | .s3 => 523125 / 10000

/-- Beta-moment normalization for Proposition 8 (`s = 2`, `n ≥ 3`). -/
noncomputable def betaZ_num (n j : ℕ) : ℝ :=
  ∫ z in (0 : ℝ)..1, z ^ ((n : ℝ) - 1 / 2 + (j : ℝ)) * (1 - z) ^ (4 * n)

noncomputable def betaV_num (n j : ℕ) : ℝ :=
  ∫ v in (0 : ℝ)..1, v ^ (2 * (n : ℝ) - 3 / 2 + (j : ℝ)) * (1 - v) ^ (n - 1 - j)

/-- Expectation `⟨T^j⟩` for `T = ZV / (16(1 - V))` (v2, eq. (11)). -/
noncomputable def T_moment (n j : ℕ) : ℝ :=
  ((16 : ℝ) ^ j)⁻¹ * (betaZ_num n j / betaZ_num n 0) * (betaV_num n j / betaV_num n 0)

/-- Rational interval enclosure `[lo, hi]` for `log x` (Blueprint N1). -/
structure RatInterval where
  lo : ℚ
  hi : ℚ

/-- Binary bisection certificate tree for bounding `sup Ψ_s` on `[a, b]` (Blueprint N4). -/
inductive BisectTree
  | leaf (a b : ℚ)
  | node (a mid b : ℚ) (left right : BisectTree)

/-- Integer linear form coefficients `q_n^{lin}, p_n^{lin}` (v2, §6; Blueprint T1). -/
def qLin (c : Case) (n : ℕ) : ℤ :=
  ((D_den c n : ℚ) * Q_eval c n).num

def pLin (c : Case) (n : ℕ) : ℤ :=
  ((D_den c n : ℚ) * P_eval c n).num

end CatalanIrrationality
