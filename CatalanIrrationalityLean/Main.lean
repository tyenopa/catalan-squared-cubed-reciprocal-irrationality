import CatalanIrrationalityLean.Theorem

/-!
M0 statement lock. Only Mathlib standard definitions (`catalan`, `Summable`, `Irrational`, `tsum`)
appear in the public theorem types. No custom definitions or extra hypotheses in this file.
-/

theorem summable_inv_catalan_sq :
    Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ 2) := by
  exact (CatalanIrrationality.B2_summable_and_reduction .s2).1

theorem irrational_sum_inv_catalan_sq :
    Irrational (∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ 2) := by
  exact (CatalanIrrationality.T3_irrational_xi_and_S .s2).2

theorem summable_inv_catalan_cube :
    Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ 3) := by
  exact (CatalanIrrationality.B2_summable_and_reduction .s3).1

theorem irrational_sum_inv_catalan_cube :
    Irrational (∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ 3) := by
  exact (CatalanIrrationality.T3_irrational_xi_and_S .s3).2
