import CatalanIrrationalityLean.Main

example : Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ 2) :=
  summable_inv_catalan_sq
example : Irrational (∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ 2) :=
  irrational_sum_inv_catalan_sq
example : Summable (fun m : ℕ => ((catalan m : ℝ)⁻¹) ^ 3) :=
  summable_inv_catalan_cube
example : Irrational (∑' m : ℕ, ((catalan m : ℝ)⁻¹) ^ 3) :=
  irrational_sum_inv_catalan_cube

#print axioms summable_inv_catalan_sq
#print axioms irrational_sum_inv_catalan_sq
#print axioms summable_inv_catalan_cube
#print axioms irrational_sum_inv_catalan_cube
#print axioms CatalanIrrationality.T1_integer_linear_form_factorization
#print axioms CatalanIrrationality.T2_unbounded_odd_exponential_decay
#print axioms CatalanIrrationality.T3_irrational_xi_and_S
