import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-! Actual Components §2 normalized selected marginal. The true
quadratic energy and selected covariance determinant are fixed real
numbers on a given physical chart. The only complex change of density
is the actual precision. Its absolute price depends once on the
whole selected dimension, not independently on each retained row. -/
noncomputable section
namespace Paper.Step13SelectedDensity

def precisionFactor (a:ℂ) (d:ℕ) (Q:ℝ):ℂ :=
  a ^ ((((d:ℝ)/2):ℝ):ℂ) * Complex.exp (a*((-Q/2:ℝ):ℂ))

theorem absolute_precision (a:ℂ) (d:ℕ) (Q:ℝ):
    ‖precisionFactor a d Q‖ =
      ‖a‖ ^ ((d:ℝ)/2) * Real.exp (a.re*(-Q/2)):=by
  rw [precisionFactor,norm_mul,Complex.norm_cpow_real,Complex.norm_exp]
  congr 2; simp [Complex.mul_re]

theorem real_precision (a Q:ℝ) (ha:0<a) (d:ℕ):
    ‖precisionFactor (a:ℂ) d Q‖ =
      a ^ ((d:ℝ)/2) * Real.exp (a*(-Q/2)):=by
  rw [absolute_precision]
  simp [Complex.norm_real,abs_of_pos ha]

theorem same_marginal_absolute (a:ℂ) (d:ℕ) (Q:ℝ) (ha:0<a.re):
    ‖precisionFactor a d Q‖ =
      (‖a‖/a.re) ^ ((d:ℝ)/2) * ‖precisionFactor (a.re:ℂ) d Q‖:=by
  rw [absolute_precision,real_precision _ _ ha,Real.div_rpow (norm_nonneg _) ha.le]
  have h: a.re ^ ((d:ℝ)/2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha _)
  field_simp

/-- A fixed chart determinant or any fixed physical Haar density
factor multiplies both sides equally, once. -/
theorem same_chart_absolute (a:ℂ) (d:ℕ) (Q:ℝ) (J:ℂ) (ha:0<a.re):
    ‖J*precisionFactor a d Q‖ =
      (‖a‖/a.re) ^ ((d:ℝ)/2) * ‖J*precisionFactor (a.re:ℂ) d Q‖:=by
  rw [norm_mul,same_marginal_absolute a d Q ha,norm_mul]
  ring

end Paper.Step13SelectedDensity
#print axioms Paper.Step13SelectedDensity.absolute_precision
#print axioms Paper.Step13SelectedDensity.real_precision
#print axioms Paper.Step13SelectedDensity.same_marginal_absolute
#print axioms Paper.Step13SelectedDensity.same_chart_absolute
