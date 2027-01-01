import TargetMassCoefficients.Total

/-! A single real evaluation pays the complete coefficient sum on the closed disk. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section

/-- The scalar bounds below use the exact finite cutoff polynomial. -/
theorem at_radius (p : ℂ[X]) (h : ∀ j, 0 ≤ p.coeff j) (r : ℝ) :
    eval (r : ℂ) p =
      ↑(∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖ * r ^ j : ℝ) := by
  rw [Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_mul, Complex.ofReal_pow, real_norm (h j)]

theorem total (p : ℂ[X]) (h : ∀ j, 0 ≤ p.coeff j) {r : ℝ} (hr : 0 ≤ r) :
    ‖eval (r : ℂ) p‖ =
      ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖ * r ^ j := by
  rw [at_radius p h r, Complex.norm_of_nonneg]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr j)

theorem disk (p : ℂ[X]) (h : ∀ j, 0 ≤ p.coeff j) {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖p.eval z‖ ≤ ‖p.eval (r : ℂ)‖ := by
  rw [total p h ((norm_nonneg _).trans hz), Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz j) (norm_nonneg _)

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.at_radius
#print axioms TargetMassCoefficients.total
#print axioms TargetMassCoefficients.disk
