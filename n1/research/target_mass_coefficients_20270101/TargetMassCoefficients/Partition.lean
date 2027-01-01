import TargetMassCoefficients.Cost

/-! The same Wilson weight and vacuum denominator at every mass. No comparison between distinct fitted trajectories. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem identity_mass (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    actualCenterPartition N β c 0 = 1 := by
  rw [← center_all N β hc, ← coeff_zero_eq_eval_zero, zero_coeff N β hc]

theorem maximum (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} {z : ℂ}
    (hzt : ‖z‖ ≤ t) :
    ‖actualCenterPartition N β c z‖ ≤ ‖actualCenterPartition N β c (t : ℂ)‖ := by
  rw [← center_all N β hc, ← center_all N β hc]
  exact disk _ (polynomial_nonneg N β hc) hzt

theorem majorant (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} (ht : 0 ≤ t) :
    (‖actualCenterPartition N β c (t : ℂ)‖ : ℂ) = actualCenterPartition N β c (t : ℂ) := by
  rw [← center_all N β hc, total _ (polynomial_nonneg N β hc) ht]
  exact (at_radius _ (polynomial_nonneg N β hc) t).symm

theorem absolute_cost (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ Finset.range (Fintype.card (Component N) + 1),
      (∫ U, ‖jetDensity β c true j U / vacuumZ N β c‖ ∂gaugeMeasure (N * 2)) * t ^ j =
      ‖actualCenterPartition N β c (t : ℂ)‖ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, majorant N β hc ht, ← center_all N β hc]
  conv_rhs => rw [nativePoly, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  have hk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Complex.ofReal_mul, Complex.ofReal_pow, absolute_coeff β hc j hk,
    native_coeff _ _ _ _ j hk, eval_mul, eval_C, eval_pow, eval_X]

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.identity_mass
#print axioms TargetMassCoefficients.maximum
#print axioms TargetMassCoefficients.majorant
#print axioms TargetMassCoefficients.absolute_cost
