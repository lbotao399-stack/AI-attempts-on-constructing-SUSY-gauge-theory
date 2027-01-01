import TargetMassCoefficients.Density

/-! No loss from absolute values on the vacuum-normalized mass coefficients. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem zero_coeff (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    (nativePoly N β c true).coeff 0 = 1 := by
  rw [native_coeff _ _ _ _ 0 (Nat.zero_le _), div_eq_iff (nativeVacuum_ne N β c hc),
    one_mul]
  simp only [jetDensity, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rfl

theorem real_norm {z : ℂ} (hz : 0 ≤ z) : (‖z‖ : ℂ) = z := by
  obtain ⟨a, b⟩ := Complex.nonneg_iff.mp hz
  have h : z = (z.re : ℂ) := Complex.ext rfl b.symm
  conv_lhs => arg 1; rw [h, Complex.norm_of_nonneg a]
  exact h.symm

theorem absolute_coeff (β : ℝ) (hc : IsCutoff c) (j : ℕ)
    (hj : j ≤ Fintype.card (Component N)) :
    (↑(∫ U, ‖jetDensity β c true j U / vacuumZ N β c‖ ∂gaugeMeasure (N * 2)) : ℂ) =
      (nativePoly N β c true).coeff j := by
  rw [native_coeff _ _ _ _ _ hj, ← integral_div, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with U
  exact real_norm (density_nonneg β hc U j hj)

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.zero_coeff
#print axioms TargetMassCoefficients.real_norm
#print axioms TargetMassCoefficients.absolute_coeff
