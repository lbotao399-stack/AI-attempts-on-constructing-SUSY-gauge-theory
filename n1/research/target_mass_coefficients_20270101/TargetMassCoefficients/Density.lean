import TargetMassCoefficients.Point

/-! Absolute values of individual coefficients before integration, in units of the original vacuum. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem mass_cost (β : ℝ) (hc : IsCutoff c) :
    0 < vacuumZ N β c / massIntegral N := by
  rw [vacuumZ, partition_function β hc, mul_div_cancel_right₀ _ mass_ne]
  exact (finite_functional (opposite N) (wilsonFamily N β hc)).2.2.2.1

theorem density_nonneg (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N * 2))
    (j : ℕ) (hj : j ≤ Fintype.card (Component N)) :
    0 ≤ jetDensity β c true j U / vacuumZ N β c := by
  by_cases hw : wilsonWeight β c U = 0
  · simp only [jetDensity, hw, Complex.ofReal_zero, zero_mul, zero_div, le_refl]
  have hu := (wilsonFamily N β hc).regular U hw
  have h := point_coeff (opposite N) (fermionLinks U) hu j
  have hn : 0 ≤ (wilsonWeight β c U : ℂ) :=
    Complex.nonneg_iff.mpr ⟨(wilsonFamily N β hc).nonneg U, rfl⟩
  have hp : 0 ≤ jetDensity β c true j U / massIntegral N := by
    rw [point, coeff_mul_C, centeredPoint,
      DoubledMassNativeJets.point_coeff _ _ j hj] at h
    simpa only [jetDensity, div_eq_mul_inv, mul_assoc] using! mul_nonneg hn h
  rw [← div_div_div_cancel_right₀ (mass_ne (N := N))]
  have ht := mass_cost (N := N) β hc
  exact mul_nonneg hp (inv_nonneg.mpr ht.le)

/-- This includes every regular field on the support, including the zero-mode strata. -/
theorem polynomial_nonneg (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    0 ≤ (nativePoly N β c true).coeff j := by
  by_cases hj : j ≤ Fintype.card (Component N)
  · rw [native_coeff _ _ _ _ j hj, ← integral_div]
    exact integral_nonneg fun U => density_nonneg β hc U j hj
  rw [nativePoly, finsetSum_coeff]
  apply Finset.sum_nonneg
  intro k hk
  have hne : j ≠ k := fun e => hj (e ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  simp [hne]

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.mass_cost
#print axioms TargetMassCoefficients.density_nonneg
#print axioms TargetMassCoefficients.polynomial_nonneg
