import TargetMassCoefficients.Events

/-! Uniformity over the positions, profiles and events will use the same susceptibility. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem budget_eq (β : ℝ) (hc : IsCutoff c) (j : ℕ) (hj : j ≤ 2) :
    budget β c j (gaugeMeasure (N * 2)) = ‖(nativePoly N β c true).coeff j‖ := by
  have e := absolute_coeff β hc j (hj.trans (component_card_two N))
  rw [← e, Complex.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  rfl

theorem budget_le (β : ℝ) (hc : IsCutoff c) {μ : Measure (GaugeField (N * 2))}
    (hm : μ ≤ gaugeMeasure (N * 2)) (j : ℕ) (hj : j ≤ 2) :
    budget β c j μ ≤ ‖(nativePoly N β c true).coeff j‖ := by
  rw [← budget_eq β hc j hj]
  exact integral_mono_measure hm (Eventually.of_forall fun _ => norm_nonneg _)
    (budget_integrable β hc (μ := gaugeMeasure (N * 2)) le_rfl j)

theorem absolute_pair (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    (∫ U, sizePair β c U ∂gaugeMeasure (N * 2)) ≤
      √(12 * Fintype.card (Paper.Lattice N) + 4 * ‖actualCenterSecond N β c‖) +
        √2 * ‖(nativePoly N β c true).coeff 1‖ := by
  have h := (event β hc (μ := gaugeMeasure (N * 2)) le_rfl).2
  rw [budget_eq β hc 0 (by decide), budget_eq β hc 1 (by decide), budget_eq β hc 2 le_rfl,
    zero_coeff N β hc, norm_one, center_second_coeff, one_mul, mul_one] at h
  exact h

theorem screened (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    {μ : Measure (GaugeField (N * 2))} (hm : μ ≤ gaugeMeasure (N * 2)) :
    (∫ U, sizePair (N := N) β c U ∂μ) ≤
      √(budget β c 0 μ * (12 * Fintype.card (Paper.Lattice N) * budget β c 0 μ +
        4 * budget β c 2 μ)) := by
  have h1 := budget_le β hc hm 1 (by decide)
  rw [odd_zero hc s β odd_one, norm_zero] at h1
  refine (event β hc hm).2.trans ?_
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h1)

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.budget_eq
#print axioms TargetMassCoefficients.budget_le
#print axioms TargetMassCoefficients.absolute_pair
#print axioms TargetMassCoefficients.screened
