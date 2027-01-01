import TargetMassCoefficients.Native

/-! A uniform bound on the Wilson support alone suffices for the signed and absolute readings. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem fixed (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (L : GaugeField (N * 2) → FieldOp N)
    (hL : ∀ i j, ContinuousOn (fun U => L U i j) {U | Regular (fermionLinks U)})
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ U, wilsonWeight β c U ≠ 0 → fieldCost (L U) ≤ B ^ 2) :
    Integrable (joint β c L) (gaugeMeasure (N * 2)) ∧
    (∫ U, ‖joint β c L U‖ ∂gaugeMeasure (N * 2)) ≤ 2 * B * √‖actualCenterSecond N β c‖ ∧
    ‖expectation β c (fun U => mark (L U))‖ ≤ 2 * B * √‖actualCenterSecond N β c‖ := by
  obtain ⟨g, k⟩ := center_total β hc s
  have he : ∀ᵐ U ∂gaugeMeasure (N * 2), ‖joint β c L U‖ ≤ B * centerSize β c U := by
    filter_upwards [] with U
    by_cases hw : wilsonWeight β c U = 0
    · simp only [joint, nativeDensity, hw, Complex.ofReal_zero, zero_mul, zero_div, norm_zero]
      exact mul_nonneg hB (Real.sqrt_nonneg _)
    rw [joint, mark_value]
    exact (dual _ _).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨hB,h U hw⟩) (Real.sqrt_nonneg _))
  have gj := (g.const_mul B).mono' (measured_joint β hc L hL) he
  have b := integral_mono_ae gj.norm (g.const_mul B) he
  rw [integral_const_mul] at b
  have v := b.trans (mul_le_mul_of_nonneg_left k hB)
  rw [← mul_assoc, mul_comm B] at v
  rw [← to_expectation]
  exact ⟨gj, v, (norm_integral_le_integral_norm _).trans v⟩

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.fixed
