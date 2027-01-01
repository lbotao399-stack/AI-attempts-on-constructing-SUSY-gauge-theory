import TargetMassCoefficients.Weighted

/-! Same physical vacuum, hard two bare slots and one spectator square, paid by the centered susceptibility. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem physical (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (w : GaugeField (N * 2) → ℝ)
    (hw : Integrable (fun U => w U ^ 2 * ‖price β c 0 U‖) (gaugeMeasure (N * 2))) :
    Integrable (fun U => |w U| * sizePair β c U) (gaugeMeasure (N * 2)) ∧
    (∫ U, |w U| * sizePair β c U ∂gaugeMeasure (N * 2)) ≤
      √((∫ U, w U ^ 2 * ‖price β c 0 U‖ ∂gaugeMeasure (N * 2)) *
        (12 * Fintype.card (Paper.Lattice N) + 4 * ‖actualCenterSecond N β c‖)) := by
  have k := weighted_pair β hc s le_rfl w hw
  rw [budget_eq β hc 0 (by decide), zero_coeff N β hc, norm_one, mul_one,
    budget_eq β hc 2 le_rfl, center_second_coeff] at k
  exact k

theorem uniform_pair (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    {t : ℝ} (ht : 0 < t) :
    (∫ U, sizePair β c U ∂gaugeMeasure (N * 2)) ≤
      √(12 * Fintype.card (Paper.Lattice N) +
        4 * ((‖actualCenterPartition N β c (t : ℂ)‖ - 1) / t ^ 2)) := by
  have e := absolute_pair N β hc
  rw [odd_zero hc s β odd_one, norm_zero, mul_zero, add_zero] at e
  exact e.trans (Real.sqrt_le_sqrt (add_le_add_right
    (mul_le_mul_of_nonneg_left (susceptibility N β hc ht).2 (by norm_num : (0:ℝ) ≤ 4)) _))

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.physical
#print axioms TargetMassCoefficients.uniform_pair
