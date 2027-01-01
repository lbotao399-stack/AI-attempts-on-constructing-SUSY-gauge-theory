import Su2Construction.CenterSign

/-! Extend AxialPlane and AxialSymmetry to every external background.
Keep the untwisted spin seam, generator and mass dependence. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower
open ActualU1AdjointAlgebraU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
open ActualU1WilsonGapAlgebraU01 ActualU1MatrixSpectralU01 ActualU1PolarityConvergenceU01
open ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n] {B : Site n → Fin 4 → Fin 4 → ZMod 2}
variable (U : Config n) (β : ℝ) (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0})
include ha

theorem bg_actual_axial : Axial (hermD U) (axialQ U) := by
  rw [hermD_formula,axialQ_formula]
  exact from_reflections _ _ chir_star (bg_polarity_star β U ha) chir_sq (bg_polarity_sq β U ha)

theorem bg_axial_star : star (axialQ U) = axialQ U := by
  rw [axialQ_formula,star_smul,star_sub,show star (1/2:ℂ) = 1/2 by norm_num,
    chir_star,bg_polarity_star β U ha]

theorem bg_axial_fixed : (slotSwap n).fixed (axialQ U) := by
  rw [axialQ_formula]
  exact (slotSwap n).fixed_smul (by simp [map_ofNat])
    ((slotSwap n).fixed_sub (fixed_lift _ real_grading) (bg_fixed_polarity β U ha))

theorem bg_infinitesimal_axial :
    (axialQ U)ᵀ * majoranaMatrix U masslessTuning +
      majoranaMatrix U masslessTuning * axialQ U = 0 := by
  rw [massless_form,← mul_assoc,transpose_J _ (bg_axial_star U β ha) (bg_axial_fixed U β ha),
    mul_assoc,mul_assoc,← mul_add, (bg_actual_axial U β ha).anti,add_neg_cancel,mul_zero]

theorem bg_rotation_invariance (c : ℂ) :
    (rotation U c)ᵀ * majoranaMatrix U masslessTuning * rotation U c =
      majoranaMatrix U masslessTuning := by
  apply preserve_exp
  rw [Matrix.transpose_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,← smul_add,
    bg_infinitesimal_axial U β ha,smul_zero]

end XuGap.Su2Construction
end
