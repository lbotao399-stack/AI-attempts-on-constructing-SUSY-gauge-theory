import SeaChiral.Series

/-! One common extracted factor cancels. No lower bound on an individual microscopic Pfaffian is used. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy

variable {a t R E M Z : ℝ} {b : ℂ}

theorem residual_cost (ha : 0 < a) (ht : 0 < t) (hR : t / a ≤ R)
    (he : 0 ≤ E) (hi : Residual (b * ((t * E : ℝ) : ℂ)) (t/a) R M) :
    a * ‖b‖ * E ≤ M := by
  have u := div_pos ht ha
  have d := linear_cost (u.trans_le hR) u.le hR hi
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg ht.le he),
    div_mul_eq_mul_div,le_div_iff₀ ha] at d
  apply le_of_mul_le_mul_left _ ht
  linarith only [d]

theorem residual_budget (ha : 0 < a) (ht : 0 < t) (hR : t / a ≤ R)
    (he : 0 ≤ E) (hz : 0 ≤ Z) (hl : 1/2 ≤ ‖b * (Z : ℂ)‖)
    (hi : Residual (b * ((t * E : ℝ) : ℂ)) (t/a) R M) :
    a * E ≤ 2 * M * Z := by
  have d := residual_cost ha ht hR he hi
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hz] at hl
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg ha.le he),
    mul_le_mul_of_nonneg_right d hz]

#print axioms XuGap.SeaChiral.residual_cost
#print axioms XuGap.SeaChiral.residual_budget

end XuGap.SeaChiral
