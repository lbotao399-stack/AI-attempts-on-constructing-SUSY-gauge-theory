import SeaIsotropy.Calibration

/-! The two scalar budgets can be balanced with a single constant, uniform in the field and both masses. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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

theorem split_cost {z a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < R)
    (hz : z^2 ≤ a * b) : z ≤ 1/(2*R)*a + R/2*b := by
  have p : (2*R*z)^2 ≤ (a + R^2*b)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg R),sq_nonneg (a - R^2*b)]
  have q : 2*R*z ≤ a + R^2*b := by
    nlinarith only [p,show 0 ≤ a + R^2*b by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < 2*R by positivity)
  rw [show 2*R * (1/(2*R)*a + R/2*b) = a + R^2*b by field_simp; ring]
  exact q

#print axioms XuGap.SeaIsotropy.split_cost

end XuGap.SeaIsotropy
