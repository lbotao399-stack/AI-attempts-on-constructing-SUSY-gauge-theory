import SeaMeasured.Gram

/-! The absolute stopped double has more than one spare power relative to the target. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
open SeaChiral
variable {a R L J P T : ℝ}
theorem stopped (ha : 0 < a) (hr : 0 ≤ R) (hs : a ^ 9 ≤ R ^ 5) (ht : T ^ 5 ≤ a ^ 19) :
    T ≤ a ^ 2 * R := by
  apply le_of_pow_le_pow_left₀ (show 5 ≠ (0:ℕ) by decide) (by positivity)
  rw [mul_pow,← pow_mul]
  apply ht.trans
  simpa [← pow_add] using mul_le_mul_of_nonneg_left hs (show 0 ≤ a^10 by positivity)

#print axioms XuGap.SeaMeasured.stopped

end XuGap.SeaMeasured
