import SeaLocal.Quadratic

/-! Full-record inverse-height variation before the gauge integral. No choice of eigenvectors is required. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y)
variable (h : x ≤ y) (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

def weight (x c : ℝ) : ℝ := Real.sqrt (intensity x c)

theorem weight_nonneg (x c : ℝ) : 0 ≤ weight x c := Real.sqrt_nonneg _

include ax

theorem weight_component (v : Vec n) (hc : c ∈ spectrumRows U) :
    weight x c * component U v c = speed U x v c := by
  have e : (weight x c * component U v c)^2 = speed U x v c ^ 2 := by
    rw [mul_pow,weight,Real.sq_sqrt (intensity_nonneg ax hc),speed_eq ax]
  nlinarith only [e,speed_nonneg U x v c,mul_nonneg (weight_nonneg x c)
    (show 0 ≤ component U v c from norm_nonneg _)]

include ay h px py

theorem weighted_sum (f k : Row n) :
    ∑ c ∈ spectrumRows U, weight y c * ‖sliced U x f (partnerRow k) c‖ ≤
    (vacuum U y).re * pairWork U y f k := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (cross_sum ay _ _) py)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  apply le_trans (mul_le_mul_of_nonneg_left
    (block_transfer ax ay h px py f k hc) (weight_nonneg y c))
  rw [mul_left_comm (weight y c),weight_component ay _ hc,mul_assoc]

#print axioms XuGap.SeaLocal.weight
#print axioms XuGap.SeaLocal.weight_nonneg
#print axioms XuGap.SeaLocal.weight_component
#print axioms XuGap.SeaLocal.weighted_sum

end XuGap.SeaLocal
