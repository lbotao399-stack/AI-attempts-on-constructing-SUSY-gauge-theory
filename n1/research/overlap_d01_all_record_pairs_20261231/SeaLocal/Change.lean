import SeaLocal.Quadratic

/-! Total variation of the mass change with the original common divisor. The split parameter is free. -/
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

include ax ay h px py

theorem sum_change (f k : Row n) {R : ℝ} (hr : 0 < R) :
    ∑ c ∈ spectrumRows U, ‖sliced U y f (partnerRow k) c - sliced U x f (partnerRow k) c‖ ≤
      1/(2*R) * ‖col k‖^2 * ((vacuum U y).re - (vacuum U x).re) +
        R/2 * ((vacuum U y).re * work U y (dual f)) +
        (y-x) * ((vacuum U y).re * pairWork U y f k) := by
  apply le_trans (Finset.sum_le_sum (s:=spectrumRows U)
    (fun _ hc => block_difference ax ay h px py f k hc))
  simp only [Finset.sum_add_distrib,mul_assoc (vacuum U y).re,← Finset.mul_sum]
  have d := sub_nonneg.mpr (pf_mono U ax.1 ax.2.1.le h px py)
  apply add_le_add _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cross_sum ay f k) py) (sub_nonneg.mpr h))
  apply le_trans (mul_le_mul_of_nonneg_left (projected_sum ay f k hr) d)
  linarith only [mul_nonneg (mul_nonneg hr.le px) (work_nonneg U y (dual f))]

#print axioms XuGap.SeaLocal.sum_change

end XuGap.SeaLocal
