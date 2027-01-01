import SeaLocal.Variation

/-! Cauchy estimates summed over complete heights. The two coordinate vectors can be unrelated. -/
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
variable (ax : Active β U x) (h : x ≤ y)

def pairWork (U : Config n) (x : ℝ) (f k : Row n) : ℝ :=
  (work U x (dual f)+work U x (dual k)) / 2

theorem pairWork_nn (U : Config n) (x : ℝ) (f k : Row n) :
    0 ≤ pairWork U x f k :=
  div_nonneg (add_nonneg (work_nonneg _ _ _) (work_nonneg _ _ _)) (by norm_num)

include ax

theorem cross_sum (f k : Row n) :
    (∑ c ∈ spectrumRows U, speed U x (dual f) c * speed U x (dual k) c) ≤
    pairWork U x f k := by
  simp only [pairWork,← work_total ax, ← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_le_sum
  intro c _
  nlinarith [sq_nonneg (speed U x (dual f) c - speed U x (dual k) c)]

theorem projected_sum (f k : Row n) {R : ℝ} (hr : 0 < R) :
    (∑ c ∈ spectrumRows U, speed U x (dual f) c * component U (dual k) c) ≤
      R/2 * work U x (dual f) + 1/(2*R) * ‖col k‖^2 := by
  rw [← dual_norm,← work_total ax,← parseval U (dual k),Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  unfold component
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,← mul_assoc R (1/(2*R)),show R*(1/(2*R))=1/2 by field_simp;ring]
  linarith only [sq_nonneg (R*speed U x (dual f) c - ‖act (heightProjection U c) (dual k)‖)]

#print axioms XuGap.SeaLocal.pairWork
#print axioms XuGap.SeaLocal.pairWork_nn
#print axioms XuGap.SeaLocal.cross_sum
#print axioms XuGap.SeaLocal.projected_sum

end XuGap.SeaLocal
