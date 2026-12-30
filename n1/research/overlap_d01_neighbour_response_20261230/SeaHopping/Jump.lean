import SeaHopping.Gram

/-! The graded return forces opposite-band transport. The two-site circle uses the adjoint trace bound with the original seam. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

def rate (l : ℕ) : ℝ := if 3 ≤ l then 1 / 4 else 4 / 25

theorem rate_pos (l : ℕ) : 0 < rate l := by unfold rate; split <;> norm_num

theorem rate_cost (l : ℕ) :
    3/4 + 57/8 * (4 * rate l) ≤ 796 * gain l := by
  unfold rate gain
  split <;> norm_num

theorem jump_floor (adm : gaugeDensity β U ≠ 0) (hn : 2 ≤ n) :
    4 * ((Fintype.card (Slot n) : ℝ) * rate n) ≤ product (defect U) (jump U) := by
  have a := wilson_jump adm
  rw [grade_square] at a
  have b := mul_le_mul_of_nonneg_left (rate_cost n)
    (show (0:ℝ) ≤ Fintype.card (Slot n) by positivity)
  linarith only [a,b,grade_error adm,defect_floor hn U]

#print axioms XuGap.SeaHopping.rate
#print axioms XuGap.SeaHopping.rate_pos
#print axioms XuGap.SeaHopping.rate_cost
#print axioms XuGap.SeaHopping.jump_floor

end XuGap.SeaHopping
