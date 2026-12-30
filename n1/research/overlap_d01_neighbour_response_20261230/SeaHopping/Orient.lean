import SeaHopping.Forward

/-! The real trace of each forward shift is frame invariant. Its two orientations contribute equally to the real signal. -/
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

include h in
theorem trace_turn (μ : Fin 4) (g : Frames n) :
    Matrix.trace (forward (gauge g U) μ * center (gauge g U) m) =
      Matrix.trace (forward U μ * center U m) := by
  rw [← forward_turn,← turn_center g h,← map_mul]
  change Matrix.trace (frame g * _ * star (frame g)) = _
  rw [Matrix.trace_mul_comm _ (star (frame g)),← mul_assoc,cancel_left,one_mul]

include h in
theorem signal_forward :
    signal U m = 2 * ∑ μ : Fin 4, (Matrix.trace (forward U μ * center U m)).re := by
  rw [signal,defect_sum,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [hop_forward,sub_mul,Matrix.trace_sub,trace_back h,Complex.sub_re,
    Complex.neg_re,Complex.star_def,Complex.conj_re]
  ring

#print axioms XuGap.SeaHopping.trace_turn
#print axioms XuGap.SeaHopping.signal_forward

end XuGap.SeaHopping
