import SeaHopping.Cycle

/-! The massive contribution is a squared Hilbert-Schmidt norm. Its positive sign is independent of the selected height decomposition. -/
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
theorem correction :
    product (defect U) (jump U * (center U m * star (center U m))) =
      square (rootH U * (jump U * center U m)) := by
  have cr := (rotor_jump h).mul_right ((rotor_center h).mul_right (rotor_center_star h))
  have cq := (jump_center h).mul_right (jump_center_star h)
  have e : -(jump U * (jump U * (center U m * star (center U m)))) =
      (jump U * center U m) * star (jump U * center U m) := by
    rw [star_mul,jump_star h.1,cq.eq]
    noncomm_ring
  rw [product,defect_star,neg_mul,Matrix.trace_neg,cycle h.1 cr,← Matrix.trace_neg,← mul_neg,
    e,← gram_root h.1,gram_trace]

omit [NeZero n] in
theorem double_trace (A K : Op n) (hA : star A = -A) :
    product A ((2:ℂ) • (star K - K)) = 4 * (Matrix.trace (A * K)).re := by
  have e : (Matrix.trace (A * star K)).re = -(Matrix.trace (A * K)).re := by
    have t : Matrix.trace (star (A*K)) = -Matrix.trace (A * star K) := by
      rw [star_mul,hA,mul_neg,Matrix.trace_neg,Matrix.trace_mul_comm]
    rw [Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose] at t
    have tt := congrArg Complex.re t
    simp only [Complex.star_def,Complex.conj_re,Complex.neg_re] at tt
    linarith
  rw [product,hA,mul_smul_comm,neg_mul,mul_sub,Matrix.trace_smul,Matrix.trace_neg,
    Matrix.trace_sub,smul_eq_mul]
  simp only [Complex.mul_re,Complex.sub_re,Complex.neg_re,show (2:ℂ).re=2 by norm_num,
    show (2:ℂ).im=0 by norm_num,e]
  ring

#print axioms XuGap.SeaHopping.correction
#print axioms XuGap.SeaHopping.double_trace

end XuGap.SeaHopping
