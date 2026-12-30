import SeaFilter.Circle

/-! The real trace on one full eigenspace has a scalar mass correction. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

def block (U : Config n) (m c : ℝ) : Op n := center U m * heightProjection U c

def response (U : Config n) (m c : ℝ) : ℝ :=
  (Matrix.trace (defect U * block U m c)).re

def magnitude (U : Config n) (c : ℝ) : ℝ :=
  (Matrix.trace (absoluteH U * heightProjection U c)).re

include h

theorem block_jump (c : ℝ) :
    (cost m c : ℂ) • ((2:ℂ) • (star (block U m c) - block U m c)) =
      jump U * heightProjection U c := by
  rw [block,star_mul,height_self,(height_commutes (energy_adj (energy_center h)) c).eq,
    ← sub_mul,← smul_mul_assoc,energy_jump h,mul_assoc,← mul_smul_comm,
    raw_height h]

theorem unscaled_trace (c : ℝ) :
    product (defect U) (jump U * heightProjection U c) =
      4 * bell c * magnitude U c := by
  have e := (rotor_jump h).mul_right (rotor_projection h c)
  rw [product,defect_star,neg_mul,Matrix.trace_neg,cycle h.1 e,← Matrix.trace_neg,
    ← mul_neg,jump_height h,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,magnitude]

theorem block_formula (c : ℝ) :
    cost m c * response U m c = bell c * magnitude U c := by
  have e := unscaled_trace h c
  rw [← block_jump h c] at e
  have f (A B : Op n) (r : ℝ) : product A ((r:ℂ) • B) = r * product A B := by
    rw [product,product,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [f,double_trace _ _ (defect_star U)] at e
  unfold response
  linarith only [e]

#print axioms XuGap.SeaFilter.block
#print axioms XuGap.SeaFilter.response
#print axioms XuGap.SeaFilter.magnitude
#print axioms XuGap.SeaFilter.block_jump
#print axioms XuGap.SeaFilter.unscaled_trace
#print axioms XuGap.SeaFilter.block_formula

end XuGap.SeaFilter
