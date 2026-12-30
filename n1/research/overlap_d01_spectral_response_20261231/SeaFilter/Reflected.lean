import SeaFilter.Axis

/-! The reflected trace on each whole height. The chirality identity is used before taking the sea average. -/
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

include h

theorem block_chir (c : ℝ) : star (block U m c) = chir * block U m c * chir := by
  rw [block,star_mul,height_self,(height_commutes (energy_adj (energy_center h)) c).eq,
    center_chir h,mul_assoc (chir * center U m),
    ← (height_commutes (energy_chir_commutes β U h.1) c).eq]
  simp only [mul_assoc]

theorem back_on_block (i : Fin 4) (c : ℝ) :
    Matrix.trace (star (forward U i) * block U m c) =
      -star (Matrix.trace (forward U i * block U m c)) := by
  have e : chir * star (forward U i) * chir = -star (forward U i) := by
    have t := congrArg star (flip_forward U i)
    simpa only [star_mul,star_neg,actual_chir_star,mul_assoc] using t
  rw [← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,block_chir h]
  rw [mul_assoc chir (block U m c),mul_assoc,Matrix.trace_mul_comm chir,
    mul_assoc (block U m c),mul_assoc (block U m c),
    e,mul_neg,Matrix.trace_neg,neg_neg,Matrix.trace_mul_comm]

theorem block_axes (c : ℝ) :
    response U m c = 2 * ∑ i : Fin 4, (Matrix.trace (forward U i * block U m c)).re := by
  rw [response,defect_sum,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hop_forward,sub_mul,Matrix.trace_sub,back_on_block h,Complex.sub_re,
    Complex.neg_re,Complex.star_def,Complex.conj_re]
  ring

#print axioms XuGap.SeaFilter.block_chir
#print axioms XuGap.SeaFilter.back_on_block
#print axioms XuGap.SeaFilter.block_axes

end XuGap.SeaFilter
