import SeaHopping.Correction

/-! A gauge-scalar sum of nearest-neighbour responses has a fieldwise lower bound independent of the positive sea mass. -/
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

def signal (U : Config n) (m : ℝ) : ℝ := (Matrix.trace (defect U * center U m)).re

omit [NeZero n] in
theorem product_expand (A B E : Op n) (r : ℝ) :
    product A (B + (r:ℂ) • E) = product A B + r * product A E := by
  simp only [product,mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,
    smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

include h in
theorem signal_formula :
    4 * signal U m = product (defect U) (jump U) +
      (1-m^2) * square (rootH U * (jump U * center U m)) := by
  rw [signal,← double_trace _ _ (defect_star U),jump_expansion h,product_expand,correction h]

include h in
theorem signal_floor (hn : 2 ≤ n) :
    (Fintype.card (Slot n) : ℝ) * rate n ≤ signal U m := by
  have he : 0 ≤ 1-m^2 := by nlinarith [h.2.1,h.2.2]
  have e := mul_nonneg he (square_nonneg (rootH U * (jump U * center U m)))
  linarith only [signal_formula h,jump_floor h.1 hn,e]

#print axioms XuGap.SeaHopping.signal
#print axioms XuGap.SeaHopping.product_expand
#print axioms XuGap.SeaHopping.signal_formula
#print axioms XuGap.SeaHopping.signal_floor

end XuGap.SeaHopping
