import SeaLocal.TransferLaw

/-! Uniform estimates with one fixed, strictly massless divisor and one outer vacuum bound. -/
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
variable (r : FixedRegulator) (j k : Slot r.geometry.n)
variable {x t y : ℝ} (ht : 0 < t) (u : t < y) (hy : y ≤ 1) (hx : 0 ≤ x) (h : x ≤ t)

variable {e : ℝ} (budget : Budget r y e)

include hy budget in
theorem surplus (hx' : 0 ≤ x) (hx'' : x ≤ y) :
    SeaZero.volume r y - SeaZero.volume r x ≤ e * SeaZero.volume r 0 := by
  unfold Budget at budget
  linarith only [budget,volume_order r le_rfl hx' (hx''.trans hy)]

include ht u hy hx h budget

theorem weight_bill : fullWeight r j k x t / SeaZero.volume r 0 ≤ e / scaleD r t y := by
  rw [div_le_iff₀ (volume_pos r),div_mul_eq_mul_div]
  exact (raw_weight r j k ht u hy hx h).trans
    (div_le_div_of_nonneg_right (surplus r hy budget ht.le u.le) (scaleD_pos r ht u).le)

theorem change_bill {R : ℝ} (hr : 0 < R) (hs : R*(R+2*(t-x)) ≤ scaleD r t y) :
    fullChange r j k x t / SeaZero.volume r 0 ≤ e / (2*R) := by
  rw [div_le_iff₀ (volume_pos r),div_mul_eq_mul_div]
  exact (raw_difference r j k ht u hy hx h hr hs).trans
    (div_le_div_of_nonneg_right (surplus r hy budget hx (h.trans u.le)) (by positivity))

#print axioms XuGap.SeaLocal.surplus
#print axioms XuGap.SeaLocal.weight_bill
#print axioms XuGap.SeaLocal.change_bill

end XuGap.SeaLocal
