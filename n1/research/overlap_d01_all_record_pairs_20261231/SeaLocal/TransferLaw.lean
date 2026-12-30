import SeaLocal.Balance
import SeaLocal.Extrema

/-! Both increments come from one vacuum comparison. No comparison of two different gauge histories. -/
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

def scaleD (r : FixedRegulator) (t y : ℝ) := 6*(r.geometry.n:ℝ)^4*t*(y-t)

include ht u in
theorem scaleD_pos : 0 < scaleD r t y := by
  have p := sites_pos r
  have a := sub_pos.mpr u
  unfold scaleD
  positivity

include ht u hy hx h

theorem raw_weight : fullWeight r j k x t ≤
    (SeaZero.volume r y - SeaZero.volume r t) / scaleD r t y :=
  (integrated_weight r j k ht (u.le.trans hy) hx h).trans (row_bill r ht u hy j)

theorem raw_difference {R : ℝ} (hr : 0 < R)
    (hs : R*(R+2*(t-x)) ≤ scaleD r t y) :
    fullChange r j k x t ≤ (SeaZero.volume r y - SeaZero.volume r x) / (2*R) := by
  apply (integrated_change r j k ht (u.le.trans hy) hx h hr).trans
  have q := (split_iff (scaleD_pos r ht u) hr).mp hs _ _
    (sub_nonneg.mpr (volume_order r hx h (u.le.trans hy)))
    (sub_nonneg.mpr (volume_order r ht.le u.le hy))
  rw [show (SeaZero.volume r t - SeaZero.volume r x) +
      (SeaZero.volume r y - SeaZero.volume r t) =
      SeaZero.volume r y - SeaZero.volume r x by ring] at q
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (row_bill r ht u hy j)
    (add_nonneg (by positivity) (sub_nonneg.mpr h)))) q

theorem raw_balanced :
    fullChange r j k x t ≤
    (SeaZero.volume r y - SeaZero.volume r x) / (2*balance (scaleD r t y) (t-x)) := by
  obtain ⟨a,b,_⟩ := balance_spec (scaleD_pos r ht u) (sub_nonneg.mpr h)
  exact raw_difference r j k ht u hy hx h a b.le

#print axioms XuGap.SeaLocal.scaleD
#print axioms XuGap.SeaLocal.scaleD_pos
#print axioms XuGap.SeaLocal.raw_weight
#print axioms XuGap.SeaLocal.raw_difference
#print axioms XuGap.SeaLocal.raw_balanced

end XuGap.SeaLocal
