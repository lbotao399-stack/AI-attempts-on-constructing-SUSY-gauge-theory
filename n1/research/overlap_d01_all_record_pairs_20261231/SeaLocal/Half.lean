import SeaLocal.Vacuum

/-! An explicit working scale at half the positive probe on every allowed lattice. -/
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
variable {x y e : ℝ} (hy : 0 < y) (hu : y ≤ 1) (budget : Budget r y e)
  (hx : 0 ≤ x) (h : x ≤ y/2)

theorem half_scale (r : FixedRegulator) (y : ℝ) :
    scaleD r (y/2) y = 3/2 * (r.geometry.n:ℝ)^4 * y^2 := by
  unfold scaleD
  ring

include hy hx in
theorem half_cap :
    ((r.geometry.n:ℝ)^2*y)*((r.geometry.n:ℝ)^2*y+2*(y/2-x)) ≤ scaleD r (y/2) y := by
  have a : (2:ℝ) ≤ r.geometry.n := by exact_mod_cast r.geometry.lower
  have b : (r.geometry.n:ℝ)^2 ≥ 2 := by nlinarith
  rw [half_scale]
  linarith only [mul_nonneg (sub_nonneg.mpr b) (mul_nonneg (sq_nonneg (r.geometry.n:ℝ))
    (sq_nonneg y)),mul_nonneg hx (mul_nonneg (sq_nonneg (r.geometry.n:ℝ)) hy.le)]

include hy hu budget hx h

theorem half_weight :
    fullWeight r j k x (y/2) / SeaZero.volume r 0 ≤
      e / (3/2 * (r.geometry.n:ℝ)^4 * y^2) := by
  rw [← half_scale]
  exact weight_bill r j k (by positivity) (by linarith) hu hx h budget

theorem half_change :
    fullChange r j k x (y/2) / SeaZero.volume r 0 ≤ e / (2*(r.geometry.n:ℝ)^2*y) := by
  have p := sites_pos r
  rw [mul_assoc 2]
  exact change_bill r j k (by positivity) (by linarith) hu hx h budget
    (by positivity) (half_cap r hy hx)

#print axioms XuGap.SeaLocal.half_scale
#print axioms XuGap.SeaLocal.half_cap
#print axioms XuGap.SeaLocal.half_weight
#print axioms XuGap.SeaLocal.half_change

end XuGap.SeaLocal
