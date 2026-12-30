import SeaLocal.Common

/-! An arbitrary bounded full-record observable, a low-height window and the zero height alone. -/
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

include hy hu budget hx h

theorem bounded_change {q : Spectator (bare r)} (hq : Measurable q) (bq : ∀ z, ‖q z‖ ≤ 1) :
    ‖original r j k (y/2) q - original r j k x q‖ ≤ e / (2*(r.geometry.n:ℝ)^2*y) := by
  rw [common_difference]
  exact (div_le_div_of_nonneg_right (test_change r j k x (y/2) hq bq) (volume_pos r).le).trans
    (half_change r j k hy hu budget hx h)

theorem low_test {q : Spectator (bare r)} {d : ℝ}
    (hd : d^2 < 1) (hq : restricted r d q) :
    ‖original r j k x q‖ ≤ reach (y/2) d * (e / (3/2 * (r.geometry.n:ℝ)^4 * y^2)) := by
  have a : 0 < y/2 := by positivity
  have u : y/2 ≤ 1 := by linarith
  rw [common_norm]
  apply le_trans (div_le_div_of_nonneg_right
    (weight_test r j k a u x (restricted_rate a u hd hq)) (volume_pos r).le)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (half_weight r j k hy hu budget hx h) (Real.sqrt_nonneg _)

theorem kernel_test {q : Spectator (bare r)} (hq : restricted r 0 q) :
    ‖original r j k x q‖ ≤ e / (3 * (r.geometry.n:ℝ)^4 * y) := by
  have a := low_test r j k hy hu budget hx h (by norm_num) hq
  rw [reach_zero (by positivity)] at a
  apply a.trans_eq
  have hn := sites_pos r
  field_simp
  ring

#print axioms XuGap.SeaLocal.bounded_change
#print axioms XuGap.SeaLocal.low_test
#print axioms XuGap.SeaLocal.kernel_test

end XuGap.SeaLocal
