import SeaIsotropy.Deficit

/-! The loss on any interior subinterval is controlled by one common endpoint on positive heights. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
open SeaLocal
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)
variable {t : ℝ} (atop : Active β U t) (ht : y ≤ t) (pt : 0 ≤ (vacuum U t).re)

include ax h px py in
theorem shear_cap (hc : c ∈ spectrumRows U) (hl : 0 < c) :
    shear x y (vacuum U x).re (vacuum U y).re c ≤
    ((vacuum U y).re - (vacuum U x).re) * (vacuum U y).re := by
  have d := sub_nonneg.mpr (pf_mono U ax.1 ax.2.1.le h px py)
  have m := mul_le_mul_of_nonneg_right (increment_cap ax h px py hc hl) px
  have a := ax.2.1
  have b := intensity_nonneg ax hc
  have z := sub_nonneg.mpr h
  have e : 0 ≤ ((vacuum U y).re - (vacuum U x).re) *
      ((y-x)*(vacuum U x).re) * x * intensity x c := by positivity
  unfold shear
  linarith only [m,e]

include ax ay h px py atop ht pt in
theorem interior_cap (hc : c ∈ spectrumRows U) (hl : 0 < c) :
    shear x y (vacuum U x).re (vacuum U y).re c * intensity y c ≤
      ((vacuum U t).re - (vacuum U x).re) * (vacuum U t).re * intensity t c := by
  have m := pf_mono U ay.1 ay.2.1.le ht py pt
  apply le_trans (mul_le_mul_of_nonneg_right (shear_cap ax h px py hc hl)
    (intensity_nonneg ay hc))
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul (sub_le_sub_right m _) (positive_speed ay atop ht py pt hc hl)
    (mul_nonneg py (intensity_nonneg ay hc))
    (sub_nonneg.mpr ((pf_mono U ax.1 ax.2.1.le h px py).trans m))

#print axioms XuGap.SeaIsotropy.shear_cap
#print axioms XuGap.SeaIsotropy.interior_cap

end XuGap.SeaIsotropy
