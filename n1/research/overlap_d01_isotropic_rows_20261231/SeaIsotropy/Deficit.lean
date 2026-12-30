import SeaLocal.Result

/-! Scalar form of the signed resolvent difference. Removal of a positive height controls its norm. -/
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

def shear (x y a b c : ℝ) : ℝ :=
  (b-a)^2 + (((y-x)*a)^2 - 2*(b-a)*((y-x)*a)*x) * intensity x c

include ax h px py in
theorem positive_remove (hc : c ∈ spectrumRows U) (hl : 0 < c) :
    (vacuum U x).re * cost y c ≤ (vacuum U y).re * cost x c := by
  rcases (height_unit ax hc).eq_or_lt with e|e
  · subst c
    simpa [cost] using pf_mono U ax.1 ax.2.1.le h px py
  exact pf_level U ax.1 ax.2.1.le h px py hc hl e

include ax ay h px py in
theorem positive_speed (hc : c ∈ spectrumRows U) (hl : 0 < c) :
    (vacuum U x).re * intensity x c ≤ (vacuum U y).re * intensity y c := by
  simp only [intensity,← mul_div_assoc]
  rw [div_le_div_iff₀ (cost_pos ax c) (cost_pos ay c)]
  have m := mul_le_mul_of_nonneg_right (positive_remove ax h px py hc hl)
    (sub_nonneg.mpr (gap_to_one ax.1 hc))
  linarith only [m]

include ax h px py in
theorem increment_cap (hc : c ∈ spectrumRows U) (hl : 0 < c) :
    (y-x)^2 * (vacuum U x).re * intensity x c ≤
      (vacuum U y).re - (vacuum U x).re := by
  have p := positive_remove ax h px py hc hl
  rw [cost_step x y c] at p
  rw [intensity,← mul_div_assoc,div_le_iff₀ (cost_pos ax c)]
  have m := mul_le_mul_of_nonneg_right
    (show (y-x)^2 ≤ y^2-x^2 by nlinarith [mul_nonneg ax.2.1.le (sub_nonneg.mpr h)])
    (mul_nonneg px (sub_nonneg.mpr (gap_to_one ax.1 hc)))
  linarith only [p,m]

#print axioms XuGap.SeaIsotropy.shear
#print axioms XuGap.SeaIsotropy.positive_remove
#print axioms XuGap.SeaIsotropy.positive_speed
#print axioms XuGap.SeaIsotropy.increment_cap

end XuGap.SeaIsotropy
