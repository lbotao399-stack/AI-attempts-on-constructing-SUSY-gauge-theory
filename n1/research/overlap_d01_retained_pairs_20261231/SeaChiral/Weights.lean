import SeaIsotropy.Result

/-! Removing a quartet gives an increasing coefficient. A second monotone factor controls the cleared propagator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
open SeaIsotropy
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

def ratioAt (U : Config n) (x c : ℝ) := (vacuum U x).re / SeaRows.cost x c

include ax in
theorem replace_pf (c : ℝ) :
    ratioAt U x c * SeaRows.cost x c = (vacuum U x).re :=
  div_mul_cancel₀ _ (cost_pos ax c).ne'

include ax px in
theorem ratio_nn (c : ℝ) : 0 ≤ ratioAt U x c :=
  div_nonneg px (cost_pos ax c).le

include ax ay h px py in
theorem ratio_mono (hc : c ∈ spectrumRows U) (l : 0 < c) :
    ratioAt U x c ≤ ratioAt U y c := by
  exact (div_le_div_iff₀ (cost_pos ax c)
    (cost_pos ay c)).mpr (positive_remove ax h px py hc l)

include ax h in
theorem cost_grows (hc : c ∈ spectrumRows U) : SeaRows.cost x c ≤ SeaRows.cost y c := by
  rw [cost_eq,cost_eq]
  exact level_mono (gap_to_one ax.1 hc) ax.2.1.le h

include ax ay h in
theorem cleared_grows (hc : c ∈ spectrumRows U) :
    SeaRows.cost x c * weight x c ≤ SeaRows.cost y c * weight y c := by
  apply le_of_sq_le_sq _ (mul_nonneg (cost_pos ay c).le (SeaLocal.weight_nonneg _ _))
  rw [mul_pow,mul_pow,SeaLocal.weight,SeaLocal.weight, Real.sq_sqrt (intensity_nonneg ax hc),
    Real.sq_sqrt (intensity_nonneg ay hc)]
  have e (z : ℝ) (hz : 0 < SeaRows.cost z c) :
      SeaRows.cost z c ^ 2 * intensity z c = SeaRows.cost z c * (1-c^2) := by
    rw [intensity]
    field_simp; ring
  rw [e x (cost_pos ax c),e y (cost_pos ay c)]
  exact mul_le_mul_of_nonneg_right (cost_grows ax h hc) (sub_nonneg.mpr (gap_to_one ax.1 hc))

#print axioms XuGap.SeaChiral.ratioAt
#print axioms XuGap.SeaChiral.replace_pf
#print axioms XuGap.SeaChiral.ratio_nn
#print axioms XuGap.SeaChiral.ratio_mono
#print axioms XuGap.SeaChiral.cost_grows
#print axioms XuGap.SeaChiral.cleared_grows

end XuGap.SeaChiral
