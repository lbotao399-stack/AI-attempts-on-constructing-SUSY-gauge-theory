import SeaChiral.Upper
import SeaChiral.Length

/-! Control the mass path at positive and vanishing singular heights by the same two endpoint quantities. -/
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

theorem weight_null {m : ℝ} (hm : 0 < m) : SeaLocal.weight m 0 = 1 / m := by
  simp only [SeaLocal.weight,intensity,show SeaRows.cost m 0 = m^2 by simp [SeaRows.cost],
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hm.le]

include ax ay h px py in
theorem path_span (hc : c ∈ spectrumRows U) :
    pathCost U y y c - pathCost U y x c ≤
      ((vacuum U y).re - (vacuum U x).re) * SeaLocal.weight y c +
      (y-x) * ((vacuum U y).re * intensity y c) := by
  by_cases e : c = 0
  · subst c
    simp only [pathCost,if_pos rfl,weight_null ay.2.1]
    rw [← mul_div_assoc,mul_one,sub_div]
    apply le_add_of_le_of_nonneg
    · exact sub_le_sub_left (div_le_div_of_nonneg_left px ax.2.1 h) _
    exact mul_nonneg (sub_nonneg.mpr h) (mul_nonneg py (intensity_nonneg ay hc))
  simp only [pathCost,if_neg e]
  exact rise_upper ax ay h px hc

#print axioms XuGap.SeaChiral.weight_null
#print axioms XuGap.SeaChiral.path_span

end XuGap.SeaChiral
