import SeaFilter.Sandwich

/-! The response is nonnegative, vanishes at both endpoints, and dominates the same signal at mass one. -/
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

theorem bell_bounds {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 ≤ bell c ∧ bell c ≤ 1 := by
  unfold bell
  constructor
  · exact mul_nonneg (by positivity) (by nlinarith)
  · nlinarith [sq_nonneg (1-2*c^2)]

theorem magnitude_nonneg (adm : gaugeDensity β U ≠ 0) (c : ℝ) : 0 ≤ magnitude U c :=
  (mul_nonneg (by norm_num) (count_nonneg _ _)).trans (magnitude_bounds adm c).1

include h

theorem cost_pos (c : ℝ) : 0 < cost m c :=
  lt_of_lt_of_le (sq_pos_of_pos h.2.1) (cost_lower h.2.1 h.2.2 c)

theorem cost_bounds {c : ℝ} (hc : c ∈ spectrumRows U) :
    c^2 ≤ cost m c ∧ cost m c ≤ 1 := by
  have ec := height_unit h hc
  have t : 0 ≤ 1-c^2 := by nlinarith [height_nonneg hc]
  unfold cost
  constructor
  · nlinarith [mul_nonneg (sq_nonneg m) t]
  · nlinarith [mul_nonneg (show 0 ≤ 1-m^2 by nlinarith [h.2.1,h.2.2]) t]

theorem response_nonneg {c : ℝ} (hc : c ∈ spectrumRows U) : 0 ≤ response U m c := by
  apply nonneg_of_mul_nonneg_right _ (cost_pos h c)
  rw [block_formula h]
  exact mul_nonneg (bell_bounds (height_nonneg hc) (height_unit h hc)).1 (magnitude_nonneg h.1 c)

theorem response_bounds {c : ℝ} (hc : c ∈ spectrumRows U) :
    bell c * magnitude U c ≤ response U m c ∧
      response U m c ≤ 4 * (1-c^2) * magnitude U c := by
  constructor
  · rw [← block_formula h]
    exact mul_le_of_le_one_left (response_nonneg h hc) (cost_bounds h hc).2
  · apply le_of_mul_le_mul_left _ (cost_pos h c)
    rw [block_formula h]
    have t : 0 ≤ 1-c^2 := by nlinarith [height_nonneg hc,height_unit h hc]
    calc
      _ = c^2 * (4 * (1-c^2) * magnitude U c) := by unfold bell; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (cost_bounds h hc).1
        (mul_nonneg (by positivity) (magnitude_nonneg h.1 _))

theorem ends : response U m 0 = 0 ∧ response U m 1 = 0 := by
  constructor <;> apply mul_left_cancel₀ (cost_pos h _).ne' <;>
    rw [mul_zero,block_formula h] <;> norm_num [bell]

#print axioms XuGap.SeaFilter.bell_bounds
#print axioms XuGap.SeaFilter.magnitude_nonneg
#print axioms XuGap.SeaFilter.cost_pos
#print axioms XuGap.SeaFilter.cost_bounds
#print axioms XuGap.SeaFilter.response_nonneg
#print axioms XuGap.SeaFilter.response_bounds
#print axioms XuGap.SeaFilter.ends

end XuGap.SeaFilter
