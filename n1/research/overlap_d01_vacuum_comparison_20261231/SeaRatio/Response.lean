import SeaRatio.Quartet

/-! The projected response per unit vacuum decreases while the response before normalization increases. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y : ℝ}
  (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
  (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)
include ax ay h

theorem response_decreasing {c : ℝ} (hc : c ∈ spectrumRows U) :
    SeaFilter.response U y c ≤ SeaFilter.response U x c := by
  apply le_of_mul_le_mul_left _ (cost_pos ax c)
  have hh : cost x c ≤ cost y c := by
    rw [cost_eq,cost_eq]
    exact level_mono (by nlinarith [height_nonneg hc,height_unit ax hc]) ax.2.1.le h
  calc
    _ ≤ cost y c * SeaFilter.response U y c :=
      mul_le_mul_of_nonneg_right hh (response_nonneg ay hc)
    _ = _ := by rw [block_formula ay,block_formula ax]

include px py

theorem undivided_increasing {c : ℝ} (hc : c ∈ spectrumRows U) :
    (vacuum U x).re * SeaFilter.response U x c ≤
      (vacuum U y).re * SeaFilter.response U y c := by
  rcases (height_nonneg hc).eq_or_lt with h₀|h₀
  · rw [← h₀,(ends ax).1,(ends ay).1,mul_zero,mul_zero]
  rcases (height_unit ax hc).eq_or_lt with h₁|h₁
  · rw [h₁,(ends ax).2,(ends ay).2,mul_zero,mul_zero]
  have e : cost x c * SeaFilter.response U x c =
      cost y c * SeaFilter.response U y c := by rw [block_formula ax,block_formula ay]
  apply le_of_mul_le_mul_left _ (cost_pos ax c)
  rw [mul_left_comm (cost x c) (vacuum U x).re,e,← mul_assoc,← mul_assoc,
    mul_comm (cost x c) (vacuum U y).re]
  exact mul_le_mul_of_nonneg_right (pf_level U ax.1 ax.2.1.le h px py hc h₀ h₁)
    (response_nonneg ay hc)

theorem gain_ceiling {c : ℝ} (hc : c ∈ spectrumRows U) :
    (vacuum U y).re * SeaFilter.response U y c -
    (vacuum U x).re * SeaFilter.response U x c ≤
    ((vacuum U y).re - (vacuum U x).re) * (4 * (1-c^2) * magnitude U c) := by
  calc
    _ ≤ ((vacuum U y).re - (vacuum U x).re) * SeaFilter.response U y c := by
      rw [sub_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (response_decreasing ax ay h hc) px) _
    _ ≤ _ := mul_le_mul_of_nonneg_left (response_bounds ay hc).2
      (sub_nonneg.mpr (pf_mono U ax.1 ax.2.1.le h px py))

#print axioms XuGap.SeaRatio.response_decreasing
#print axioms XuGap.SeaRatio.undivided_increasing
#print axioms XuGap.SeaRatio.gain_ceiling

end XuGap.SeaRatio
