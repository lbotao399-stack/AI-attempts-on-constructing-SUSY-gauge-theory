import XuGap.WardDeflatedSampled
import XuGap.WardDeflatedConfidence
import XuGap.WardDefectObserved

/-!
# Use the sampled price on the original index and the sharp low population
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

attribute [local instance] slot_nonzero

variable (r : XuGap.ActualU1FiniteRegulator) (m b : ℝ)

variable (hm : 0 < m) (hu : m ≤ 1)

include hm hu

theorem index_bound (hb : 0 < b) (hmb : m/b ≤ 1/4) :
    (∫ U, (indexValue r U:ℝ)^2 ∂law r m) ≤
      16 * (m/b)^2 * pathMean r m b + 4 * pairProbability r m := by
  apply (second_moment r m 2 hm (by decide) hb hmb).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sample_lower r m b hm hu) (by positivity)) _

theorem normalized_far (hb : 0 < b) (hmb : m/b ≤ 1/4) (a : ℝ)
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U) :
    a^2 / (2*m^2) * (∫ U, (indexValue r U:ℝ)^2 ∂law r m) ≤
      8 * (a/b)^2 * pathMean r m b := by
  apply (untwisted_term r m 2 hm (by decide) hb hmb a h).trans
  exact mul_le_mul_of_nonneg_left (sample_lower r m b hm hu) (by positivity)

theorem sharp_low {h : ℝ} (hb : 0 < b) (hh : 0 < h) (hle : h/b ≤ 1/4) :
    (∫ U, counted r m 4 2 h U ∂law r m) ≤ 16 * (h/b)^2 * pathMean r m b := by
  have h₁ := four_low r m 2 hm (by decide) hh hb hle
  rw [mul_div_assoc] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (sample_lower r m b hm hu) (by positivity))

theorem actual_trial (U : r.gaugeConfig) (hg : gaugeDensity r.beta U ≠ 0)
    (p : Path (Fin (slotCount r.geometry.n)) 16)
    (h : record (lifted m b U) 16 p ≤ totalThrough (levels (lifted m b U)) 16 * 51^8) :
    reference (kernel U m) 2 16 b ≤ estimate (lifted m b U) 16 p * ‖vacuum U m‖ ∧
    estimate (lifted m b U) 16 p * ‖vacuum U m‖ ≤ 51 * reference (kernel U m) 2 16 b := by
  rw [on_gauge r.beta m hm hu b U hg] at h ⊢
  rw [← zero_pressure r.beta U m hg (by decide : 0 < 2)]
  exact path_interval _ (positive_level _ _ hm hu _ hg) b _ _ _ (by norm_num) h

#print axioms XuGap.WardDeflated.index_bound
#print axioms XuGap.WardDeflated.normalized_far
#print axioms XuGap.WardDeflated.sharp_low
#print axioms XuGap.WardDeflated.actual_trial

end XuGap.WardDeflated
