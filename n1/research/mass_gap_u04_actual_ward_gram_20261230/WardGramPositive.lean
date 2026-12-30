import XuGap.WardGramIncrement
import XuGap.WardGramWeight

/-!
# A nonzero positive reference partition,
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {n : ℕ} [NeZero n] (β m : ℝ) (p : ℕ) {a : ℝ}

theorem comparison_pos (ha : 0 < a) : 0 < comparison β m p a n := by
  haveI := links_probability n
  haveI := links_full n
  have h : 0 < density β m p a (1 : Config n) :=
    mul_pos (density_at_one n β) (pressure_pos _ p ha)
  exact (density_continuous β m p a).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (density_nn _ _ _ _) h.ne'

#print axioms XuGap.WardGram.comparison_pos

end XuGap.WardGram
