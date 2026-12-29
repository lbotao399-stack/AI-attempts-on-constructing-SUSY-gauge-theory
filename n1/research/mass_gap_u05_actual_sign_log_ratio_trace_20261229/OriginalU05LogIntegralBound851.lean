import XuGap.OriginalU05LogPositiveEdge851
open Set MeasureTheory Filter Topology
namespace XuGap.NativeSchwartz
theorem originalU05LogIntegralBound851 (g : ℝ → ℝ) (A B a x : ℝ)
    (hA : A ≤ a) (hax : a ≤ x) (hB : x ≤ B)
    (hi : IntervalIntegrable g volume A B) :
    |∫ y in a..x, g y| ≤ ∫ y in A..B, |g y| :=
  (intervalIntegral.abs_integral_le_integral_abs hax).trans
    (intervalIntegral.integral_mono_interval hA hax hB
      (Eventually.of_forall fun y=>abs_nonneg (g y)) hi.abs)
theorem originalU05LogPositiveEdgeFromL1851 (r g : ℝ → ℝ) (A B a b : ℝ)
    (hab : a < b) (hA : A ≤ a) (hB : b ≤ B) (hV : ContinuousAt r b)
    (hr : ∀ x ∈ Ico a b, 0 < r x)
    (hc : ∀ x ∈ Ico a b, ContinuousAt r x)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt (fun y => Real.log (r y)) (g x) x)
    (hi : IntervalIntegrable g volume A B) :
    0 < r b := by
  refine originalU05LogPositiveEdge851 r g a b (∫ y in A..B, |g y|) hab hV hr hc hd ?_ ?_
  · intro x hx
    exact hi.mono_set (by
      rw [uIcc_of_le (hA.trans (hab.le.trans hB)),uIcc_of_le hx.1]
      exact Icc_subset_Icc hA (hx.2.le.trans hB))
  · intro x hx
    exact originalU05LogIntegralBound851 g A B a x hA hx.1 (hx.2.le.trans hB) hi
#print axioms originalU05LogIntegralBound851
#print axioms originalU05LogPositiveEdgeFromL1851
end XuGap.NativeSchwartz
