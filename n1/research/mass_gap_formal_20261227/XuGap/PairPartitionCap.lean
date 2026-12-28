import XuGap.OverlapDetBound
import XuGap.PlaquetteCap

/-!
# Concrete common upper bound on the two vacuum partition functions

The integration is over the unconditioned probability product.
There is no factor from the underlying gauge volume.
-/

noncomputable section
open MeasureTheory
namespace XuGap

variable {n : ℕ} [NeZero n] (b : PairBoundary) (hn : Even n) (β : ℝ)

include hn in
theorem PairBoundary.vac_cap (U : BoxGauge n) :
    b.vac β U ≤ flatScale n β := by
  rw [b.vac_formula]
  apply le_trans _ (b.gauge_cap β U)
  by_cases hu : b.faceProduct β U = 0
  · rw [hu,zero_mul]
  exact mul_le_of_le_one_right (b.gauge_nonneg β U) ((b.charged hu).pf_cap hn)

include hn in
theorem PairBoundary.partition_cap : b.partition n β ≤ flatScale n β := by
  rw [b.partition_eq]
  have hi := (b.vac_continuous (n := n) β).integrable_of_hasCompactSupport
    (μ := boxHaar n) (HasCompactSupport.of_compactSpace _)
  have he := integral_mono hi (integrable_const (flatScale n β)) (b.vac_cap hn β)
  simpa using he

include hn in
theorem PairBoundary.mean_lower {f g : BoxSite n → ℝ} (hf : plusTests f g) :
    b.numerator β f g / flatScale n β ≤ b.pairMean β f g :=
  div_le_div_of_nonneg_left (b.numerator_nonneg hn β hf) (b.partition_pos hn β)
    (b.partition_cap hn β)

end XuGap

#print axioms XuGap.PairBoundary.vac_cap
#print axioms XuGap.PairBoundary.partition_cap
#print axioms XuGap.PairBoundary.mean_lower
