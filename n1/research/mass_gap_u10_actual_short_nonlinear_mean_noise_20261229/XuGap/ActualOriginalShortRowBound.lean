import XuGap.ActualOriginalShortMeanResidual
namespace XuGap
noncomputable section
open Matrix
open scoped BigOperators Matrix
variable {i j:Type} [Fintype j]
/-- Original absolute row envelope, not an ambient-coordinate
entrywise estimate multiplied by lattice volume. -/
theorem actualOriginalShortRowBound (M:Matrix i j ℝ) (v:j→ℝ)
    (C B:ℝ) (hB:0≤B) (hM:∀ k,∑ l,|M k l|≤C)
    (hv:∀ l,|v l|≤B) (k:i):
    |M.mulVec v k|≤C*B:=by
  change |∑ l,M k l*v l|≤_
  calc
    _≤∑ l,|M k l*v l|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ l,|M k l| * B:=by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv l) (abs_nonneg _)
    _=(∑ l,|M k l|)*B:=by rw [Finset.sum_mul]
    _≤C*B:=mul_le_mul_of_nonneg_right (hM k) hB
#print axioms actualOriginalShortRowBound
end
end XuGap
