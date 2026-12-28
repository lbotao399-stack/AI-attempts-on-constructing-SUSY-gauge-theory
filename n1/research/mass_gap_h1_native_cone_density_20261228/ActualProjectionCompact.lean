import XuGap.ActualProjectionCut
noncomputable section
open Set Metric
open scoped SchwartzMap
namespace XuGap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualProjectionCut_compactProjected (P : Momentum →L[ℝ] E) (n : ℕ) (f : 𝓢(Momentum,ℂ)) :
    ∃ K : Set E, IsCompact K ∧ Function.support ⇑(actualProjectionCut P n f) ⊆ P ⁻¹' K := by
  refine ⟨closedBall 0 (2*((n:ℝ)+1)*(1+‖P‖)),isCompact_closedBall _ _,fun x hx => ?_⟩
  exact ball_subset_closedBall ((actualProjectionCut_support P n f hx).2)

#print axioms XuGap.actualProjectionCut_compactProjected
end XuGap
