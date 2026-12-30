import OsCorrectionClaim

/-!
# A uniform entry error controls the whole finite quadratic form
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

theorem error : ErrorClaim := by
  intro ι i A B c ε e
  unfold quadratic
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, ‖c i‖ * (‖c j‖ * ε) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro k _
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [← mul_sub,← mul_sub,norm_mul,norm_mul,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e _ _) (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      ring

#print axioms OsReflection.error
end OsReflection
