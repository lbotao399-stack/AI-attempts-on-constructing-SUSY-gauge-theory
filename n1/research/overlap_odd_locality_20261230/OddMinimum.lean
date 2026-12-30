import BalanceMixed

/-!
# Nearest point in a closed convex orbit hull
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set
theorem min_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (ne : K.Nonempty) (c : IsClosed K) (k : Convex ℝ K) :
    ∃ v ∈ K, ∀ w ∈ K, ‖w‖ = ‖v‖ → w = v := by
  obtain ⟨v,hv,m⟩ := exists_norm_eq_iInf_of_complete_convex ne c.isComplete k (0 : E)
  refine ⟨v,hv,fun w hw eq => ?_⟩
  have n := (norm_eq_iInf_iff_real_inner_le_zero k hv).mp m _ hw
  simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at n
  have h := norm_sub_sq_real w v
  rw [real_inner_comm v w] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [eq] at h
  exact le_antisymm (by linarith) (sq_nonneg _)

theorem orbit_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) {S : Set E} (h : ∀ u ∈ S, A u ∈ S) :
    ∀ v ∈ closure (convexHull ℝ S), A v ∈ closure (convexHull ℝ S) := by
  let K := closure (convexHull ℝ S)
  have hA : Convex ℝ (A ⁻¹' K) := (convex_convexHull ℝ S).closure.linear_preimage A.toLinearMap
  have i : S ⊆ A ⁻¹' K := fun u hu => subset_closure (subset_convexHull ℝ S (h u hu))
  exact fun _ hv => closure_minimal (convexHull_min i hA)
    (isClosed_closure.preimage A.continuous) hv

#print axioms OddLocal.min_point
#print axioms OddLocal.orbit_image
end OddLocal
