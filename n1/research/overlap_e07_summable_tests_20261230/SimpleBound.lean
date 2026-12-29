import ProductBudget
import SimpleDiff

/-!
# Uniform error for simple weights, independent of the measured set
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]

variable [NormedSpace ℂ V]

theorem VariationBound.simple_dist {m : VectorMeasure W V} {b c : ℝ}
    (h : VariationBound m b) (f g : SimpleFunc W ℂ) (hc : 0 ≤ c)
    (hfg : ∀ w, ‖f w - g w‖ ≤ c) (E : Set W) :
    dist (simpleAction m f E) (simpleAction m g E) ≤ c*b := by
  rw [dist_eq_norm]
  by_cases he : MeasurableSet E
  · let F := fun z => E ∩ f ⁻¹' {z}
    have d : (f.range : Set ℂ).Pairwise (Function.onFun Disjoint F) := by
      intro i hi j hj e
      exact (fibres_disjoint f hi hj e).mono inter_subset_right inter_subset_right
    have q := h.refine f.range g.range F (fun y => g ⁻¹' {y})
      (fun z _ => he.inter (f.measurableSet_fiber z)) (fun y _ => g.measurableSet_fiber y)
      d (fibres_disjoint g)
    rw [simple_diff _ _ _ he]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left q hc))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_smul]
    by_cases hn : (E ∩ f ⁻¹' {z} ∩ g ⁻¹' {y}).Nonempty
    · obtain ⟨w,⟨_,hz⟩,hy⟩ := hn
      change f w = z at hz
      change g w = y at hy
      subst z y
      exact mul_le_mul_of_nonneg_right (hfg w) (norm_nonneg _)
    · rw [Set.not_nonempty_iff_eq_empty.mp hn,m.empty,norm_zero,mul_zero]
      exact mul_nonneg hc le_rfl
  rw [(simpleAction m f).not_measurable he,(simpleAction m g).not_measurable he,
    sub_zero,norm_zero]
  exact mul_nonneg hc h.nonneg

#print axioms E07.Review.VariationBound.simple_dist
end E07.Review
