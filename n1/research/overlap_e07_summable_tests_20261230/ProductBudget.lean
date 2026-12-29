import SimpleAction

/-!
# A product refinement spends the variation budget once
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]

theorem VariationBound.refine {ι κ : Type} {m : VectorMeasure W V} {b : ℝ}
    (h : VariationBound m b) (s : Finset ι) (t : Finset κ)
    (E : ι → Set W) (F : κ → Set W)
    (he : ∀ i ∈ s, MeasurableSet (E i)) (hf : ∀ j ∈ t, MeasurableSet (F j))
    (de : (s : Set ι).Pairwise (Function.onFun Disjoint E))
    (df : (t : Set κ).Pairwise (Function.onFun Disjoint F)) :
    ∑ i ∈ s, ∑ j ∈ t, ‖m (E i ∩ F j)‖ ≤ b := by
  rw [← Finset.sum_product']
  refine h (s ×ˢ t) (fun p => E p.1 ∩ F p.2) ?_ ?_
  · intro i hi
    obtain ⟨u,v⟩ := Finset.mem_product.mp hi
    exact (he _ u).inter (hf _ v)
  intro i hi j hj hij
  obtain ⟨u,v⟩ := Finset.mem_product.mp hi
  obtain ⟨r,q⟩ := Finset.mem_product.mp hj
  by_cases a : i.1 = j.1
  · exact (df v q fun e => hij (Prod.ext a e)).mono inter_subset_right inter_subset_right
  exact (de u r a).mono inter_subset_left inter_subset_left

theorem fibres_disjoint (f : SimpleFunc W ℂ) :
    (f.range : Set ℂ).Pairwise (Function.onFun Disjoint (fun z => f ⁻¹' {z})) := by
  intro a _ b _ h
  exact Set.disjoint_left.mpr fun x ha hb => h
    ((show f x = a from ha).symm.trans (show f x = b from hb))

theorem VariationBound.simple [NormedSpace ℂ V] {m : VectorMeasure W V} {b c : ℝ}
    (h : VariationBound m b) (f : SimpleFunc W ℂ) (hc : 0 ≤ c)
    (hf : ∀ w, ‖f w‖ ≤ c) :
    VariationBound (simpleAction m f) (c*b) := by
  intro ι s E he de
  have q := h.refine s f.range E (fun z => f ⁻¹' {z}) he
    (fun z _ => f.measurableSet_fiber z) de (fibres_disjoint f)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [simpleAction_apply m f (he i hi),Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((SimpleFunc.forall_mem_range (f := f) (p := fun z => ‖z‖ ≤ c)).mpr hf z hz) (norm_nonneg _)

#print axioms E07.Review.VariationBound.refine
#print axioms E07.Review.fibres_disjoint
#print axioms E07.Review.VariationBound.simple
end E07.Review
