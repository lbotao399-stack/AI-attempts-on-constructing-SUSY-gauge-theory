import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Testing the image of a whole set in a closed set is measurable

The countable dense subset is chosen inside the source set.
-/
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
namespace XuGap
variable {G X : Type*} [MeasurableSpace G] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

theorem measurable_image_test (A : G → X → X)
    (hc : ∀ g, Continuous (A g)) (hm : ∀ x, Measurable fun g => A g x)
    (U : Set X) {K : Set X} (hk : IsClosed K) :
    MeasurableSet {g | ∀ x ∈ U, A g x ∈ K} := by
  obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense U
  haveI := hs.to_subtype
  have h : {g | ∀ x ∈ U, A g x ∈ K} =
      ⋂ u : s, {g | A g u.val.val ∈ K} := by
    ext g
    rw [mem_iInter]
    constructor
    · intro e u
      exact e _ u.val.property
    · intro e x hx
      have hsub : s ⊆ (fun y : U => A g y.val) ⁻¹' K := fun u hu => e ⟨u,hu⟩
      exact closure_minimal hsub (hk.preimage ((hc g).comp continuous_subtype_val))
        (hd (⟨x,hx⟩ : U))
  rw [h]
  exact MeasurableSet.iInter fun u => (hm _) hk.measurableSet

#print axioms XuGap.measurable_image_test

end XuGap
