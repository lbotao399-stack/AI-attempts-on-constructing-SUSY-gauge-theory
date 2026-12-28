import XuGap.PositivePatch
import XuGap.MeasurablePatch

/-!
# Orbit continuity of measurable actions on second countable regular spaces

Find a positive-measure set carrying the same basic neighborhood of
the inverse image of the point into a prescribed closed neighborhood.
Steinhaus turns this information into continuity at the identity.
-/
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped Pointwise
namespace XuGap
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
variable {X : Type*} [TopologicalSpace X] [RegularSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (A : G → X → X) (ha : ∀ g, Continuous (A g))
    (hm : ∀ x, Measurable fun g => A g x) (hu : ∀ x, A 1 x = x)
    (hp : ∀ g h x, A (g*h) x = A g (A h x))


include ha hm hu hp in
theorem action_near_one (x : X) :
    Tendsto (fun g => A g x) (𝓝 1) (𝓝 x) := by
  rw [tendsto_def]
  intro V hV
  obtain ⟨K,hK,hc,hs⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨b,hb,_,ht⟩ := TopologicalSpace.exists_countable_basis X
  haveI := hb.to_subtype
  let C := fun i : b => {g : G | A g⁻¹ x ∈ i.val} ∩ {g | ∀ u ∈ i.val, A g u ∈ K}
  have m (i : b) : MeasurableSet (C i) :=
    (((hm x).comp measurable_inv) (ht.isOpen i.property).measurableSet).inter
      (measurable_image_test A ha hm _ hc)
  have c (g : G) : ∃ i, g ∈ C i := by
    have hg : A g ⁻¹' K ∈ 𝓝 (A g⁻¹ x) :=
      (ha g).continuousAt.preimage_mem_nhds (by rwa [← hp,mul_inv_cancel,hu])
    obtain ⟨i,hi,hy,hk⟩ := ht.mem_nhds_iff.mp hg
    exact ⟨⟨i,hi⟩,hy,fun _ h => hk h⟩
  obtain ⟨i,hi⟩ := positive_patch C m c
  refine mem_of_superset hi ?_
  intro g hg
  obtain ⟨a,ha',d,hd,rfl⟩ := Set.mem_div.mp hg
  change A (a / d) x ∈ V
  rw [div_eq_mul_inv,hp]
  exact hs (ha'.2 _ hd.1)

include ha hm hu hp in
theorem measurable_action_continuous (x : X) : Continuous (fun g => A g x) := by
  rw [continuous_iff_continuousAt]
  intro g
  have k : Tendsto (fun u : G => u * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_id.mul (continuous_const (y := g⁻¹))).tendsto g
  refine ((action_near_one A ha hm hu hp (A g x)).comp k).congr' (Eventually.of_forall fun u => ?_)
  simp only [Function.comp_apply,← hp,inv_mul_cancel_right]

#print axioms XuGap.action_near_one
#print axioms XuGap.measurable_action_continuous

end XuGap
