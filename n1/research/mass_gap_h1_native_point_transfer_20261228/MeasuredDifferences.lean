import D4Bridge.PhysicalStress

/-! Continuity at the identity for an orbit recovered from two
measurable records by a continuous difference formula. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open TopologicalSpace MeasureTheory.Measure
open scoped Pointwise
variable {G X Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y]
theorem measurable_difference {p : G → X} {L : X × X → Y} {f : G → Y}
    (hp : Measurable p) (hc : Continuous L)
    (H : ∀ a b, L (p a,p b) = f (a/b)) : ContinuousAt f 1 := by
  intro s hs
  have h (a : G) : ∃ u : Set X, IsOpen u ∧ p a ∈ u ∧ u ×ˢ u ⊆ L ⁻¹' s := by
    have hn : s ∈ 𝓝 (L (p a,p a)) := by rw [H,div_self']; exact hs
    obtain ⟨u,v,hu,ha,hv,hb,hsub⟩ := mem_nhds_prod_iff'.1 (hc.continuousAt hn)
    exact ⟨u ∩ v,hu.inter hv,⟨ha,hb⟩,fun x hx => hsub ⟨hx.1.1,hx.2.2⟩⟩
  choose u ho hu hf using h
  obtain ⟨t,ht,ht'⟩ := isOpen_iUnion_countable u ho
  let μ : Measure G := haar
  obtain ⟨a,ha⟩ : ∃ a, 0 < μ (p ⁻¹' u a) := by
    by_contra hno
    have hz : μ (⋃ a ∈ t, p ⁻¹' u a) = 0 :=
      (measure_biUnion_null_iff ht).2 fun a _ => le_zero_iff.mp (le_of_not_gt fun he => hno ⟨a,he⟩)
    have he : (⋃ a ∈ t, p ⁻¹' u a) = univ := by
      rw [← preimage_iUnion₂,ht']
      exact eq_univ_of_forall fun a => mem_iUnion.mpr ⟨a,hu a⟩
    rw [he] at hz
    exact (ne_of_gt (measure_univ_pos.mpr (NeZero.ne μ))) hz
  change f ⁻¹' s ∈ 𝓝 (1:G)
  refine mem_of_superset (div_mem_nhds_one_of_haar_pos μ _ (hp (ho a).measurableSet) ha) ?_
  rintro z ⟨b,hb,c,hc',rfl⟩
  change f (b/c) ∈ s
  rw [← H]
  exact hf a ⟨hb,hc'⟩

#print axioms XuGap.NativeSchwartz.measurable_difference
end XuGap.NativeSchwartz
