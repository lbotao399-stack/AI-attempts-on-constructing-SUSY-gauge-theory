import Mathlib.MeasureTheory.Measure.Haar.Basic


/-! A measurable finite-dimensional linear group action is continuous.
Use the positive Haar preimage of one member of a countable cover in
the space of paired forward and inverse columns. -/
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise
namespace XuGap.SelectedSector
set_option maxHeartbeats 700000

variable {L : Type} [Group L] [TopologicalSpace L] [MeasurableSpace L]
    [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L] [SecondCountableTopology L]

theorem positive_patch {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : L → X) (hf : Measurable f) (U : L → Set X)
    (ho : ∀ g, IsOpen (U g)) (hu : ∀ g, f g ∈ U g) :
    ∃ g, (f ⁻¹' U g) / (f ⁻¹' U g) ∈ 𝓝 (1:L) := by
  obtain ⟨s,hs,he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  have h : (⋃ g ∈ s, f ⁻¹' U g) = univ := by
    rw [←preimage_iUnion₂,he]
    exact eq_univ_of_forall (fun g => mem_iUnion.mpr ⟨g,hu g⟩)
  obtain ⟨g,hg⟩ : ∃ g, 0 < haar (f ⁻¹' U g) := by
    by_contra! hn
    have h0 := (measure_biUnion_null_iff (μ:=(haar : Measure L)) hs
      (s:=fun g => f ⁻¹' U g)).mpr (fun g _ => nonpos_iff_eq_zero.mp (hn g))
    rw [h] at h0
    exact (isOpen_univ.measure_pos (haar : Measure L) univ_nonempty).ne' h0
  exact ⟨g,div_mem_nhds_one_of_haar_pos haar _ (hf (ho g).measurableSet) hg⟩

theorem continuous_patch {X Y : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    (f : L → X) (hf : Measurable f) (t : X × X → Y) (ht : Continuous t)
    (r : L → Y) (hr : ∀ g h, r (g/h) = t (f g,f h)) :
    ContinuousAt r 1 := by
  apply tendsto_def.mpr
  intro V hv
  have a (g : L) : ∃ U : Set X, IsOpen U ∧ f g ∈ U ∧ U ×ˢ U ⊆ t ⁻¹' V := by
    have hm : t ⁻¹' V ∈ 𝓝 (f g,f g) := ht.continuousAt.preimage_mem_nhds
      (by rw [←hr,div_self']; exact hv)
    obtain ⟨U,hU,W,hW,hs⟩ := mem_nhds_prod_iff.mp hm
    exact ⟨interior (U ∩ W),isOpen_interior,mem_interior_iff_mem_nhds.mpr (inter_mem hU hW),
      fun _ hp => hs ⟨(interior_subset hp.1).1,(interior_subset hp.2).2⟩⟩
  choose U ho hu hs using a
  obtain ⟨g,hg⟩ := positive_patch f hf U ho hu
  apply mem_of_superset hg
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [mem_preimage,hr]
  exact hs g ⟨hx,hy⟩

#print axioms XuGap.SelectedSector.positive_patch
#print axioms XuGap.SelectedSector.continuous_patch
end XuGap.SelectedSector
