import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The quotients of one cell in a countable measurable cover fill a neighborhood
-/
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped Pointwise
namespace XuGap
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]


theorem positive_patch {ι : Type*} [Countable ι] (A : ι → Set G)
    (hc : ∀ i, MeasurableSet (A i)) (h : ∀ g, ∃ i, g ∈ A i) :
    ∃ i, A i / A i ∈ 𝓝 (1:G) := by
  have hu : (⋃ i, A i) = univ := eq_univ_iff_forall.mpr fun g => mem_iUnion.mpr (h g)
  have e : ∃ i, 0 < Measure.haar (A i) := by
    by_contra! hn
    have h0 : Measure.haar (⋃ i, A i) = 0 :=
      measure_iUnion_null_iff.mpr fun i => nonpos_iff_eq_zero.mp (hn i)
    rw [hu] at h0
    exact (Measure.measure_univ_pos.mpr (NeZero.ne Measure.haar)).ne' h0
  obtain ⟨i,hi⟩ := e
  exact ⟨i,Measure.div_mem_nhds_one_of_haar_pos Measure.haar _ (hc i) hi⟩

#print axioms XuGap.positive_patch

end XuGap
