import XuGap.OriginalBorel
import XuGap.SupportedHeight

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The exact finite spectrum on the gauge support

A height is included once, independently of its multiplicity.
The off-support convention is the empty spectrum.
-/

variable (r : XuGap.ActualU1FiniteRegulator) {U : r.gaugeConfig}

open Classical in
def heights (U : r.gaugeConfig) : Finset ℝ :=
  if h : gaugeDensity r.beta U ≠ 0 then
    (original_resolution h).choose.filter fun s => atom U s ≠ 0
  else ∅

theorem heights_resolve (ha : gaugeDensity r.beta U ≠ 0) : Resolves U (heights r U) := by
  rw [heights,dif_pos ha]
  have p := (original_resolution ha).choose_spec
  refine ⟨fun s hs => p.1 s (mem_filter.mp hs).1,?_⟩
  refine Eq.trans (sum_subset (filter_subset _ _) ?_) p.2
  intro s hs h
  by_contra hz
  exact h (mem_filter.mpr ⟨hs,hz⟩)

theorem mem_heights (s : ℝ) :
    s ∈ heights r U ↔ gaugeDensity r.beta U ≠ 0 ∧ atom U s ≠ 0 := by
  by_cases ha : gaugeDensity r.beta U ≠ 0
  · rw [heights,dif_pos ha,mem_filter]
    exact ⟨fun h => ⟨ha,h.2⟩,fun h =>
      ⟨by
        by_contra d
        exact h.2 (outside_resolution ha (original_resolution ha).choose_spec d),h.2⟩⟩
  · simp [heights,ha]

theorem heights_det (s : ℝ) :
    s ∈ heights r U ↔ gaugeDensity r.beta U ≠ 0 ∧
      (gramExtension r U - (s:ℂ) • 1).det = 0 := by
  rw [mem_heights]
  by_cases ha : gaugeDensity r.beta U ≠ 0
  · rw [gram_extension_eq r ha,atom_root ha]
  · simp [ha]

theorem heights_unit {s : ℝ} (h : s ∈ heights r U) : 0 ≤ s ∧ s ≤ 1 := by
  obtain ⟨a,b⟩ := (mem_heights r s).mp h
  exact atom_range a b

theorem off_heights (h : gaugeDensity r.beta U = 0) : heights r U = ∅ := by
  simp [heights,h]

#print axioms XuGap.OriginalMeasure.Occupied.heights_resolve
#print axioms XuGap.OriginalMeasure.Occupied.mem_heights
#print axioms XuGap.OriginalMeasure.Occupied.heights_det
#print axioms XuGap.OriginalMeasure.Occupied.heights_unit
#print axioms XuGap.OriginalMeasure.Occupied.off_heights

end XuGap.OriginalMeasure.Occupied
