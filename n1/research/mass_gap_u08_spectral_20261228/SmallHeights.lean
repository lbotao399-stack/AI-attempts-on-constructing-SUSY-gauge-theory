import XuGap.CenteredVariation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The punctured square-height window and its gauge flag

The exact kernel does not enter this flag. Its coefficient remains
a separate, measurable term in the total variation.
-/

open Filter Topology MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator)

def nearFlag (d : ℝ) : Set r.gaugeConfig := {U | 0 < lastBelow (heights r U) d}

theorem near_measurable (d : ℝ) : MeasurableSet (nearFlag r d) :=
  measurableSet_lt measurable_const (lastBelow_measurable r measurable_const)

theorem near_iff (d : ℝ) (U : r.gaugeConfig) :
    U ∈ nearFlag r d ↔ ∃ s ∈ heights r U, 0 < s ∧ s < d := by
  constructor
  · intro h
    obtain ⟨p,q⟩ := mem_filter.mp (lastBelow_mem (heights r U) d h)
    exact ⟨_,p,q⟩
  · rintro ⟨s,p,h,t⟩
    exact h.trans_le (le_lastBelow _ _ (mem_filter.mpr ⟨p,h,t⟩))

theorem near_empty_eventually (U : r.gaugeConfig) :
    ∀ᶠ d : ℝ in 𝓝 0, U ∉ nearFlag r d := by
  have h : ∀ᶠ d : ℝ in 𝓝 0, ∀ s ∈ positiveHeights r U, d < s :=
    (positiveHeights r U).eventually_all.mpr fun s p =>
      gt_mem_nhds (mem_positive r |>.mp p).2
  filter_upwards [h] with d hd
  intro a
  obtain ⟨s,p,q,t⟩ := (near_iff r d U).mp a
  exact lt_asymm t (hd s ((mem_positive r).mpr ⟨p,q⟩))

def smallVariation (W : Family r) (x : SourceRow r) (l : List (Test r.slots))
    (d : ℝ) (U : r.gaugeConfig) :=
  ∑ s ∈ belowSet (heights r U) d, ‖readingAt r W x l U s‖

theorem small_nonneg (W : Family r) (x : SourceRow r) (l : List (Test r.slots))
    (d : ℝ) (U : r.gaugeConfig) : 0 ≤ smallVariation r W x l d U :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem small_measurable {W : Family r} (hW : FiniteReading r (weighted r W))
    {x : SourceRow r} (hx : Measurable x) (l : List (Test r.slots)) (d : ℝ) :
    Measurable (smallVariation r W x l d) := by
  unfold smallVariation belowSet
  simp only [sum_filter]
  apply measurable_height_sum
  intro s hs
  exact Measurable.ite ((measurableSet_lt measurable_const hs).inter
    (measurableSet_lt hs measurable_const)) (reading_measurable r hW hx l hs).norm
      measurable_const

theorem small_support (W : Family r) (x : SourceRow r) (l : List (Test r.slots))
    (d : ℝ) (U : r.gaugeConfig) :
    smallVariation r W x l d U ≤ (nearFlag r d).indicator (variation r W x l) U := by
  by_cases h : U ∈ nearFlag r d
  · rw [Set.indicator_of_mem h,smallVariation,variation]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _
  · rw [Set.indicator_of_not_mem h,smallVariation,below_empty _ _ h,sum_empty]

#print axioms XuGap.OriginalMeasure.Occupied.near_measurable
#print axioms XuGap.OriginalMeasure.Occupied.near_iff
#print axioms XuGap.OriginalMeasure.Occupied.near_empty_eventually
#print axioms XuGap.OriginalMeasure.Occupied.small_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.small_measurable
#print axioms XuGap.OriginalMeasure.Occupied.small_support

end XuGap.OriginalMeasure.Occupied
