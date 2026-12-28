import XuGap.BorelHeights

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Finite spectral sums with measurable marks

The sweep uses no measurable enumeration of eigenvectors. Its
pointwise stopping time is the number of distinct positive heights.
-/

open Filter Topology

variable (r : XuGap.ActualU1FiniteRegulator)

def positiveHeights (U : r.gaugeConfig) := belowSet (heights r U) 2

theorem mem_positive {U : r.gaugeConfig} {s : ℝ} :
    s ∈ positiveHeights r U ↔ s ∈ heights r U ∧ 0 < s := by
  rw [positiveHeights,belowSet,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(heights_unit r h.1).2.trans_lt one_lt_two⟩⟩

variable {M : Type} [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    {F : r.gaugeConfig → ℝ → M}

theorem measurable_partial
    (h : ∀ s : r.gaugeConfig → ℝ, Measurable s → Measurable fun U => F U (s U))
    (k : ℕ) {b : r.gaugeConfig → ℝ} (hb : Measurable b) :
    Measurable (fun U => readBelow (heights r U) (F U) k (b U)) := by
  induction k generalizing b with
  | zero =>
    simp only [readBelow]
    exact measurable_const
  | succ k ih =>
    have m := lastBelow_measurable r hb
    simp only [readBelow]
    exact Measurable.ite (measurableSet_lt measurable_const m)
      ((ih m).add (h _ m)) measurable_const

theorem measurable_positive_sum [MetricSpace M] [BorelSpace M]
    (h : ∀ s : r.gaugeConfig → ℝ, Measurable s → Measurable fun U => F U (s U)) :
    Measurable (fun U => ∑ s ∈ positiveHeights r U, F U s) := by
  let f := fun k U => readBelow (heights r U) (F U) k 2
  have m : ∀ k, Measurable (f k) := fun k => measurable_partial r h k measurable_const
  apply measurable_of_tendsto_metrizable m
  rw [tendsto_pi_nhds]
  intro U
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (positiveHeights r U).card] with k hk
  exact (readBelow_eq (heights r U) 2 (F U) k hk).symm

#print axioms XuGap.OriginalMeasure.Occupied.mem_positive
#print axioms XuGap.OriginalMeasure.Occupied.measurable_partial
#print axioms XuGap.OriginalMeasure.Occupied.measurable_positive_sum

end XuGap.OriginalMeasure.Occupied
