import XuGap.BorelSweep

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Borel summation with the exact zero eigenspace included once
-/

variable (r : XuGap.ActualU1FiniteRegulator)

theorem atom_origin_set :
    MeasurableSet {U : r.gaugeConfig | (0:ℝ) ∈ heights r U} := by
  simp only [heights_det,Complex.ofReal_zero,zero_smul,sub_zero]
  exact (active_measurable r).inter
    (isClosed_eq (gram_extension_continuous r).matrix_det continuous_const).measurableSet

theorem positive_erase (U : r.gaugeConfig) :
    positiveHeights r U = (heights r U).erase 0 := by
  ext s
  rw [mem_positive,mem_erase]
  exact ⟨fun h => ⟨h.2.ne',h.1⟩,
    fun h => ⟨h.2,lt_of_le_of_ne (heights_unit r h.2).1 (Ne.symm h.1)⟩⟩

theorem total_with_origin {M : Type} [AddCommMonoid M] (U : r.gaugeConfig) (F : ℝ → M) :
    ∑ s ∈ heights r U, F s =
      ∑ s ∈ positiveHeights r U, F s + if 0 ∈ heights r U then F 0 else 0 := by
  rw [positive_erase]
  split
  · next h => exact (sum_erase_add _ F h).symm
  · next h => rw [erase_eq_of_not_mem h,add_zero]

theorem measurable_height_sum {M : Type} [AddCommMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] [MetricSpace M] [BorelSpace M] {F : r.gaugeConfig → ℝ → M}
    (h : ∀ s : r.gaugeConfig → ℝ, Measurable s → Measurable fun U => F U (s U)) :
    Measurable (fun U => ∑ s ∈ heights r U, F U s) := by
  simp only [total_with_origin]
  exact (measurable_positive_sum r h).add
    (Measurable.ite (atom_origin_set r) (h _ measurable_const) measurable_const)

#print axioms XuGap.OriginalMeasure.Occupied.atom_origin_set
#print axioms XuGap.OriginalMeasure.Occupied.positive_erase
#print axioms XuGap.OriginalMeasure.Occupied.total_with_origin
#print axioms XuGap.OriginalMeasure.Occupied.measurable_height_sum

end XuGap.OriginalMeasure.Occupied
