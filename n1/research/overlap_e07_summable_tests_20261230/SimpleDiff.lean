import SimpleAction

/-!
# Simple multipliers evaluated on a common partition
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]

variable [NormedSpace ℂ V]

theorem simple_refine (m : VectorMeasure W V) (f g : SimpleFunc W ℂ)
    {E : Set W} (he : MeasurableSet E) :
    simpleAction m f E =
      ∑ z ∈ f.range, ∑ y ∈ g.range, z • m (E ∩ f ⁻¹' {z} ∩ g ⁻¹' {y}) := by
  rw [simpleAction_apply m f he]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.smul_sum, sum_fibres m g (he.inter (f.measurableSet_fiber z))]

theorem simple_diff (m : VectorMeasure W V) (f g : SimpleFunc W ℂ)
    {E : Set W} (he : MeasurableSet E) :
    simpleAction m f E - simpleAction m g E =
      ∑ z ∈ f.range, ∑ y ∈ g.range, (z-y) • m (E ∩ f ⁻¹' {z} ∩ g ⁻¹' {y}) := by
  rw [simple_refine m f g he,simple_refine m g f he,Finset.sum_comm (s := g.range),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sub_smul,Set.inter_right_comm E (g ⁻¹' {y})]

#print axioms E07.Review.simple_refine
#print axioms E07.Review.simple_diff
end E07.Review
