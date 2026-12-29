import MeasureBound

/-!
# Least budget for all finite disjoint families

The infimum is used only in the presence of a finite upper bound.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]


def budget (m : VectorMeasure W V) := sInf {b : ℝ | VariationBound m b}

variable {m : VectorMeasure W V} {b : ℝ}

theorem VariationBound.budget_le (h : VariationBound m b) : budget m ≤ b :=
  csInf_le ⟨0,fun _ hu => VariationBound.nonneg (m := m) hu⟩ h

theorem VariationBound.least (h : VariationBound m b) : VariationBound m (budget m) := by
  intro ι s E hE d
  apply le_csInf (show {c : ℝ | VariationBound m c}.Nonempty from ⟨b,h⟩)
  exact fun _ hu => hu s E hE d

theorem VariationBound.mono (h : VariationBound m b) {c : ℝ} (he : b ≤ c) :
    VariationBound m c :=
  fun _ _ hE d => (h _ _ hE d).trans he

#print axioms E07.Review.budget
#print axioms E07.Review.VariationBound.budget_le
#print axioms E07.Review.VariationBound.least
#print axioms E07.Review.VariationBound.mono
end E07.Review
