import WeightExists
import LeastBudget
import SeriesMeasure

/-!
# Integration and summation for countably many measured modes

The sum is characterized set by set. Absolute convergence uses the
variation budget, and the output is itself a countably additive measure.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]


variable [NormedSpace ℂ V] {ι : Type}

/-- One reading, defined without a reference measure. -/
def WeightedSum (m : ι → VectorMeasure W V) (cost : ι → ℝ) (f : ι → W → ℂ)
    (g : VectorMeasure W V) : Prop :=
  ∃ a : ι → VectorMeasure W V, (∀ i, HasWeight (m i) (f i) (a i) (cost i)) ∧
    ∀ E, Summable (fun i => ‖a i E‖) ∧ HasSum (fun i => a i E) (g E)

theorem WeightedSum.unique {m : ι → VectorMeasure W V} {c d : ι → ℝ}
    {f : ι → W → ℂ} {g k : VectorMeasure W V} {M : ι → ℝ}
    (hg : WeightedSum m c f g) (hk : WeightedSum m d f k)
    (hf : ∀ i, Measurable (f i)) (h : ∀ i w, ‖f i w‖ ≤ M i) : g = k := by
  obtain ⟨a,ha,sa⟩ := hg
  obtain ⟨l,hl,sl⟩ := hk
  have eq : a = l := funext fun i => (ha i).unique (hl i) (hf i) (h i)
  subst l
  ext E
  exact (sa E).2.unique (sl E).2

theorem weighted_sum [CompleteSpace V] {m : ι → VectorMeasure W V} {c d : ι → ℝ}
    {f : ι → W → ℂ} (hm : ∀ i, VariationBound (m i) (c i))
    (hf : ∀ i, Measurable (f i)) (hd : ∀ i, 0 ≤ d i)
    (h : ∀ i w, ‖f i w‖ ≤ d i) (hs : Summable (fun i => d i * c i)) :
    ∃ g : VectorMeasure W V, WeightedSum m c f g ∧ VariationBound g (∑' i, d i * c i) := by
  choose a ha hq using fun i => weight_exists (hm i) (hf i) (hd i) (h i)
  obtain ⟨g,hg,bd⟩ := series_measure hs hq
  exact ⟨g,⟨a,ha,fun E => ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => VariationBound.cell (hq i) E) hs,hg E⟩⟩,bd⟩

#print axioms E07.Review.WeightedSum
#print axioms E07.Review.WeightedSum.unique
#print axioms E07.Review.weighted_sum
end E07.Review
