import MeasureBound

/-!
# Stability of finite variation budgets at pointwise limits
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]

theorem bound_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {a : ι → VectorMeasure W V} {g : VectorMeasure W V} {b : ι → ℝ} {B : ℝ}
    (hb : Tendsto b l (𝓝 B)) (hm : ∀ i, VariationBound (a i) (b i))
    (h : ∀ E, Tendsto (fun i => a i E) l (𝓝 (g E))) :
    VariationBound g B := by
  intro κ s E he hd
  exact le_of_tendsto_of_tendsto
    (tendsto_finset_sum s (fun j _ => (h (E j)).norm)) hb
    (Eventually.of_forall fun i => hm i s E he hd)

theorem bound_sum {ι : Type*} (s : Finset ι) {m : ι → VectorMeasure W V}
    {b : ι → ℝ} (h : ∀ i, VariationBound (m i) (b i)) :
    VariationBound (∑ i ∈ s, m i) (∑ i ∈ s, b i) := by
  classical
  intro κ t E he hd
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add (h i _ _ he hd) ih)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => norm_add_le _ _

theorem measure_sum_apply {ι : Type*} (s : Finset ι)
    (m : ι → VectorMeasure W V) (E : Set W) :
    (∑ i ∈ s, m i) E = ∑ i ∈ s, m i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,VectorMeasure.add_apply,ih]

#print axioms E07.Review.bound_limit
#print axioms E07.Review.bound_sum
#print axioms E07.Review.measure_sum_apply
end E07.Review
