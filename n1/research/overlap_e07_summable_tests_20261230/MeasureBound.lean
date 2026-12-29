import VariationNorm

/-!
# Bounds for vector measures without a prescribed density

The budget is tested against arbitrary finite disjoint measurable
families, including families that leave part of the space unused.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]

def VariationBound (m : VectorMeasure W V) (b : ℝ) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (E : ι → Set W), (∀ i ∈ s, MeasurableSet (E i)) →
    (s : Set ι).Pairwise (Function.onFun Disjoint E) →
    ∑ i ∈ s, ‖m (E i)‖ ≤ b

variable {m : VectorMeasure W V} {b : ℝ}

theorem VariationBound.nonneg (h : VariationBound m b) : 0 ≤ b := by
  simpa using h (∅ : Finset ℕ) (fun _ => ∅) (by simp) (by simp)

theorem VariationBound.cell (h : VariationBound m b) (E : Set W) : ‖m E‖ ≤ b := by
  by_cases e : MeasurableSet E
  · simpa using h ({0} : Finset ℕ) (fun _ => E) (by simp [e]) (by simp)
  simpa [m.not_measurable e] using h.nonneg

theorem VariationBound.variation (h : VariationBound m b) :
    sSup (partitionValues m) ≤ b := by
  apply Real.sSup_le _ h.nonneg
  rintro _ ⟨s,E,hE,hD,rfl⟩
  exact h s E hE hD

theorem sum_cells {ι : Type} (m : VectorMeasure W V) (s : Finset ι)
    (E : ι → Set W) (he : ∀ i ∈ s, MeasurableSet (E i))
    (hd : (s : Set ι).Pairwise (Function.onFun Disjoint E)) :
    ∑ i ∈ s, m (E i) = m (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.set_biUnion_insert]
    have e : ∀ i ∈ s, MeasurableSet (E i) :=
      fun i hi => he i (Finset.mem_insert_of_mem hi)
    have d : Disjoint (E a) (⋃ i ∈ s, E i) := by
      simp only [Set.disjoint_iUnion_right]
      exact fun i hi => hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi)
        (by rintro rfl; exact ha hi)
    rw [m.of_union d (he a (Finset.mem_insert_self _ _))
      (s.measurableSet_biUnion e), ih e (hd.mono (by simp))]

#print axioms E07.Review.VariationBound
#print axioms E07.Review.VariationBound.nonneg
#print axioms E07.Review.VariationBound.cell
#print axioms E07.Review.VariationBound.variation
#print axioms E07.Review.sum_cells
end E07.Review
