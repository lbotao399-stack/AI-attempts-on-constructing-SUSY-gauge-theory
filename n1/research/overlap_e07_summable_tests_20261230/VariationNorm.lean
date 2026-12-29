import SimplePartition

/-!
# Total variation is exactly the density norm

Finite partitions indexed by the target suffice for the lower bound.
The upper estimate in PartitionBound permits any index type.
-/
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace E07.Review
variable {W V : Type*} [MeasurableSpace W] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {μ : Measure W}

def partitionValues (m : VectorMeasure W V) : Set ℝ :=
  {r | ∃ (a : Finset V) (S : V → Set W), (∀ i ∈ a, MeasurableSet (S i)) ∧
      (a : Set V).Pairwise (Function.onFun Disjoint S) ∧
      r = ∑ i ∈ a, ‖m (S i)‖}

theorem density_partition_lub (f : Lp V 1 μ) :
    IsLUB (partitionValues (densityMeasure f)) ‖f‖ := by
  constructor
  · rintro _ ⟨a,S,h,d,rfl⟩
    exact partition_bound f a S h d
  intro b hb
  have h (g : Lp V 1 μ) : ‖g‖ ≤ b + ‖g-f‖ := by
    refine (Lp.simpleFunc.denseRange (μ := μ) (E := V) (p := 1) (by simp)).induction_on g
      (isClosed_le continuous_norm (continuous_const.add (continuous_id.sub continuous_const).norm)) ?_
    intro k
    let G := (k : Lp V 1 μ)
    obtain ⟨a,S,hm,hd,he⟩ := simple_partition k
    have ins : ∑ i ∈ a, ‖densityMeasure f (S i)‖ ∈ partitionValues (densityMeasure f) :=
      ⟨a,S,hm,hd,rfl⟩
    have eq (i) (hi : i ∈ a) :
        densityMeasure G (S i) = densityMeasure f (S i) + densityMeasure (G-f) (S i) := by
      rw [densityMeasure_apply G (hm i hi),densityMeasure_apply f (hm i hi),
        densityMeasure_apply (G-f) (hm i hi),← integral_add (L1.integrable_coeFn f).integrableOn
        (L1.integrable_coeFn (G-f)).integrableOn]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub G f)] with w hw
      simp only [hw, Pi.sub_apply, add_sub_cancel]
    change ‖G‖ ≤ b + ‖G-f‖
    rw [he]
    refine le_trans ?_ (add_le_add (hb ins) (partition_bound (G-f) a S hm hd))
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => (congrArg norm (eq i hi)).le.trans (norm_add_le _ _)
  simpa using h f

theorem variation_eq_norm (f : Lp V 1 μ) :
    sSup (partitionValues (densityMeasure f)) = ‖f‖ := by
  have ne : (partitionValues (densityMeasure f)).Nonempty :=
    ⟨_,∅,fun _ => ∅,by simp,by simp,rfl⟩
  exact (density_partition_lub f).csSup_eq ne

#print axioms E07.Review.partitionValues
#print axioms E07.Review.density_partition_lub
#print axioms E07.Review.variation_eq_norm
end E07.Review
