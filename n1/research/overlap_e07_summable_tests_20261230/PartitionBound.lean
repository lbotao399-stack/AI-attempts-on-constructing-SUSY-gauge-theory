import DensityAction
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The norm of a density bounds all the partition tests

A partition test is a finite sum of norms of vector masses on pairwise
disjoint measurable sets. The sets need not exhaust the space.
-/
noncomputable section
open MeasureTheory Set Finset
namespace E07.Review

variable {W V ι : Type*} [MeasurableSpace W] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {μ : Measure W}

def densityMeasure (f : Lp V 1 μ) : VectorMeasure W V :=
  μ.withDensityᵥ (fun w => f w)

omit [CompleteSpace V] in
theorem densityMeasure_apply (f : Lp V 1 μ) {s : Set W} (hs : MeasurableSet s) :
    densityMeasure f s = ∫ w in s, f w ∂μ :=
  withDensityᵥ_apply (L1.integrable_coeFn f) hs

theorem densityMeasure_injective :
    Function.Injective (densityMeasure (μ := μ) (V := V)) := by
  intro f g h
  apply Lp.ext
  exact ((L1.integrable_coeFn f).withDensityᵥ_eq_iff (L1.integrable_coeFn g)).mp h

omit [CompleteSpace V] in
theorem partition_bound (f : Lp V 1 μ) (a : Finset ι) (S : ι → Set W)
    (h : ∀ i ∈ a, MeasurableSet (S i))
    (d : (a : Set ι).Pairwise (Function.onFun Disjoint S)) :
    ∑ i ∈ a, ‖densityMeasure f (S i)‖ ≤ ‖f‖ := by
  have hf := (L1.integrable_coeFn f).norm
  calc
    _ ≤ ∑ i ∈ a, ∫ w in S i, ‖f w‖ ∂μ := by
      refine sum_le_sum fun i hi => ?_
      rw [densityMeasure_apply f (h i hi)]
      exact norm_integral_le_integral_norm _
    _ = ∫ w in ⋃ i ∈ a, S i, ‖f w‖ ∂μ :=
      (integral_finset_biUnion a h d (fun _ _ => hf.integrableOn)).symm
    _ ≤ _ := by
      rw [L1.norm_eq_integral_norm]
      exact setIntegral_le_integral hf (.of_forall fun _ => norm_nonneg _)

#print axioms E07.Review.densityMeasure
#print axioms E07.Review.densityMeasure_apply
#print axioms E07.Review.densityMeasure_injective
#print axioms E07.Review.partition_bound
end E07.Review
