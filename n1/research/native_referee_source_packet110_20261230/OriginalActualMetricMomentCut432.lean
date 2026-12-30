import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace OriginalActualMetricMomentCut
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {I:Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem actualRowSchur (A:Matrix I I ℂ) (x:I→ℂ) (r:ℝ)(_hr:0≤r)
    (hrow:∀ i: I, ∑ j:I,‖A i j‖≤r)(i:I) :
    ‖(A *ᵥ x) i‖^2 ≤ r*(∑ j:I,‖A i j‖*‖x j‖^2) := by
  rw [Matrix.mulVec, dotProduct]
  have htri:‖∑ j:I,A i j*x j‖ ≤ ∑ j:I,‖A i j‖*‖x j‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j:I=>A i j*x j)
  calc
    _ ≤ (∑ j:I,‖A i j‖*‖x j‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri _
    _ ≤ (∑ j:I,‖A i j‖)*(∑ j:I,‖A i j‖*‖x j‖^2) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro j _
        positivity
      · intro j _
        positivity
      · intro j _
        ring_nf
        rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) (by positivity)

theorem actualComplexSchur (A: Matrix I I ℂ) (r:ℝ)(hr:0≤r)
    (hrow:∀ i:I, ∑ j:I,‖A i j‖≤r)
    (hcol:∀ j:I, ∑ i:I,‖A i j‖≤r) : ‖A‖≤r := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  have hnon:0≤r*‖x‖ := by positivity
  apply le_of_sq_le_sq ?_ hnon
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i:I,r*(∑ j:I,‖A i j‖*‖x j‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      exact actualRowSchur A (fun j=>x j) r hr hrow i
    _ = r*(∑ i:I,∑ j:I,‖A i j‖*‖x j‖^2) := by rw [Finset.mul_sum]
    _ = r*(∑ j:I,∑ i:I,‖A i j‖*‖x j‖^2) := by rw [Finset.sum_comm]
    _ = r*(∑ j:I,(∑ i:I,‖A i j‖)*‖x j‖^2) := by simp only [Finset.sum_mul]
    _ ≤ r*(∑ j:I,r*‖x j‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hr
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
    _ = _ := by rw [←Finset.mul_sum]; ring

def cut (d:I→I→ℝ) (R:ℝ) (Q:Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j=>if d i j≤R then Q i j else 0

omit [Fintype I] [DecidableEq I] in
theorem actualCut_support (d:I→I→ℝ) (R:ℝ) (Q:Matrix I I ℂ)
    (i j:I)(h:R<d i j) : cut d R Q i j=0 := by
  simp [cut,not_le_of_gt h]

omit [Fintype I] [DecidableEq I] in
theorem actualCut_tail_entry (d:I→I→ℝ) (R:ℝ) (hR:0≤R)
    (Q:Matrix I I ℂ)(i j:I) :
    ‖(Q-cut d R Q) i j‖≤‖Q i j‖*(1+d i j)^8/(1+R)^8 := by
  have hpos:0<(1+R)^8 := by positivity
  apply (le_div_iff₀ hpos).2
  rw [Matrix.sub_apply]
  unfold cut
  split
  · simp
    positivity
  · simp only [sub_zero]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hd:0≤1+R := by positivity
    apply pow_le_pow_left₀ hd
    linarith

theorem actualMomentCut_operator (d:I→I→ℝ) (R C:ℝ) (hR:0≤R)(hC:0≤C)
    (Q:Matrix I I ℂ)
    (hrow:∀ i:I,∑ j:I,‖Q i j‖*(1+d i j)^8≤C)
    (hcol:∀ j:I,∑ i:I,‖Q i j‖*(1+d i j)^8≤C) :
    ‖Q-cut d R Q‖≤C/(1+R)^8 := by
  apply actualComplexSchur
  · positivity
  · intro i
    calc
      _ ≤ ∑ j:I,‖Q i j‖*(1+d i j)^8/(1+R)^8 :=
        Finset.sum_le_sum fun j _=>actualCut_tail_entry d R hR Q i j
      _ ≤ _ := by
        rw [←Finset.sum_div]
        exact div_le_div_of_nonneg_right (hrow i) (by positivity)
  · intro j
    calc
      _ ≤ ∑ i:I,‖Q i j‖*(1+d i j)^8/(1+R)^8 :=
        Finset.sum_le_sum fun i _=>actualCut_tail_entry d R hR Q i j
      _ ≤ _ := by
        rw [←Finset.sum_div]
        exact div_le_div_of_nonneg_right (hcol j) (by positivity)

theorem actualMomentCut_common_contraction (d:I→I→ℝ) (R C q0 q:ℝ)
    (hR:0≤R)(hC:0≤C)(Q:Matrix I I ℂ)(hQ:‖Q‖≤q0)
    (hrow:∀ i:I,∑ j:I,‖Q i j‖*(1+d i j)^8≤C)
    (hcol:∀ j:I,∑ i:I,‖Q i j‖*(1+d i j)^8≤C)
    (h:q0+C/(1+R)^8≤q) :
    ‖cut d R Q‖≤q := by
  calc
    _ = ‖Q-(Q-cut d R Q)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖Q‖+‖Q-cut d R Q‖ := norm_sub_le _ _
    _ ≤ _ := (add_le_add hQ (actualMomentCut_operator d R C hR hC Q hrow hcol)).trans h

end
end OriginalActualMetricMomentCut
#print axioms OriginalActualMetricMomentCut.actualRowSchur
#print axioms OriginalActualMetricMomentCut.actualComplexSchur
#print axioms OriginalActualMetricMomentCut.actualCut_support
#print axioms OriginalActualMetricMomentCut.actualCut_tail_entry
#print axioms OriginalActualMetricMomentCut.actualMomentCut_operator
#print axioms OriginalActualMetricMomentCut.actualMomentCut_common_contraction
