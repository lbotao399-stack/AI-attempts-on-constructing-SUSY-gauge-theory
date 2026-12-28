import Mathlib
namespace XuGap.ActualMagneticKernelMoment
noncomputable section
open scoped BigOperators

/-- Weighted absolute row kernel composition, with the actual
exponential distance weight submultiplicative by triangle inequality.
Works for spin/color matrix blocks with their operator norm. -/
theorem weighted_row_comp {I E:Type*} [Fintype I] [NormedRing E]
    (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (htri:∀ i j k,w i k≤w i j*w j k)
    (A B:I→I→E) (a b:ℝ) (_ha0:0≤a) (hb0:0≤b)
    (ha:∀ i,∑ j,w i j*‖A i j‖≤a)
    (hb:∀ j,∑ k,w j k*‖B j k‖≤b) (i:I) :
    ∑ k,w i k*‖∑ j,A i j*B j k‖≤a*b := by
  calc
    _ ≤ ∑ k,∑ j,w i k*(‖A i j‖*‖B j k‖) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hw i k)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>norm_mul_le _ _)
    _ ≤ ∑ k,∑ j,(w i j*‖A i j‖)*(w j k*‖B j k‖) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ (w i j*w j k)*(‖A i j‖*‖B j k‖) :=
          mul_le_mul_of_nonneg_right (htri i j k) (by positivity)
        _ = _ := by ring
    _ = ∑ j,(w i j*‖A i j‖)*(∑ k,w j k*‖B j k‖) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ j,(w i j*‖A i j‖)*b :=
      Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hb j) (mul_nonneg (hw i j) (norm_nonneg _))
    _ = (∑ j,w i j*‖A i j‖)*b := by rw [Finset.sum_mul]
    _ ≤ a*b := mul_le_mul_of_nonneg_right (ha i) hb0

/-- Same actual estimate on column sums; both ends may therefore be
controlled in the native absolute kernel algebra. -/
theorem weighted_col_comp {I E:Type*} [Fintype I] [NormedRing E]
    (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (htri:∀ i j k,w i k≤w i j*w j k)
    (A B:I→I→E) (a b:ℝ) (ha0:0≤a) (_hb0:0≤b)
    (ha:∀ j,∑ i,w i j*‖A i j‖≤a)
    (hb:∀ k,∑ j,w j k*‖B j k‖≤b) (k:I) :
    ∑ i,w i k*‖∑ j,A i j*B j k‖≤a*b := by
  calc
    _ ≤ ∑ i,∑ j,w i k*(‖A i j‖*‖B j k‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hw i k)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>norm_mul_le _ _)
    _ ≤ ∑ i,∑ j,(w i j*‖A i j‖)*(w j k*‖B j k‖) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ (w i j*w j k)*(‖A i j‖*‖B j k‖) :=
          mul_le_mul_of_nonneg_right (htri i j k) (by positivity)
        _ = _ := by ring
    _ = ∑ j,(∑ i,w i j*‖A i j‖)*(w j k*‖B j k‖) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ j,a*(w j k*‖B j k‖) :=
      Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (ha j) (mul_nonneg (hw j k) (norm_nonneg _))
    _ = a*(∑ j,w j k*‖B j k‖) := by rw [Finset.mul_sum]
    _ ≤ a*b := mul_le_mul_of_nonneg_left (hb k) ha0

/-- Actual exponential path weight, using the periodically lifted
distance and its triangle inequality. -/
theorem exp_weight_triangle {I:Type*} [PseudoMetricSpace I] (a:ℝ) (ha:0≤a)
    (i j k:I) : Real.exp (a*dist i k)≤Real.exp (a*dist i j)*Real.exp (a*dist j k) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle i j k) ha

end
end XuGap.ActualMagneticKernelMoment
#print axioms XuGap.ActualMagneticKernelMoment.weighted_row_comp
#print axioms XuGap.ActualMagneticKernelMoment.weighted_col_comp
#print axioms XuGap.ActualMagneticKernelMoment.exp_weight_triangle
