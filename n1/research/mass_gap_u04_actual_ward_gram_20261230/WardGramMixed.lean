import XuGap.WardGramLength

/-!
# Products of individual lengths in the mixed Gram inequality
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
variable (F G : Matrix I J ℂ)

def weights := Matrix.diagonal fun i => (len (F i) : ℂ)

theorem restore_rows : weights F * normalRows F = F := by
  ext i j
  rw [weights,Matrix.diagonal_mul]
  exact congrFun (restore (F i)) j

theorem weights_det : ‖(weights F).det‖ = ∏ i, len (F i) := by
  rw [weights, Matrix.det_diagonal, norm_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (len_nonneg _)]

theorem mixed [DecidableEq J] [Nonempty J] :
    ‖(F * Gᵀ).det‖ ≤ (∏ i, len (F i)) * ∏ i, len (G i) := by
  have he : F * Gᵀ =
      weights F * (normalRows F * (normalRows G)ᵀ) * (weights G)ᵀ := by
    rw [← Matrix.mul_assoc, restore_rows, Matrix.mul_assoc, ← Matrix.transpose_mul,
      restore_rows]
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    norm_mul, norm_mul, weights_det, weights_det]
  have h := cross_unit (normalRows G)ᵀ (normalRows F) (by
    rw [energy_transpose]
    linarith [energy_normalRows F, energy_normalRows G])
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => len_nonneg _)
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => len_nonneg _) h

#print axioms XuGap.WardGram.weights
#print axioms XuGap.WardGram.restore_rows
#print axioms XuGap.WardGram.weights_det
#print axioms XuGap.WardGram.mixed

end XuGap.WardGram
