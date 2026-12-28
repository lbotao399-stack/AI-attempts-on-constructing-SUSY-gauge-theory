import XuGap.CompleteTests

/-!
# Exact Pfaffian on the common kernel of arbitrary independent rows

An empty complement gives a determinant. No division by a field
Pfaffian is used in either direction of the criterion.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K J P : Type*} [Fintype I]

theorem restrictedForm_skew (A : CBlock I) (ha : Aᵀ = -A) (D : Matrix I J ℂ) :
    (Dᵀ * A * D)ᵀ = -(Dᵀ * A * D) := by
  rw [transpose_mul,transpose_mul,transpose_transpose,ha,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_assoc]

variable [Fintype K] [Fintype P] [DecidableEq I] [DecidableEq K] [DecidableEq P]

omit [Fintype K] [Fintype P] [DecidableEq I] [DecidableEq K] [DecidableEq P] in
theorem restrictedForm_block (e : (K ⊕ Paired P) ≃ I) (A : CBlock I)
    (X : Matrix I K ℂ) (D : Matrix I (Paired P) ℂ) :
    remainingBlock e ((completeTests e X D)ᵀ * A * completeTests e X D) = Dᵀ * A * D := by
  ext p q
  simp only [remainingBlock,submatrix_apply,Matrix.mul_apply,transpose_apply,completeTests_right]

theorem sourceTop_restriction (e : (K ⊕ Paired P) ≃ I) (A : CBlock I)
    {B : Matrix K I ℂ} {X : Matrix I K ℂ} (hx : B * X = 1)
    {D : Matrix I (Paired P) ℂ} (hd : isKernelBasis B D) :
    sourceTop e A B * (completeTests e X D).det = orderedPf (Dᵀ * A * D) := by
  rw [← sourceTop_change e A (completeTests e X D),completeTests_rows e hx hd]
  change sourceTop e _ (selectedRows e) = _
  rw [selectedRows_minor,restrictedForm_block]

theorem sourceTop_restriction_iff (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (ha : Aᵀ = -A)
    {B : Matrix K I ℂ} (hb : Function.Surjective B.mulVec)
    {D : Matrix I (Paired P) ℂ} (hd : isKernelBasis B D) :
    sourceTop e A B ≠ 0 ↔ (Dᵀ * A * D).det ≠ 0 := by
  obtain ⟨X,hx⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hb
  rw [← orderedPf_ne_zero _ (restrictedForm_skew A ha D),← sourceTop_restriction e A hx hd]
  exact ⟨fun h => mul_ne_zero h (completeTests_det e hx hd),left_ne_zero_of_mul⟩

end XuGap

#print axioms XuGap.restrictedForm_skew
#print axioms XuGap.restrictedForm_block
#print axioms XuGap.sourceTop_restriction
#print axioms XuGap.sourceTop_restriction_iff
