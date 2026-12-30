import XuGap.WardDeflatedRankProduct

/-!
# A one-column determinant update in the existing finite import closure
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem det_rotate (X : Matrix I J ℂ) (Y : Matrix J I ℂ) :
    (1 + X * Y).det = (1 + Y * X).det := by
  let T := Matrix.fromBlocks (1 : Matrix I I ℂ) 0 Y (1 : Matrix J J ℂ)
  let S := Matrix.fromBlocks (1 : Matrix I I ℂ) X (-Y) (1 : Matrix J J ℂ)
  have h : (S*T).det = (T*S).det := by rw [Matrix.det_mul,Matrix.det_mul,mul_comm]
  unfold T S at h
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul,zero_add,add_zero,neg_add_cancel,add_neg_cancel,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,mul_one] at h
  simpa only [add_comm] using h

theorem det_update (X : Matrix I Unit ℂ) (Y : Matrix Unit I ℂ) (ha : IsUnit A.det) :
    (A + X * Y).det = A.det * (1 + (Y * A⁻¹ * X) () ()) := by
  have he : A * (1 + A⁻¹ * X * Y) = A + X * Y := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A ha,Matrix.one_mul]
  rw [← he,Matrix.det_mul,det_rotate,Matrix.det_unique (1 + Y * (A⁻¹ * X)),Matrix.add_apply,
    Matrix.one_apply_eq,← Matrix.mul_assoc]

#print axioms XuGap.WardDeflated.det_rotate
#print axioms XuGap.WardDeflated.det_update

end XuGap.WardDeflated
