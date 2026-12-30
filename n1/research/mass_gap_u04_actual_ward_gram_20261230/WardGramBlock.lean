import XuGap.WardGramProject
import Mathlib.Data.Matrix.Block

/-!
# Row elimination for a general complex block with a zero corner
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

variable {I J : Type*} [Fintype I] [Fintype J]
variable (A : Matrix J J ℂ) (B : Matrix J I ℂ) (F : Matrix I J ℂ)

theorem energy_block :
    energy (Matrix.fromBlocks A B F 0) = energy A + energy B + energy F := by
  simp only [energy_eq, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, norm_zero, zero_pow (two_ne_zero), Finset.sum_const_zero,
    add_zero, Finset.sum_add_distrib]
  ac_rfl

variable [DecidableEq I] [DecidableEq J]

theorem right_of_block (h : (Matrix.fromBlocks A B F 0).det ≠ 0) :
    F * liftRows F = 1 := by
  let G := Matrix.fromBlocks A B F 0
  let T := G⁻¹
  have ht : G * T = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)
  apply liftRows_right F (R := T.toBlocks₁₂)
  rw [← Matrix.fromBlocks_toBlocks T, ← Matrix.fromBlocks_one] at ht
  unfold G at ht
  rw [Matrix.fromBlocks_multiply] at ht
  have he := congrArg Matrix.toBlocks₂₂ ht
  rwa [Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₂₂, Matrix.zero_mul,
    add_zero] at he

theorem remove_rows :
    (Matrix.fromBlocks A B F 0).det =
    (Matrix.fromBlocks (A * rest F) B F 0).det := by
  let S := Matrix.fromBlocks (1 : Matrix J J ℂ) (-(A * liftRows F))
    (0 : Matrix I J ℂ) (1 : Matrix I I ℂ)
  have hs : S.det = 1 := by
    unfold S
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
  have e : S * Matrix.fromBlocks A B F 0 =
      Matrix.fromBlocks (A * rest F) B F 0 := by
    unfold S rest rowSpace
    rw [Matrix.fromBlocks_multiply, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, add_zero, zero_add, sub_eq_add_neg]
  have he := congrArg Matrix.det e
  rwa [Matrix.det_mul,hs,one_mul] at he

#print axioms XuGap.WardGram.energy_block
#print axioms XuGap.WardGram.right_of_block
#print axioms XuGap.WardGram.remove_rows

end XuGap.WardGram
