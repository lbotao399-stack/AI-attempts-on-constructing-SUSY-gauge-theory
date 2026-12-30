import XuGap.WardGramBlock
import XuGap.WardGramNorm

/-!
# The two determinant estimates

With background A, compress the remaining columns by the orthogonal
projection. For A = 1 the same estimate gives the mixed Gram inequality.
There is no rank condition on either family.
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.WardGram

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (A : Matrix J J ℂ) (B : Matrix J I ℂ) (F : Matrix I J ℂ)

theorem block_unit (ha : ‖A‖ ≤ 1)
    (hb : energy B + energy F ≤ 2 * Fintype.card I) :
    ‖(Matrix.fromBlocks A B F 0).det‖ ≤ 1 := by
  by_cases h : (Matrix.fromBlocks A B F 0).det = 0
  · simp [h]
  have he := right_of_block A B F h
  rw [remove_rows]
  apply det_unit
  rw [energy_block, Fintype.card_sum, Nat.cast_add]
  have hr := energy_contract A (rest F) ha
  rw [rest_energy F he] at hr
  linarith

theorem cross_det :
    (Matrix.fromBlocks (1 : Matrix J J ℂ) B F 0).det = (-(F * B)).det := by
  let S := Matrix.fromBlocks (1 : Matrix J J ℂ) (0 : Matrix J I ℂ)
    (-F) (1 : Matrix I I ℂ)
  have hs : S.det = 1 := by
    unfold S
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]
  have e : S * Matrix.fromBlocks (1 : Matrix J J ℂ) B F 0 =
      Matrix.fromBlocks (1 : Matrix J J ℂ) B 0 (-(F * B)) := by
    unfold S
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.neg_mul, add_zero, neg_add_cancel]
  have he := congrArg Matrix.det e
  rwa [Matrix.det_mul,hs,one_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul] at he

theorem cross_unit [Nonempty J]
    (hb : energy B + energy F ≤ 2 * Fintype.card I) :
    ‖(F * B).det‖ ≤ 1 := by
  have h := block_unit (1 : Matrix J J ℂ) B F (by rw [norm_one]) hb
  rwa [cross_det, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow,one_mul] at h

#print axioms XuGap.WardGram.block_unit
#print axioms XuGap.WardGram.cross_det
#print axioms XuGap.WardGram.cross_unit

end XuGap.WardGram
