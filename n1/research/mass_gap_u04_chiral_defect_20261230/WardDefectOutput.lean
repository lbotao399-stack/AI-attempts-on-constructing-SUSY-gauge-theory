import XuGap.WardDefectEnergy
import XuGap.WardGramPad

/-!
# Removing the upper border from a bulk output

The elimination preserves the rank on a second matrix even if that
second matrix is singular. No choice of an independent subset of rows.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix J J ℂ) (X Y : Matrix I J ℂ)

def output := rest (Yᵀ)ᴴ
def readback := (liftRows (Yᵀ)ᴴ)ᴴ

theorem drop :
    output Y = 1 - Yᵀ * readback Y := by
  rw [output,← rest_star,rest,rowSpace,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rfl

def shear := Matrix.fromBlocks (1 : Matrix J J ℂ) (0 : Matrix J I ℂ)
  (-(readback Y * A)) (1 : Matrix I I ℂ)

theorem shear_unit : (shear A Y).det = 1 := by
  rw [shear,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,one_mul]

theorem project : pad A X Y * shear A Y = pad (output Y * A) X Y := by
  unfold pad shear
  rw [Matrix.fromBlocks_multiply,drop]
  simp only [Matrix.mul_one,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,zero_add,
    add_zero,Matrix.mul_neg,Matrix.add_mul,Matrix.neg_mul,neg_zero,Matrix.mul_assoc,sub_eq_add_neg]

theorem drop_det : (pad (output Y * A) X Y).det = (pad A X Y).det := by
  rw [← project,Matrix.det_mul,shear_unit,mul_one]

theorem drop_rank : (pad (output Y * A) X Y).rank = (pad A X Y).rank := by
  rw [← project,Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rw [shear_unit]; exact isUnit_one)]

theorem source_right (h : (pad A X Y).det ≠ 0) :
    (Yᵀ)ᴴ * liftRows (Yᵀ)ᴴ = 1 := by
  have hh : ((pad A X Y)ᴴ).det ≠ 0 := by rw [Matrix.det_conjTranspose]; simpa
  rw [pad,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero] at hh
  exact right_of_block _ _ _ hh

omit [DecidableEq J] in
theorem left_read (h : (Yᵀ)ᴴ * liftRows (Yᵀ)ᴴ = 1) :
    readback Y * Yᵀ = 1 := by
  have hh := congrArg Matrix.conjTranspose h
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one] at hh

theorem left_output (h : (Yᵀ)ᴴ * liftRows (Yᵀ)ᴴ = 1) :
    readback Y * output Y = 0 := by
  rw [drop,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,left_read _ h,
    Matrix.one_mul,sub_self]

#print axioms XuGap.WardDefect.output
#print axioms XuGap.WardDefect.readback
#print axioms XuGap.WardDefect.drop
#print axioms XuGap.WardDefect.shear
#print axioms XuGap.WardDefect.shear_unit
#print axioms XuGap.WardDefect.project
#print axioms XuGap.WardDefect.drop_det
#print axioms XuGap.WardDefect.drop_rank
#print axioms XuGap.WardDefect.source_right
#print axioms XuGap.WardDefect.left_read
#print axioms XuGap.WardDefect.left_output

end XuGap.WardDefect
