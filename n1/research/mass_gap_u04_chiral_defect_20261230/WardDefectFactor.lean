import XuGap.WardDefectSplice
import XuGap.WardDefectKernel

/-!
# Exact determinant factorization after replacing only the missing directions
-/

noncomputable section
open scoped Matrix
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A M D P : Matrix J J ℂ) (X Y : Matrix I J ℂ)

omit [Fintype I] [Fintype J] in
theorem shrink_block (t : ℝ) : shrink (alone I P) t =
    Matrix.fromBlocks (shrink P t) 0 0 (1 : Matrix I I ℂ) := by
  unfold shrink alone
  rw [← Matrix.fromBlocks_one]
  simp only [sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_smul,
    Matrix.fromBlocks_add,neg_zero,smul_zero,add_zero]

theorem factor (t : ℝ) (ha : A = M + (t:ℂ) • D) (hh : P * P = P)
    (hx : X * P = 0) (hm : output Y * M * P = 0) :
    pad (output Y * splice A D P) X Y * shrink (alone I P) t =
      pad (output Y * A) X Y := by
  rw [shrink_block,pad,pad,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,zero_add,add_zero]
  have he : X * shrink P t = X := by
    rw [shrink,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
      hx,smul_zero,add_zero,sub_zero]
  rw [he,shrink,splice_shrink A D P M (output Y) t ha hh hm]

theorem splice_bound (ha : small A) (hd : small D) (hs : Pᴴ = P) (hh : P * P = P)
    (hx : X * P = 0) (hx' : X * liftRows X = 1) (hy : (Yᵀ)ᴴ * liftRows (Yᵀ)ᴴ = 1)
    (he : energy X ≤ Fintype.card I) (hf : energy Y ≤ Fintype.card I) :
    ‖(pad (output Y * splice A D P) X Y).det‖ ≤ 1 := by
  have hr : rest X * P = P := by
    rw [rest,Matrix.sub_mul,Matrix.one_mul,rowSpace,Matrix.mul_assoc,hx,Matrix.mul_zero,sub_zero]
  have hq : P * rest X = P := by
    have h := congrArg Matrix.conjTranspose hr
    rwa [Matrix.conjTranspose_mul,rest_star,hs] at h
  have hz := energy_splice A D P ha hd hs hh (rest X) hr hq
  have hy' := split_target (output Y) (rest_star _) (rest_squared _ hy)
    (splice A D P * rest X)
  rw [rest_energy X hx'] at hz
  rw [pad,remove_rows,Matrix.mul_assoc]
  apply det_unit
  rw [energy_block,energy_transpose,Fintype.card_sum,Nat.cast_add]
  linarith

#print axioms XuGap.WardDefect.shrink_block
#print axioms XuGap.WardDefect.factor
#print axioms XuGap.WardDefect.splice_bound

end XuGap.WardDefect
