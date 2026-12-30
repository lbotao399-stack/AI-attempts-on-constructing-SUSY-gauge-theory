import XuGap.WardGramIdentity

/-!
# The ordered Pfaffian in the pinned orientation
-/

noncomputable section
open scoped Matrix
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardGram

variable {N : ℕ} [NeZero N] (A : Kernel N)

theorem top_value : value A basisRow = A.det := by
  rw [value,highest_det,order_change,basis_matrix,Matrix.one_mul]

omit [NeZero N] in
theorem top_gram : gram A basisRow = A := by
  rw [gram,basis_matrix,Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one]

theorem pfaffian_square (e : Even N) (s : Skew A) :
    pfaffianOrdered N A ^ 2 = A.det := by
  by_cases h : A.det = 0
  · rw [(pfaffian_zero_iff A e s).mpr h,h]
    norm_num
  have hw := equation_square A e s N basisRow
  unfold Formula at hw
  rw [top_value,top_gram,pow_two] at hw
  exact (mul_left_cancel₀ h hw).symm

#print axioms XuGap.WardGram.top_value
#print axioms XuGap.WardGram.top_gram
#print axioms XuGap.WardGram.pfaffian_square

end XuGap.WardGram
