import XuGap.WardGramCompare

/-!
# Restoring skew symmetry without ever taking a kinetic inverse

The off-diagonal sign is fixed by the written charge convention. A
single lower triangular transformation relates this skew matrix to
the clipped-comparison border.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardContact

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A C : Matrix J J ℂ) (F : Matrix I J ℂ)

def antisymmetric := Matrix.fromBlocks A Fᵀ (-F) (F * C * Fᵀ)

theorem shear_det :
    (antisymmetric A C F).det = (pad A (F * (-(1 + C*A))) F).det := by
  let L := Matrix.fromBlocks (1 : Matrix J J ℂ) 0 (-(F*C)) (1 : Matrix I I ℂ)
  have hl : L.det = 1 := by
    unfold L
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,one_mul]
  have he : L * antisymmetric A C F = pad A (F * (-(1+C*A))) F := by
    unfold L antisymmetric pad
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul,Matrix.zero_mul,add_zero,neg_zero,Matrix.neg_mul,neg_add_cancel,add_neg_cancel,
      Matrix.mul_neg,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,neg_add,add_comm]
  rw [← he,Matrix.det_mul,hl,one_mul]

omit [DecidableEq I] [DecidableEq J] in
theorem trace_blocks (Y : Matrix J I ℂ) (R : Matrix I I ℂ) :
    (Matrix.fromBlocks A Y F R).trace = A.trace + R.trace := by
  rw [Matrix.trace,Fintype.sum_sum_type]
  rfl

theorem stabilizer_trace (T : Matrix J J ℂ) (hu : A.det ≠ 0) (h : Tᵀ * A = -(A * T)) :
    T.trace = 0 := by
  have e := congrArg Matrix.trace (congrArg (· * A⁻¹) h)
  dsimp only at e
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hu), Matrix.mul_one,
    Matrix.trace_transpose,neg_mul,Matrix.trace_neg, Matrix.trace_mul_cycle,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),Matrix.one_mul] at e
  have he : (2:ℂ) * T.trace = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

#print axioms XuGap.WardContact.antisymmetric
#print axioms XuGap.WardContact.shear_det
#print axioms XuGap.WardContact.trace_blocks
#print axioms XuGap.WardContact.stabilizer_trace

end XuGap.WardContact
