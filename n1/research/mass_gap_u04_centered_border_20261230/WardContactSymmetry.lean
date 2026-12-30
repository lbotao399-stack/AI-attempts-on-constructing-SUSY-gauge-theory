import XuGap.WardContactShear

/-!
# Charge conservation on the enlarged skew form

The off-diagonal term in the generator is essential. Both diagonal
actions survive in its trace, even if the unbordered form has a kernel.
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardContact

variable {I J : Type*} [Fintype I] [Fintype J]
    (A C Q : Matrix J J ℂ) (F : Matrix I J ℂ) (R : Matrix I I ℂ)

def generator (Q : Matrix J J ℂ) (Y : Matrix J I ℂ) :=
  Matrix.fromBlocks Q Y 0 (-R)

theorem stabilize (ha : Aᵀ = -A) (hc : Cᵀ = -C) (hq : Qᵀ*A = -(A*Q))
    (Y : Matrix J I ℂ) (hy : Y = -(C * Fᵀ * R)) (h : Qᵀ*Fᵀ + A*Y = Fᵀ*R) :
    (generator R Q Y)ᵀ * antisymmetric A C F =
      -(antisymmetric A C F * generator R Q Y) := by
  have h1 : Qᵀ*Fᵀ = -(A*Y + Fᵀ*(-R)) := by
    rw [Matrix.mul_neg,← sub_eq_add_neg,neg_sub]
    exact eq_sub_of_add_eq h
  have h2 : Yᵀ * A + (-R)ᵀ * (-F) = -((-F)*Q) := by
    have he := congrArg Matrix.transpose h
    rw [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.transpose_transpose,Matrix.transpose_mul,ha,Matrix.mul_neg,
      Matrix.transpose_mul,Matrix.transpose_transpose] at he
    rw [Matrix.transpose_neg,Matrix.neg_mul,Matrix.mul_neg,Matrix.neg_mul,neg_neg,neg_neg,
      ← he]
    abel
  have h3 : Yᵀ * Fᵀ + (-R)ᵀ * (F*C*Fᵀ) = 0 := by
    simp only [hy,Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_transpose,hc,
      Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc,add_neg_cancel]
  have h4 : (-F)*Y + F*C*Fᵀ*(-R) = 0 := by
    simp only [hy,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc,add_neg_cancel]
  unfold generator antisymmetric
  rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg,Matrix.transpose_zero]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,h1,h2,h3,h4,hq,neg_zero]

variable [DecidableEq I] [DecidableEq J]

theorem conserved (ha : Aᵀ = -A) (hc : Cᵀ = -C) (hq : Qᵀ*A = -(A*Q))
    (h : Qᵀ*Fᵀ + A * (-(C * Fᵀ * R)) = Fᵀ*R)
    (hu : (antisymmetric A C F).det ≠ 0) : Q.trace = R.trace := by
  have he := stabilizer_trace _ _ hu (stabilize A C Q F R ha hc hq _ rfl h)
  rw [generator,trace_blocks,Matrix.trace_neg,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

#print axioms XuGap.WardContact.generator
#print axioms XuGap.WardContact.stabilize
#print axioms XuGap.WardContact.conserved

end XuGap.WardContact
