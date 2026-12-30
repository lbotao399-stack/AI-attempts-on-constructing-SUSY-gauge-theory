import XuGap.WardImbalanceSplit

/-!
# A skew kernel for a nonconstant centered perturbation
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.OriginalMeasure
namespace XuGap.WardImbalance

variable {I : Type} [Fintype I] [DecidableEq I]

variable (C D X Y : Matrix I I ℂ)

def perturbed (t : ℂ) := C * (1 - t • (X * (1-D) * Y))

theorem perturb_transpose (hc : Cᵀ = -C) (hd : Dᵀ*C = C*D)
    (hx : Xᵀ*C = C*Y) (hy : Yᵀ*C = C*X) (t : ℂ) :
    (perturbed C D X Y t)ᵀ = -(perturbed C D X Y t) := by
  have h : (1-D)ᵀ * C = C * (1-D) := by
    rw [Matrix.transpose_sub,Matrix.transpose_one,sub_mul,one_mul,hd,mul_sub,mul_one]
  have he : (X * (1-D) * Y)ᵀ * C = C * (X * (1-D) * Y) := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,mul_assoc,mul_assoc,hx,← mul_assoc _ C,
      h,mul_assoc C,← mul_assoc _ C,hy]
    simp only [mul_assoc]
  rw [perturbed,Matrix.transpose_mul,hc,mul_neg,Matrix.transpose_sub,Matrix.transpose_one,
    Matrix.transpose_smul,sub_mul,one_mul,Algebra.smul_mul_assoc,he,mul_sub C 1,mul_one,
    Algebra.mul_smul_comm]

theorem switch (A B : Matrix I I ℂ) : (1-A*B).det = (1-B*A).det := by
  let T := Matrix.fromBlocks (1 : Matrix I I ℂ) 0 (-B) (1 : Matrix I I ℂ)
  let S := Matrix.fromBlocks (1 : Matrix I I ℂ) A B (1 : Matrix I I ℂ)
  have h := Matrix.det_mul_comm S T
  unfold S T at h
  simp only [Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,
    Matrix.zero_mul,zero_add,add_zero,neg_add_cancel,add_neg_cancel,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,mul_one] at h
  simpa only [sub_eq_add_neg,add_comm] using h

theorem perturb_det (t : ℂ) :
    (perturbed C D X Y t).det = C.det * (1 - t • ((Y * X) * (1-D))).det := by
  rw [perturbed,Matrix.det_mul,← Algebra.smul_mul_assoc,switch,
    Algebra.mul_smul_comm,← mul_assoc]

#print axioms XuGap.WardImbalance.perturbed
#print axioms XuGap.WardImbalance.perturb_transpose
#print axioms XuGap.WardImbalance.switch
#print axioms XuGap.WardImbalance.perturb_det

end XuGap.WardImbalance
