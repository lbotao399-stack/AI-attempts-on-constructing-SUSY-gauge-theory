import XuGap.ExteriorResponse

/-!
# A determinant-one rotation on the two replicas

The same form on both replicas is fixed. The difference of
two diagonal marks becomes an off-diagonal mark.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

def rotationScale : ℂ := ((Real.sqrt (1/2) : ℝ) : ℂ)

theorem rotationScale_sq : rotationScale * rotationScale * 2 = 1 := by
  unfold rotationScale
  rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by norm_num)]
  norm_num

variable (I : Type*) [Fintype I] [DecidableEq I]

def replicaBase : CBlock (I ⊕ I) := fromBlocks 1 1 (-1) 1

def replicaRotation : CBlock (I ⊕ I) := rotationScale • replicaBase I

theorem replicaRotation_det : (replicaRotation I).det = 1 := by
  rw [replicaRotation,det_smul,replicaBase,det_fromBlocks_one₁₁,mul_one,sub_neg_eq_add,
    ← two_smul ℂ (1 : CBlock I),det_smul,det_one,mul_one,Fintype.card_sum,pow_add,
    ← mul_pow,← mul_pow,rotationScale_sq,one_pow]

variable {I}

theorem replicaRotation_apply (A : CBlock (I ⊕ I)) :
    (replicaRotation I)ᵀ * A * replicaRotation I =
    (rotationScale*rotationScale) • ((replicaBase I)ᵀ * A * replicaBase I) := by
  rw [replicaRotation,transpose_smul,Algebra.smul_mul_assoc,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,smul_smul]

omit [Fintype I] [DecidableEq I] in
theorem rotationScale_double (A : CBlock I) :
    (rotationScale*rotationScale) • (A+A) = A := by
  rw [← two_smul ℂ A,smul_smul,rotationScale_sq,one_smul]

theorem replicaRotation_same (A : CBlock I) :
    (replicaRotation I)ᵀ * jointForm A A * replicaRotation I = jointForm A A := by
  rw [replicaRotation_apply]
  simp only [jointForm,replicaBase,fromBlocks_transpose,transpose_one,transpose_neg,
    fromBlocks_multiply,mul_one,one_mul,mul_zero,zero_mul,add_zero,zero_add,neg_mul,mul_neg,
    neg_neg,add_neg_cancel,neg_add_cancel,fromBlocks_smul,rotationScale_double,smul_zero]

theorem replicaRotation_opposite (A : CBlock I) :
    (replicaRotation I)ᵀ * jointForm A (-A) * replicaRotation I = fromBlocks 0 A A 0 := by
  rw [replicaRotation_apply]
  simp only [jointForm,replicaBase,fromBlocks_transpose,transpose_one,transpose_neg,
    fromBlocks_multiply,mul_one,one_mul,mul_zero,zero_mul,add_zero,zero_add,neg_mul,mul_neg,
    neg_neg,add_neg_cancel,neg_add_cancel,fromBlocks_smul,rotationScale_double,smul_zero]

end XuGap

#print axioms XuGap.rotationScale_sq
#print axioms XuGap.replicaRotation_det
#print axioms XuGap.replicaRotation_apply
#print axioms XuGap.rotationScale_double
#print axioms XuGap.replicaRotation_same
#print axioms XuGap.replicaRotation_opposite
