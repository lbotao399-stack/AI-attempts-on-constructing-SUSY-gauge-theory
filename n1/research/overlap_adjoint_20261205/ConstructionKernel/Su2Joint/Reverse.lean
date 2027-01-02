import Su2Joint.Recursion

/-! The conditional Gaussian has exactly the complement covariance and the transposed physical mean. Charge is transported on both sides. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra
variable (U : Config (n*3))

theorem mean_spin : mean U * charge = charge * mean U := by
  rw [mean,Matrix.smul_mul,Matrix.mul_smul,charge,average_spin]
  rfl

theorem backwards_square : (mean U)ᵀ * mean U = (1/3:ℂ) • projection U := by
  rw [mean,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow,
    ← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),projection]
  norm_num

theorem reverse_matrix :
    spread U * charge * (spread U)ᵀ =
      (1/2:ℂ) • charge - (1/2:ℂ) • ((mean U)ᵀ * charge * mean U) := by
  have ht := congrArg Matrix.transpose (mean_spin U)
  rw [Matrix.transpose_mul,Matrix.transpose_mul,contact_transpose,contact_transpose,
    Matrix.neg_mul,Matrix.mul_neg,neg_inj] at ht
  rw [spread_symmetric,spread_charge,Matrix.mul_assoc,spread_square,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,← ht,Matrix.mul_assoc,backwards_square,
    Matrix.mul_smul,smul_smul]
  norm_num

theorem pullback_matrix (T : Matrix (Slot n) (Slot l) ℂ) (u v : Test (Slot n)) :
    contactForm l (u ᵥ* T) (v ᵥ* T) = (u ᵥ* (T * charge * Tᵀ)) ⬝ᵥ v := by
  rw [contact_read,inverse_charge,← Matrix.mulVec_transpose T v,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,Matrix.mul_assoc]

theorem reverse_contact (u v : Test (Slot (n*3))) :
    contactForm (n*3) (u ᵥ* spread U) (v ᵥ* spread U) =
      (1/2:ℂ) * contactForm (n*3) u v -
      (1/2:ℂ) * contactForm n (u ᵥ* (mean U)ᵀ) (v ᵥ* (mean U)ᵀ) := by
  rw [pullback_matrix,pullback_matrix,Matrix.transpose_transpose,reverse_matrix,Matrix.vecMul_sub,
    vec_scale,vec_scale,sub_dotProduct,smul_dotProduct,smul_dotProduct,contact_read,inverse_charge]
  rfl

theorem crossed (u : Test (Slot n)) (v : Test (Slot (n*3))) :
    contactForm n u (v ᵥ* (mean U)ᵀ) = contactForm (n*3) (u ᵥ* mean U) v := by
  rw [contact_read,contact_read,inverse_charge,inverse_charge,
    ← Matrix.mulVec_transpose (mean U)ᵀ v,Matrix.transpose_transpose,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,mean_spin]

theorem conditional_delete (u : Test (Slot n)) (p : Bra (Slot (n*3))) :
    contractLeft (contactForm n u) (conditional U p) =
      conditional U (contractLeft (contactForm (n*3) (u ᵥ* mean U)) p) := by
  have h : ((contactForm n u).comp (LinearMap.snd ℂ _ _)).comp (reverseRows U) =
      contactForm (n*3) (u ᵥ* mean U) := LinearMap.ext fun v => crossed U u v
  rw [conditional,gaussian_delete,h]

end XuGap.Su2Construction.Joint
end
