import ChargeLimit.MotionLaw

/-! The article's adjoint commutes with every Lorentz transformation
already at the finite matrix level. In particular covariance of the
vacuum row implies covariance of the entire Gram pairing. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Physical.Frames

def skewPlane : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]

lemma skew_adjugate (A : Matrix (Fin 2) (Fin 2) ℂ) :
    skewPlane * adjugate A = Aᵀ * skewPlane := by
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewPlane,Matrix.mul_apply,Fin.sum_univ_two]

lemma majorana_blocks : chargeConj * gamma 3 = blocks 0 skewPlane (-skewPlane) 0 := by
  rw [blocks_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chargeConj,gamma,Matrix.mul_apply,Fin.sum_univ_four,skewPlane]

theorem majorana_spinor (A : Spin) :
    (chargeConj * gamma 3) * (spinor A)ᴴ = (spinor A)ᵀ * (chargeConj * gamma 3) := by
  have ha : skewPlane * (A⁻¹).val = A.valᵀ * skewPlane := by
    rw [show (A⁻¹).val = adjugate A.val from Matrix.SpecialLinearGroup.coe_inv A,skew_adjugate]
  have hb : skewPlane * A.valᴴ = ((A⁻¹).valᴴ)ᵀ * skewPlane := by
    have he : adjugate (A⁻¹).valᴴ = A.valᴴ := by
      rw [← adjugate_conjTranspose,← show (A⁻¹⁻¹).val = adjugate (A⁻¹).val from
        Matrix.SpecialLinearGroup.coe_inv A⁻¹,inv_inv]
    rw [← he,skew_adjugate]
  have hs : (spinor A)ᴴ = blocks A.valᴴ 0 0 (A⁻¹).val := by
    simp only [spinor,blocks,conjTranspose_reindex,fromBlocks_conjTranspose,
      conjTranspose_zero,conjTranspose_conjTranspose]
  have ht : (spinor A)ᵀ = blocks A.valᵀ 0 0 ((A⁻¹).valᴴ)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [majorana_blocks,hs,ht,blocks_mul,blocks_mul]
  simp only [zero_mul,mul_zero,add_zero,zero_add,neg_mul,mul_neg,neg_zero,ha,hb]

lemma spinor_bar (A : Spin) (α δ : Fin 4) :
    ∑ β, star (spinor A α β) * (-(chargeConj * gamma 3) δ β) =
    ∑ β, (-(chargeConj * gamma 3) β α) * spinor A β δ := by
  have h := congrArg (fun M : Four => M δ α) (majorana_spinor A)
  simp only [Matrix.mul_apply,conjTranspose_apply,transpose_apply] at h
  simp only [mul_neg,neg_mul,Finset.sum_neg_distrib]
  simpa only [Matrix.mul_apply,mul_comm] using congrArg Neg.neg h

end ChargeLimit.Physical.Frames
