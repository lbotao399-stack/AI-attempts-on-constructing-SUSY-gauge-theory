import BoostTensor

/-! # Component identity for the left Weyl charge -/
namespace Paper
open Matrix
noncomputable section
variable (A : SpecialLinearGroup (Fin 2) ℂ)
set_option maxHeartbeats 1100000

theorem spinor_upper_mul (M : Matrix (Fin 4) (Fin 4) ℂ) (α : Fin 2) (b : Fin 4) :
    (spinor A * M) (Fin.castAdd 2 α) b =
      ∑ β : Fin 2, A.val α β * M (Fin.castAdd 2 β) b := by
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
  rw [Matrix.mul_apply,← e.sum_comp,Fintype.sum_sum_type]
  have hl (x : Fin 2) : spinor A (Fin.castAdd 2 α) (e (Sum.inl x)) = A.val α x := by
    change spinor A (e (Sum.inl α)) (e (Sum.inl x)) = _
    unfold spinor
    rw [reindex_apply,submatrix_apply,e.symm_apply_apply,e.symm_apply_apply,fromBlocks_apply₁₁]
  have hr (x : Fin 2) : spinor A (Fin.castAdd 2 α) (e (Sum.inr x)) = 0 := by
    change spinor A (e (Sum.inl α)) (e (Sum.inr x)) = _
    unfold spinor
    rw [reindex_apply,submatrix_apply,e.symm_apply_apply,e.symm_apply_apply,fromBlocks_apply₁₂,Matrix.zero_apply]
  simp only [hl,hr,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem boosted_current_entry (z y : ℂ) (r s b : Fin 4) (α : Fin 2) :
    (∑ ρ, ∑ σ, ∑ δ, currentMatrix z y ρ σ 3 (Fin.castAdd 2 α) δ *
      covariance A (.strength ρ σ δ) (.strength r s b)) =
    ∑ μ, ∑ β : Fin 2, ((lorentz A⁻¹ 3 μ : ℂ) * (A⁻¹).val α β) *
      currentMatrix z y r s μ (Fin.castAdd 2 β) b := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M (Fin.castAdd 2 α) b)
    (boosted_current_matrix A z y r s)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,spinor_upper_mul] at h
  simp only [Matrix.mul_apply,Finset.mul_sum] at h
  simp only [covariance,mul_assoc,mul_left_comm,mul_comm] at h ⊢
  exact h

end
end Paper
