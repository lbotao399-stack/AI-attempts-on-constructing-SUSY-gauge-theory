import EbOrder

/-! Recover the norm estimate for any field realizing the scalar form. -/
noncomputable section
open scoped InnerProductSpace SchwartzMap
open GoT GoT.Theory
namespace InsertionEstimate

theorem field : FieldClaim := by
  intro T B a q V
  obtain ⟨N,C,s,p,b⟩ := a V
  refine ⟨N,C,s,fun f v => ?_⟩
  have h := b f v (T.field V f v)
  rw [q,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two] at h
  by_cases z : (T.field V f v : T.H) = 0
  · rw [z,norm_zero]
    exact mul_nonneg (mul_nonneg p (apply_nonneg _ _)) (norm_nonneg _)
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr z)

#print axioms InsertionEstimate.field
end InsertionEstimate
