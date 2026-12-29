import XuGap.OriginalU05ConeRawWordGram851
namespace XuGap.NativeSchwartz
open scoped InnerProductSpace
noncomputable section
variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Original ForwardCone (23): the reflection matrix has already been
applied to the dotted raw variation in Sbar. Physical adjoint is minus Sbar.
The homogeneous sign multiplies the entire Ward sum, not just one summand. -/
theorem originalU05RawReflectionAdjoint851 (read : V →ₗ[ℂ] H)
    (q Sbar : V →ₗ[ℂ] V) (p : V → Bool)
    (hWard : ∀ u v : V,
      (if p u then (-1:ℂ) else 1) *
        (⟪read (Sbar u),read v⟫_ℂ + ⟪read u,read (q v)⟫_ℂ)=0) :
    ∀ u v : V, ⟪read (q u),read v⟫_ℂ = ⟪read u,read ((-Sbar) v)⟫_ℂ := by
  intro u v
  have hs : (if p v then (-1:ℂ) else 1) ≠ 0 := by split <;> norm_num
  have h := (mul_eq_zero.mp (hWard v u)).resolve_left hs
  have h0 : ⟪read v,read (q u)⟫_ℂ = -⟪read (Sbar v),read u⟫_ℂ := by
    rw [eq_neg_iff_add_eq_zero,add_comm]
    exact h
  have h1 := congrArg (starRingEnd ℂ) h0
  simpa only [inner_conj_symm,LinearMap.neg_apply,map_neg,inner_neg_right] using h1

#print axioms originalU05RawReflectionAdjoint851
end
end XuGap.NativeSchwartz
