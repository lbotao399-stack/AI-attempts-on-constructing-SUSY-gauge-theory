import RkData

/-! The summed Gram form has exactly the simultaneous null directions. -/
noncomputable section
open Module
open scoped InnerProductSpace ComplexConjugate
namespace SectorRank
variable {V E ι A : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

omit [Fintype ι] in
theorem gram_apply (b : Basis ι ℂ V) (s : Finset A) (X : A → V →ₗ[ℂ] E)
    (v : V) (i : ι) :
    gram b s X v i = ∑ a ∈ s, ⟪X a (b i), X a v⟫_ℂ := by
  simp only [gram, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  rfl

theorem gram_kernel (b : Basis ι ℂ V) (s : Finset A) (X : A → V →ₗ[ℂ] E)
    (v : V) : v ∈ LinearMap.ker (gram b s X) ↔ ∀ a ∈ s, X a v = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hv
    have row (i : ι) : (∑ a ∈ s, ⟪X a (b i), X a v⟫_ℂ) = 0 := by
      rw [← gram_apply, hv]; rfl
    have orth (w : V) : (∑ a ∈ s, ⟪X a w, X a v⟫_ℂ) = 0 := by
      rw [← b.sum_repr w]
      simp only [map_sum, map_smul, sum_inner, inner_smul_left]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.mul_sum, row, mul_zero]
    have hn : (∑ a ∈ s, ‖X a v‖ ^ 2) = 0 := by
      simpa only [map_sum, map_zero, inner_self_eq_norm_sq] using
        congrArg (RCLike.re (K := ℂ)) (orth v)
    have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖X a v‖)).mp hn
    intro a ha
    simpa using zero a ha
  · intro h
    funext i
    rw [gram_apply]
    exact Finset.sum_eq_zero fun a ha => by rw [h a ha, inner_zero_right]

#print axioms SectorRank.gram_apply
#print axioms SectorRank.gram_kernel
end SectorRank
