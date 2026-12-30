import SectorGap.WordPanel

/-!
# Lifting a homogeneous field without increasing its dimension

The lattice involution preserves each raw level. A field of a fixed
parity has a representative of that parity in this same level, even
when the original representative has components in both parities.
-/

noncomputable section
namespace SectorGap.Fit
variable {L V : Type*} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup V] [Module ℂ V]

theorem parity_lift (B : L →ₗ[ℂ] L) (bb : ∀ u, B (B u) = u) (π : L →ₗ[ℂ] V)
    {M : Submodule ℂ L} (cut : ∀ u ∈ M, B u ∈ M)
    (u : L) (hu : u ∈ M) (pure : π (B u) = π u ∨ π (B u) = -π u) :
    ∃ v ∈ M, π v = π u ∧ (B v = v ∨ B v = -v) := by
  have half (w : V) : (2 : ℂ)⁻¹ • (w+w) = w := by
    rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rcases pure with h | h
  · refine ⟨(2 : ℂ)⁻¹ • (u + B u),M.smul_mem _ (M.add_mem hu (cut _ hu)),?_,.inl ?_⟩
    · rw [map_smul,map_add,h,half]
    · rw [map_smul,map_add,bb,add_comm]
  · refine ⟨(2 : ℂ)⁻¹ • (u - B u),M.smul_mem _ (M.sub_mem hu (cut _ hu)),?_,.inr ?_⟩
    · rw [map_smul,map_sub,h,sub_neg_eq_add,half]
    · rw [map_smul,map_sub,bb,← smul_neg,neg_sub]

#print axioms SectorGap.Fit.parity_lift
end SectorGap.Fit
