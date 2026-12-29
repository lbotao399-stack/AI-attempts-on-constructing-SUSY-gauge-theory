import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace XuGap.NativeSchwartz
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
open scoped InnerProductSpace

/-- Rank-one null mixed charge bracket forces the antisymmetric
spinor component of the actual q-current vector to vanish. -/
theorem originalU11NullCurrentSpin851 (s₀ s₁:ℂ) (q₀ q₁:H) (C:ℝ)
    (h:∀ t₀ t₁:ℂ, ‖t₀ • q₀+t₁ • q₁‖^2≤C*‖t₀*s₀+t₁*s₁‖^2):
    s₁ • q₀-s₀ • q₁=0 := by
  have hg := h s₁ (-s₀)
  have hz : s₁*s₀+(-s₀)*s₁=0 := by ring
  rw [hz,norm_zero,zero_pow (by decide),mul_zero,neg_smul,←sub_eq_add_neg] at hg
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (s₁ • q₀-s₀ • q₁)])

/-- The same result is literally the one-dimensional spinor direction,
not a choice of basis used to fit the tensor. -/
theorem originalU11NullCurrentLine851 (s₀ s₁:ℂ) (q₀ q₁:H)
    (hs:s₀≠0∨s₁≠0) (h:s₁ • q₀-s₀ • q₁=0):
    ∃ v:H,q₀=s₀ • v ∧ q₁=s₁ • v := by
  rw [sub_eq_zero] at h
  rcases hs with hs|hs
  · refine ⟨s₀⁻¹ • q₀,?_ ,?_⟩
    · rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
    · calc
        q₁=s₀⁻¹ • (s₀ • q₁):=by rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
        _=s₀⁻¹ • (s₁ • q₀):=by rw [h]
        _=s₁ • (s₀⁻¹ • q₀):=smul_comm _ _ _
  · refine ⟨s₁⁻¹ • q₁,?_ ,?_⟩
    · calc
        q₀=s₁⁻¹ • (s₁ • q₀):=by rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
        _=s₁⁻¹ • (s₀ • q₁):=by rw [h]
        _=s₀ • (s₁⁻¹ • q₁):=smul_comm _ _ _
    · rw [smul_smul,mul_inv_cancel₀ hs,one_smul]

#print axioms originalU11NullCurrentSpin851
#print axioms originalU11NullCurrentLine851
end XuGap.NativeSchwartz
