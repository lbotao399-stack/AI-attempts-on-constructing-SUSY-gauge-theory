import TargetReconstruction.ConeFromCharges.Character

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace TargetReconstruction.Charge
open MeasureTheory Filter Complex Paper Cone
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate FourierTransform
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Space → H ≃ₗᵢ[ℂ] H}

/-- A nonnegative value under every character implies positivity for a self-adjoint operator. -/
theorem positive (h : Rep U) (X : alg U) (hx : IsSelfAdjoint (X : H →L[ℂ] H))
    (hc : ∀ χ : alg U →ₐ[ℂ] ℂ, 0 ≤ (χ X).re) : 0 ≤ (X : H →L[ℂ] H) := by
  letI : CommCStarAlgebra (alg U) :=
    { StarSubalgebra.cstarAlgebra (alg U) with mul_comm := fun a b => Subtype.ext (alg_comm h a.2 b.2) }
  apply (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) _ hx).mpr
  intro x hmem
  have hmem' : (x : ℂ) ∈ spectrum ℂ X := by
    rw [StarSubalgebra.spectrum_eq]
    exact (spectrum.algebraMap_mem_iff ℂ).mpr hmem
  obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hmem'
  have p := hc (WeakDual.CharacterSpace.toAlgHom φ)
  change 0 ≤ (φ X).re at p
  rw [hφ, ofReal_re] at p
  exact p

/-- Pointwise comparison of character norms gives a norm bound on every vector. -/
theorem compare (h : Rep U) (A B : alg U)
    (hc : ∀ χ : alg U →ₐ[ℂ] ℂ, ‖χ A‖ ≤ ‖χ B‖) (ψ : H) :
    ‖(A : H →L[ℂ] H) ψ‖ ≤ ‖(B : H →L[ℂ] H) ψ‖ := by
  have hp : 0 ≤ star (B : H →L[ℂ] H) * (B : H →L[ℂ] H) -
      star (A : H →L[ℂ] H) * (A : H →L[ℂ] H) := by
    apply positive h (star B * B - star A * A)
    · exact (IsSelfAdjoint.star_mul_self _).sub (IsSelfAdjoint.star_mul_self _)
    intro χ
    rw [map_sub, map_mul, map_mul, char_star, char_star,
      mul_comm (conj _), mul_comm (conj _), mul_conj, mul_conj,
      Complex.sub_re, ofReal_re, ofReal_re, normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hc χ) 2)
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hp
  have p := hp.re_inner_nonneg_right ψ
  rw [sub_apply, inner_sub_right, mul_apply_eq_comp,
    mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, map_sub, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at p
  simp only [sq, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero] at p
  nlinarith [norm_nonneg ((B : H →L[ℂ] H) ψ)]

end
end TargetReconstruction.Charge
