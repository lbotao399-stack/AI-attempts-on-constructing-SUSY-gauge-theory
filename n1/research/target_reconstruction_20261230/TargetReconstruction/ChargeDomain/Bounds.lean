import TargetReconstruction.ChargeDomain.Smear
import TargetReconstruction.ChargeDomain.Order

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace TargetReconstruction.Charge
open MeasureTheory Filter Complex Paper Cone
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate FourierTransform
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Space → H ≃ₗᵢ[ℂ] H}

/-- The character inequalities compare the identity and all momenta with shifted energy. -/
theorem char_bounds (h : Rep U) (hs : ForwardCone U) (χ : alg U →ₐ[ℂ] ℂ)
    (f : Test) (μ : Fin 4) :
    ‖χ (smear h f)‖ ≤ ‖χ (smear h f + mom h f 3)‖ ∧
    ‖χ (mom h f μ)‖ ≤ ‖χ (smear h f + mom h f 3)‖ := by
  by_cases ht : ∃ g, χ (smear h g) ≠ 0
  · obtain ⟨g, hg⟩ := ht
    obtain ⟨w, hw⟩ := evaluation h χ g hg
    have hle := freq_le h hs χ hw μ
    have hp : 0 ≤ freq w 3 := (abs_nonneg _).trans hle
    rw [map_add, mom_eval h χ hw, mom_eval h χ hw, ← one_add_mul, norm_mul, norm_mul,
      ← ofReal_one, ← ofReal_add, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1 + freq w 3 by linarith)]
    exact ⟨le_mul_of_one_le_left (norm_nonneg _) (by linarith),
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)⟩
  push Not at ht
  simp [mom, ht]

/-- Shifted energy dominates the Hilbert norm and every directional generator on the axes. -/
theorem axis_bounds (h : Rep U) (hs : ForwardCone U) {ψ : H} {d : Fin 4 → H}
    (hd : ∀ μ, Gen U (unit μ) ψ (d μ)) (μ : Fin 4) :
    ‖ψ‖ ≤ ‖ψ + -I • d 3‖ ∧ ‖d μ‖ ≤ ‖ψ + -I • d 3‖ := by
  have he (f : Test) : ((smear h f + mom h f 3 : alg U) : H →L[ℂ] H) ψ =
      (smear h f : H →L[ℂ] H) (ψ + -I • d 3) := by
    rw [map_add, ← mom_apply h f (hd 3)]
    rfl
  constructor
  · apply of_smear h
    intro f
    rw [← he]
    exact compare h _ _ (fun χ => (char_bounds h hs χ f μ).1) ψ
  have hl : ‖-I • d μ‖ ≤ ‖ψ + -I • d 3‖ := by
    apply of_smear h
    intro f
    rw [← he, ← mom_apply h f (hd μ)]
    exact compare h _ _ (fun χ => (char_bounds h hs χ f μ).2) ψ
  simpa [norm_smul] using hl

end
end TargetReconstruction.Charge
