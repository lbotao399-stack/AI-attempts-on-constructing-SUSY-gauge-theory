import Step19DirectionalMomentum
import Step19TranslationDerivative

namespace Paper
open Matrix Complex
noncomputable section
set_option simprocs false

theorem directionalMomentum_sum {T : QuantumTheory} (h : IsWightman T)
    (b : Space) (ψ : T.domain) :
    T.directionalMomentum b ψ = ∑ μ : Fin 4, b μ • T.momentum μ ψ := by
  unfold QuantumTheory.directionalMomentum QuantumTheory.momentum
  rw [(translation_hasDerivAt_sum h b ψ).deriv]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [smul_add]
  rw [smul_comm (-I) (b 0), smul_comm (-I) (b 1),
    smul_comm (-I) (b 2), smul_comm (-I) (b 3)]

/-- The component identity of the actual momentum vector on the
stated invariant domain follows from the actual Poincare group law,
its strong continuity, and the four given generator derivatives. -/
theorem lorentz_momentum_components {T : QuantumTheory} (h : IsWightman T)
    (A : SpecialLinearGroup (Fin 2) ℂ) (μ : Fin 4) (ψ : T.domain) :
    (∑ ν : Fin 4, (lorentz A ν μ) • T.momentum ν (T.poincare 0 A ψ)) =
       T.poincare 0 A (T.momentum μ ψ) := by
  let w : Space := WithLp.toLp 2 (lorentz A *ᵥ (EuclideanSpace.single μ (1:ℝ)).ofLp)
  let χ : T.domain := ⟨T.poincare 0 A ψ, h.poincare_domain 0 A ψ ψ.property⟩
  have eq := lorentz_directionalMomentum_covariant h A μ ψ
  change T.directionalMomentum w χ = _ at eq
  rw [directionalMomentum_sum h w χ] at eq
  have hw (ν : Fin 4) : w ν = lorentz A ν μ := by
    change (lorentz A *ᵥ (EuclideanSpace.single μ (1:ℝ)).ofLp) ν = _
    rw [Matrix.mulVec]
    simp [dotProduct]
  simpa only [hw, χ] using eq

end
end Paper
#print axioms Paper.directionalMomentum_sum
#print axioms Paper.lorentz_momentum_components
