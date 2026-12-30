import Paper.Symmetry
import Step08SpinLiftAlgebraKernel
namespace Paper
open Matrix Complex
noncomputable section

/-- The verified Clifford algebra proof instantiated with the literal current
author matrices (not a copied gamma convention). -/
theorem actual_author_reflection_quarter_binding (μ : Fin 4) :
    let S := I • (gammaFive*gamma μ)
    let R := I • gammaFive
    S*S=1 ∧ Sᵀ*chargeConj*S=chargeConj ∧ S*gammaFive*S= -gammaFive ∧
      S*gamma μ*S= -gamma μ ∧ Rᵀ*chargeConj*R= -chargeConj ∧
      Rᵀ*(chargeConj*gammaFive)*R= -(chargeConj*gammaFive) ∧
      Rᵀ*(chargeConj*gamma μ)*R=chargeConj*gamma μ := by
  have hg : gamma μ * gamma μ=1 := YM.CF.gammaOne μ
  have hpg : gammaFive*gamma μ= -(gamma μ*gammaFive) := YM.CF.gradingSwap μ
  have hgp : gamma μ*gammaFive= -(gammaFive*gamma μ) := by rw [hpg,neg_neg]
  exact clifford_reflection_quarter_algebra chargeConj gammaFive (gamma μ)
    five_sq hg hgp five_transpose five_charge (gamma_charge μ)

theorem actual_author_reflection_all_gamma (μ ν : Fin 4) :
    (I • (gammaFive*gamma μ))*gamma ν*(I • (gammaFive*gamma μ))=
      if μ=ν then -gamma ν else gamma ν := by
  by_cases h : μ=ν
  · subst ν
    rw [if_pos rfl]
    exact (actual_author_reflection_quarter_binding μ).2.2.2.1
  · rw [if_neg h]
    exact clifford_reflection_other_gamma gammaFive (gamma μ) (gamma ν)
      (actual_author_reflection_quarter_binding μ).1 (YM.CF.gammaSwap μ ν h) (YM.CF.gradingSwap ν)

#print axioms actual_author_reflection_quarter_binding
#print axioms actual_author_reflection_all_gamma
end
end Paper
