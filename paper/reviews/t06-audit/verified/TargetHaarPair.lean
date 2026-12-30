import Paper.Haar
import Mathlib.MeasureTheory.Group.Prod

/-! Exact Haar two-hop shear for the target fine gauge link pairs. -/
namespace Paper
open MeasureTheory
noncomputable section

def targetHopPair : SU2 × SU2 ≃ᵐ SU2 × SU2 :=
  (MeasurableEquiv.shearMulRight SU2).trans MeasurableEquiv.prodComm

lemma targetHopPair_apply (u : SU2 × SU2) :
    targetHopPair u = (u.1 * u.2, u.1) := rfl

lemma targetHopPair_symm_apply (v : SU2 × SU2) :
    targetHopPair.symm v = (v.2, v.2⁻¹ * v.1) := rfl

theorem targetHopPair_preserves :
    MeasurePreserving targetHopPair (haar.prod haar) (haar.prod haar) := by
  change MeasurePreserving (Prod.swap ∘ fun z : SU2 × SU2 => (z.1, z.1 * z.2))
    (haar.prod haar) (haar.prod haar)
  exact Measure.measurePreserving_swap.comp (measurePreserving_prod_mul haar haar)

theorem targetHopPair_integral (f : SU2 × SU2 → ℂ) :
    (∫ u, f (u.1 * u.2,u.1) ∂(haar.prod haar)) = ∫ v, f v ∂(haar.prod haar) :=
  targetHopPair_preserves.integral_comp targetHopPair.measurableEmbedding f

end
#print axioms targetHopPair_apply
#print axioms targetHopPair_symm_apply
#print axioms targetHopPair_preserves
#print axioms targetHopPair_integral
end Paper

