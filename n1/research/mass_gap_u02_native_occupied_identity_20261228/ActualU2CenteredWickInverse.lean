import XuGap.ActualU2ActualParticleHoleWick
namespace XuGap.ActualU2CenteredWickInverse
noncomputable section
open CliffordAlgebra ActualU2LinearParticleHole ActualU2PairParticleHole ActualU2FieldExteriorRepresentation ActualU2ReferenceBra ActualU2ActualParticleHoleWick
variable {p K:ℕ}
def contactRemoval (plus:Fin p→Bool):PFock p≃ₗ[ℂ]PFock p :=
  changeFormEquiv (contactB_zeroQuadratic plus)
theorem contactRemoval_inverse (plus:Fin p→Bool) (x:PFock p):
    changeForm (contactB_zeroQuadratic plus) ((contactRemoval plus).symm x)=x :=
  (contactRemoval plus).apply_symm_apply x
theorem centered_wick_inverse_all_degrees (plus:Fin p→Bool) (e:Fin K≃PlusSlot plus)
    (x z:PFock p):
    pairedReferenceBra plus e (xExterior plus (reverse x) z)=
      pairedReferenceBra plus e
        (fieldExterior plus (reverse ((contactRemoval plus).symm x)) z) := by
  rw [actual_pair_wick_all_degrees,contactRemoval_inverse]
#print axioms contactRemoval_inverse
#print axioms centered_wick_inverse_all_degrees
end
end XuGap.ActualU2CenteredWickInverse
