import XuGap.ActualU2ReferenceBra
import XuGap.ActualU2FieldExteriorRepresentation
import XuGap.ActualU2WickNormalOrdering
namespace XuGap.ActualU2ActualParticleHoleWick
noncomputable section
open ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation ActualU2ReferenceBra ActualU2WickNormalOrdering
open CliffordAlgebra
variable {p K:ℕ} (plus:Fin p→Bool) (e:Fin K≃PlusSlot plus)
def pairedReferenceBra:PFock p→ₗ[ℂ]ℂ:=referenceBra K (plusRestriction plus e)
theorem refBra_yDual_zero (d:Module.Dual ℂ (PVec p)) (x:PFock p):
    pairedReferenceBra plus e (yDual plus d x)=0 := by
  change referenceBra K (plusRestriction plus e) ((∑ i,d (basisVec i) • yOp plus i) x)=0
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,actual_refBra_y_zero,smul_zero,Finset.sum_const_zero]
theorem actual_pair_wick_all_degrees (x z:PFock p) :
    pairedReferenceBra plus e (fieldExterior plus (reverse x) z)=
      pairedReferenceBra plus e (xExterior plus (reverse (changeForm (contactB_zeroQuadratic plus) x)) z) := by
  apply exterior_wick_normal_order (xExterior plus) (yDual plus) (pairedReferenceBra plus e)
  · intro u d y
    have hh:=xy_linear_car plus u d
    have h:=congrArg (fun f:PEnd p=>f y) hh
    change xLinear plus u (yDual plus d y)+yDual plus d (xLinear plus u y)=d u • y at h
    simpa only [xExterior_generator] using h
  · exact refBra_yDual_zero plus e
  · intro u y
    rw [fieldExterior_generator,LinearMap.sub_apply]
#print axioms refBra_yDual_zero
#print axioms actual_pair_wick_all_degrees
end
end XuGap.ActualU2ActualParticleHoleWick
