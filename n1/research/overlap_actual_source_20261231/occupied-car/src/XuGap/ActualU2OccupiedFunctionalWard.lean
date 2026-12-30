import XuGap.ActualU2OccupiedWardOperators
import XuGap.ActualU2ActualParticleHoleWick
namespace XuGap.ActualU2OccupiedFunctionalWard
noncomputable section
open scoped BigOperators
open CliffordAlgebra ActualU2ExteriorCAR ActualU2PairParticleHole ActualU2FieldExteriorRepresentation
open ActualU2LinearParticleHole ActualU2PhysicalTopFunctional ActualU2ActualParticleHoleWick ActualU2WickNormalOrdering
open ActualU2OccupiedWardOperators ActualU2ReferenceBra
variable {p K:ℕ}
def rawFunctional (plus:Fin p→Bool) (e:Fin K≃PlusSlot plus) (ψ:PFock p):PFock p→ₗ[ℂ]ℂ where
  toFun x:=pairedReferenceBra plus e (fieldExterior plus (reverse x) ψ)
  map_add' x y:=by simp [map_add,LinearMap.add_apply]
  map_smul' c x:=by simp [map_smul,LinearMap.smul_apply]
theorem field_y_car (plus:Fin p→Bool) (v:PVec p) (d:Module.Dual ℂ (PVec p)) :
    anti (fieldLinear plus v) (yDual plus d)=d v • (1:PEnd p) := by
  have hy : anti (yDual plus (contactB plus v)) (yDual plus d)=0 :=
    yy_linear_anti plus _ _
  have hx:=xy_linear_car plus v d
  change anti (xLinear plus v-yDual plus (contactB plus v)) (yDual plus d)=_
  have he (x y z:PEnd p):anti (x-y) z=anti x z-anti y z := by unfold anti; rw [sub_mul,mul_sub]; abel
  rw [he,hx,hy,sub_zero]
theorem raw_functional_ward (plus:Fin p→Bool) (e:Fin K≃PlusSlot plus) (ψ:PFock p)
    (A:PVec p→ₗ[ℂ]PVec p)
    (h:∀ v,yDual plus (dualOf v) ψ=fieldLinear plus (A v) ψ) (v:PVec p) (x:PFock p):
    rawFunctional plus e ψ (annihilation (dualOf v) x)=
      rawFunctional plus e ψ (creation (A v) x) := by
  have hcar (u:PVec p) (d:Module.Dual ℂ (PVec p)) (z:PFock p):
      fieldExterior plus (ExteriorAlgebra.ι ℂ u) (yDual plus d z)+
      yDual plus d (fieldExterior plus (ExteriorAlgebra.ι ℂ u) z)=d u • z := by
    have hh:=field_y_car plus u d
    have he:=congrArg (fun f:PEnd p=>f z) hh
    change fieldLinear plus u (yDual plus d z)+yDual plus d (fieldLinear plus u z)=d u • z at he
    simpa [fieldExterior] using he
  have hh:=reverse_move_annihilation (fieldExterior plus) (yDual plus) (pairedReferenceBra plus e)
    hcar (refBra_yDual_zero plus e) (dualOf v) x ψ
  change pairedReferenceBra plus e (fieldExterior plus (reverse x) (yDual plus (dualOf v) ψ))=
    rawFunctional plus e ψ (annihilation (dualOf v) x) at hh
  rw [h] at hh
  rw [←hh]
  change _=pairedReferenceBra plus e (fieldExterior plus (reverse (ExteriorAlgebra.ι ℂ (A v)*x)) ψ)
  rw [reverse.map_mul,reverse_ι,map_mul,Module.End.mul_apply]
  simp [fieldExterior]
#print axioms field_y_car
#print axioms raw_functional_ward
end
end XuGap.ActualU2OccupiedFunctionalWard
