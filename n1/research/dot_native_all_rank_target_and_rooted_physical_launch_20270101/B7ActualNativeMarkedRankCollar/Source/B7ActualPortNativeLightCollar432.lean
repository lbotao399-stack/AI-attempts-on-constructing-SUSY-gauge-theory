import ActualPortAdjointColorHom432
import ActualPortNativeLightGaugePlaquette432

/-! Exact native matter plaquette norm equals the literal target adjoint
plaquette norm. Uses the already verified actual color unitary, finite
index re-enumeration, and the actual group plaquette, without importing
Paper.Step01's complete Mathlib or a global index theorem. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.SU YM.Lattice Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 700000

def actualPortNativeMatterReindexStar432 : Op YM.CF.SU.Slot ≃⋆ₐ[ℂ] Op (Fin 3):=
    { Matrix.reindexAlgEquiv ℂ ℂ actualPortSlotEquiv432 with map_star' _:=rfl, map_smul' a b:=rfl }

theorem actualPortNativeMatterAdjointNorm432 (u:YM.CF.SU.E):
    ‖actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 u)-1‖=‖(matter u).val-1‖:=by
  rw [←actualPortRealColorHomLiteral432]
  change ‖twist actualPortColorPauliUnitary432 (actualPortSymmetricSquareHom432 u).val-1‖=_
  rw [show twist actualPortColorPauliUnitary432 (actualPortSymmetricSquareHom432 u).val-1=
      twist actualPortColorPauliUnitary432 ((actualPortSymmetricSquareHom432 u).val-1) by rw [map_sub,map_one],twist_norm]
  have he:actualPortNativeMatterReindexStar432 (matter u).val=(actualPortSymmetricSquareHom432 u).val:=actualPortActualMatterReindex432 u
  rw [←he,show actualPortNativeMatterReindexStar432 (matter u).val-1=
      actualPortNativeMatterReindexStar432 ((matter u).val-1) by rw [map_sub,map_one],StarAlgEquiv.norm_map]

theorem actualPortNativeMatterLightCollar432 {N:Side}(W:Bkg N)(hb:PlaqBound matter W (1/60)):
    ∀x:Site N,∀i j:Fin 4,i≠j→‖actualPortTargetAdjoint432
      (actualPortTargetPlaquette432 (actualPortNativeGaugeField432 W) x i j)-1‖≤1/60:=by
  intro x i j hij
  rw [←actualPortNativeLightPlaquette432 W x i j,actualPortNativeMatterAdjointNorm432]
  exact hb x i j hij
end
end Paper
#print axioms Paper.actualPortNativeMatterAdjointNorm432
#print axioms Paper.actualPortNativeMatterLightCollar432
