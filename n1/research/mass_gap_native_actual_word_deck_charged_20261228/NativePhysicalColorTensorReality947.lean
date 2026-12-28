import XuGap.NativePhysicalColorTensor947
namespace XuGap.NativePhysicalColorTensorReality947
noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open XuGap.NativePhysicalColorTensor947
open XuGap.NativeColorMatrixBridge947
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.ActualNativeColorNorm XuGap.ActualNativeSpinColorLift XuGap.MagneticSpin947

theorem spinColumn_inner_sum (u v:PhysSC):
    ⟪u,v⟫_ℂ=∑ s:Fin 4,⟪spinColumn u s,spinColumn v s⟫_ℂ:=by
  rw [PiLp.inner_apply]
  simp_rw [PiLp.inner_apply]
  change (∑ i:Fin 3,∑ s:Fin 4,⟪u i s,v i s⟫_ℂ)=
    ∑ s:Fin 4,∑ i:Fin 3,⟪u i s,v i s⟫_ℂ
  exact Finset.sum_comm

theorem colorAction_star (A:ColorLin):star (colorAction A)=colorAction (star A):=by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rw [spinColumn_inner_sum,spinColumn_inner_sum]
  simp only [colorAction_column,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

theorem colorAd_one:colorAd (1:U)=1:=by
  apply ContinuousLinearMap.ext
  intro v
  change vecOf ((1:NativeColorMatrixBridge947.Mat)*matOf v*1)=v
  rw [one_mul,mul_one,vecOf_matOf]

theorem colorAd_star (u:U) (hu:SU u):star (colorAd u)=colorAd u⁻¹:=by
  let A:=colorAd u
  let B:=colorAd u⁻¹
  have hAB:A*B=1:=by unfold A B;rw [←colorAd_mul,mul_inv_cancel,colorAd_one]
  let I:Color→ₗᵢ[ℂ]Color:=⟨A.toLinearMap,colorAd_isometry u hu⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  change ⟪v,A w⟫_ℂ=⟪B v,w⟫_ℂ
  have h: A (B v)=v:=by change (A*B) v=v;rw [hAB];rfl
  calc
    _=⟪A (B v),A w⟫_ℂ:=congrArg (fun z:Color=>⟪z,A w⟫_ℂ) h.symm
    _=_:=I.inner_map_map _ _

theorem physicalAdjoint_star (u:U) (hu:SU u):star (physicalAdjoint u)=physicalAdjoint u⁻¹:=by
  unfold physicalAdjoint
  rw [colorAction_star,colorAd_star u hu]

theorem physicalAdjoint_one:physicalAdjoint (1:U)=1:=by
  rw [physicalAdjoint,colorAd_one,colorAction_one]

end
end XuGap.NativePhysicalColorTensorReality947
#print axioms XuGap.NativePhysicalColorTensorReality947.spinColumn_inner_sum
#print axioms XuGap.NativePhysicalColorTensorReality947.colorAction_star
#print axioms XuGap.NativePhysicalColorTensorReality947.colorAd_one
#print axioms XuGap.NativePhysicalColorTensorReality947.colorAd_star
#print axioms XuGap.NativePhysicalColorTensorReality947.physicalAdjoint_star
#print axioms XuGap.NativePhysicalColorTensorReality947.physicalAdjoint_one
