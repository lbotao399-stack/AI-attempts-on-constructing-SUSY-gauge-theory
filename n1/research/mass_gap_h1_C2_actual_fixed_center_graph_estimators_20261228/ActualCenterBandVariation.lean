import XuGap.ActualCenterOddVariations
import XuGap.ActualCenterPointTransport
import XuGap.BandActions
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (F G B:PointForm S.resolution.pieces)
 (hF:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (hG:∀ x y u v,G.read (x+y) (S.translate y u) (S.translate y v)=G.read x u v)
 (hB:∀ x y u v,B.read (x+y) (S.translate y u) (S.translate y v)=B.read x u v)
 (A C D:SpaceTest→Module.End ℂ S.resolution.smooth)
 (hA:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→∀ u v:S.resolution.smooth,⟪(u:H),(A f v:H)⟫_ℂ=∫ y,f y*F.read y u v)
 (hC:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→∀ u v:S.resolution.smooth,⟪(u:H),(C f v:H)⟫_ℂ=∫ y,f y*G.read y u v)
 (hD:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→∀ u v:S.resolution.smooth,⟪(u:H),(D f v:H)⟫_ℂ=∫ y,f y*B.read y u v)
 (hQVar:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→gradedDiff (X.fields.susy.Q 0) (A f) false=C f)
 (hBVar:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→gradedDiff (X.fields.susy.bar 0) (A f) false=D f)
 {E:ℝ} (he:0≤E)
include hA hC hQVar in
theorem actualCenterBand_Q (x:Momentum):
    bandAct (X.fields.susy.cutQ X.energy he 0) false (physicalPoint F E x)=
      descentPhase • physicalPoint G E x:=by
  let U₀:=X.fields.susy
  let U:=physicalPoint F E x
  let Q:=U₀.cutQ X.energy he 0
  let J:=U₀.cutBar X.energy he 0
  have ha:ContinuousLinearMap.adjoint Q=J:=U₀.cut_adjoint X.energy he 0
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(descentPhase • (Q*U-U*Q)) v⟫_ℂ=_
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,ContinuousLinearMap.smul_apply,inner_smul_right]
  congr 1
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ←ContinuousLinearMap.adjoint_inner_left,ha]
  unfold U
  rw [physicalPoint_element,physicalPoint_element,physicalPoint_element]
  have hq (w:H):(S.input E).includeBand (Q w)=U₀.Q 0 ((S.input E).includeBand w):=
    Subtype.ext (U₀.preserve X.energy he (X.energy.core_fixed he w) 0).1
  have hb (w:H):(S.input E).includeBand (J w)=U₀.bar 0 ((S.input E).includeBand w):=
    Subtype.ext (U₀.preserve X.energy he (X.energy.core_fixed he w) 0).2
  rw [hq,hb]
  exact (actualCenter_evenVariation_matrix F G A C hA hC (U₀.Q 0) (U₀.bar 0) (U₀.adj 0) hQVar
    x ((S.input E).includeBand u) ((S.input E).includeBand v)).symm
include hA hD hBVar in
theorem actualCenterBand_bar (x:Momentum):
    bandAct (X.fields.susy.cutBar X.energy he 0) false (physicalPoint F E x)=
      descentPhase • physicalPoint B E x:=by
  let U₀:=X.fields.susy
  let U:=physicalPoint F E x
  let Q:=U₀.cutBar X.energy he 0
  let J:=U₀.cutQ X.energy he 0
  have ha:ContinuousLinearMap.adjoint Q=J:=by
    unfold Q J
    rw [←U₀.cut_adjoint X.energy he 0,ContinuousLinearMap.adjoint_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(descentPhase • (Q*U-U*Q)) v⟫_ℂ=_
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,ContinuousLinearMap.smul_apply,inner_smul_right]
  congr 1
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ←ContinuousLinearMap.adjoint_inner_left,ha]
  unfold U
  rw [physicalPoint_element,physicalPoint_element,physicalPoint_element]
  have hq (w:H):(S.input E).includeBand (Q w)=U₀.bar 0 ((S.input E).includeBand w):=
    Subtype.ext (U₀.preserve X.energy he (X.energy.core_fixed he w) 0).2
  have hb (w:H):(S.input E).includeBand (J w)=U₀.Q 0 ((S.input E).includeBand w):=
    Subtype.ext (U₀.preserve X.energy he (X.energy.core_fixed he w) 0).1
  rw [hq,hb]
  exact (actualCenter_evenVariation_matrix F B A D hA hD (U₀.bar 0) (U₀.Q 0) (U₀.adj_bar 0) hBVar
    x ((S.input E).includeBand u) ((S.input E).includeBand v)).symm
include hF hG hA hC hQVar in
theorem actualCenterMoving_Q (x:Momentum):
    bandAct (X.fields.susy.cutQ X.energy he 0) false (S.moving (physicalPoint F E 0) E 1 x)=
      descentPhase • S.moving (physicalPoint G E 0) E 1 x:=by
  rw [actualCenterPoint_moving F hF E x,actualCenterPoint_moving G hG E x]
  exact actualCenterBand_Q X F G A C hA hC hQVar he x
include hF hB hA hD hBVar in
theorem actualCenterMoving_bar (x:Momentum):
    bandAct (X.fields.susy.cutBar X.energy he 0) false (S.moving (physicalPoint F E 0) E 1 x)=
      descentPhase • S.moving (physicalPoint B E 0) E 1 x:=by
  rw [actualCenterPoint_moving F hF E x,actualCenterPoint_moving B hB E x]
  exact actualCenterBand_bar X F B A D hA hD hBVar he x
#print axioms XuGap.actualCenterMoving_Q
#print axioms XuGap.actualCenterMoving_bar
#print axioms XuGap.actualCenterBand_Q
#print axioms XuGap.actualCenterBand_bar
end XuGap
