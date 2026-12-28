import XuGap.ActualPhysicalShellRotate
import XuGap.ActualCenterPointTransport
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (a:L) (R:Spatial≃ₗᵢ[ℝ]Spatial) (ha:X.action.momentum a=spatialTurn R)
variable (F G:PointForm S.resolution.pieces)
 (hF:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (hG:∀ x y u v,G.read (x+y) (S.translate y u) (S.translate y v)=G.read x u v)
include ha hG in
theorem actualCenterRotation_point
    (hRot:∀ x u v,F.read x u v=G.read (X.action.position a x)
      (X.action.transform a u) (X.action.transform a v)) (E:ℝ) (x:Momentum):
    physicalPoint F E ((actualSpatialAxes R).symm x)=
      (ContinuousLinearMap.adjoint (actualRotationUnitary X a))*physicalPoint G E x*
        (actualRotationUnitary X a):=by
  let W:=actualRotationUnitary X a
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,
    physicalPoint_element,hRot]
  have h (w:H):X.action.transform a ((S.input E).includeBand w)=(S.input E).includeBand (W w):=by
    apply Subtype.ext
    change (X.action.motion a).W (S.cut E w)=S.cut E ((X.action.motion a).W w)
    exact (actualRotation_cut X a R ha E w).symm
  rw [h,h,←physicalPoint_element]
  have hpos:=actualRotation_move X a R ha x
  have hneg:S.move (-((X.action.position a) ((actualSpatialAxes R).symm x)))=S.move (-x):=by
    have hh:=actualRotation_move X a R ha (-x)
    simpa only [map_neg] using hh
  rw [actualCenterPoint_transport G hG E ((X.action.position a) ((actualSpatialAxes R).symm x)),
    actualCenterPoint_transport G hG E x,S.transport_apply,S.transport_apply,hpos,hneg]
include ha hF hG in
theorem actualCenterRotation_shell
    (hRot:∀ x u v,F.read x u v=G.read (X.action.position a x)
      (X.action.transform a u) (X.action.transform a v))
    {E:ℝ} (hE:0≤E) (θ:ℝ) (f:𝓢(Momentum,ℂ)):
    ‖shellRead f θ (S.moving (physicalPoint F E 0) E 1)‖≤
      ‖shellRead (actualRotateTest (actualSpatialAxes R) f) θ
        (S.moving (physicalPoint G E 0) E 1)‖:=by
  let Y:=physicalPoint F E 0
  let Z:=physicalPoint G E 0
  let A:=S.moving Y E 1
  let B:=S.moving Z E 1
  let W:=actualRotationUnitary X a
  let Push:(H→L[ℂ] H)→L[ℂ](H→L[ℂ] H):=ContinuousLinearMap.mulLeftRight ℂ _ (ContinuousLinearMap.adjoint W) W
  obtain ⟨grid⟩:=band_grid hE
  let T:TransferBand E A:=by simpa using grid.transfer S Y hE (by norm_num:0≤(1:ℝ))
  have h:=actualTransferRotate_read T (actualSpatialAxes R) θ f
  change ‖shellRead f θ A‖≤‖shellRead (actualRotateTest (actualSpatialAxes R) f) θ B‖
  rw [h]
  have hEq:∀ x,A ((actualSpatialAxes R).symm x)=Push (B x):=by
    intro x
    unfold A B Y Z
    rw [actualCenterPoint_moving F hF,actualCenterPoint_moving G hG]
    exact actualCenterRotation_point X a R ha F G hG hRot E x
  simp_rw [hEq]
  unfold shellRead
  simp_rw [←map_smul]
  rw [Push.integral_comp_comm ((S.moving_regular Z hE 1).integrable (inverseKernel _) θ)]
  have hW:‖W‖≤1:=actualRotationUnitary_contract X a
  have hW':‖ContinuousLinearMap.adjoint W‖≤1:=by simpa only [LinearIsometryEquiv.norm_map] using hW
  change ‖(ContinuousLinearMap.adjoint W)*(∫ x,inverseKernel (actualRotateTest (actualSpatialAxes R) f) x • B (shellShift θ x))*W‖≤_
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hW).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hW')))
#print axioms XuGap.actualCenterRotation_point
#print axioms XuGap.actualCenterRotation_shell
end XuGap
