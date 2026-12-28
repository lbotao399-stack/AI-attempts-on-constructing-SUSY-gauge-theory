import XuGap.ActualTransferRotate
import XuGap.ActualPhysicalPointSample
import XuGap.MeshLimit
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (a:L) (R:Spatial≃ₗᵢ[ℝ]Spatial) (ha:X.action.momentum a=spatialTurn R)
include ha in
theorem actualRotation_cut (E:ℝ) (v:H):
    S.cut E ((X.action.motion a).W v)=(X.action.motion a).W (S.cut E v):=by
  unfold JointSpectrum.cut
  rw [(X.action.motion a).implement _ (energySymbol_bounded E)]
  rw [show energySymbol E ∘ X.action.momentum a=energySymbol E from funext (fun p=>by rw [Function.comp_apply,ha];rfl)]
include ha in
theorem actualRotation_move (x:Momentum):
    S.move ((X.action.position a) ((actualSpatialAxes R).symm x))=S.move x:=by
  unfold JointSpectrum.move JointSpectrum.U
  apply S.congr (translationWave_bounded _) (translationWave_bounded _)
  intro p hp
  let q:=spatialTurn R.symm p
  have hq:spatialTurn R q=p:=by unfold q spatialTurn;simp
  have h1:=X.action.dual a ((actualSpatialAxes R).symm x) q
  rw [ha,hq] at h1
  have h2:=actualOffsetPhase_rotate (actualSpatialAxes R) (jointVector q) x
  rw [actualSpatialAxes_joint,hq] at h2
  have h3:=scaled_phase 1 p x
  have h4:=scaled_phase 1 q ((actualSpatialAxes R).symm x)
  simp only [one_smul] at h3 h4
  rw [h3,h4] at h2
  exact h1.trans h2.symm
def actualRotationUnitary:H→L[ℂ] H:=(X.action.motion a).W.toLinearIsometry.toContinuousLinearMap
theorem actualRotationUnitary_contract:‖actualRotationUnitary X a‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖(X.action.motion a).W v‖≤1*‖v‖
  rw [(X.action.motion a).W.norm_map,one_mul]
include ha in
theorem actualRotation_point {i j:ι}
    (hRot:∀ x u v,(X.fields.form i).read x u v=(X.fields.form j).read (X.action.position a x)
      (X.action.transform a u) (X.action.transform a v)) (E:ℝ) (x:Momentum):
    physicalPoint (X.fields.form i) E ((actualSpatialAxes R).symm x)=
      (ContinuousLinearMap.adjoint (actualRotationUnitary X a))*physicalPoint (X.fields.form j) E x*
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
  rw [actualPhysicalPoint_transport X j E ((X.action.position a) ((actualSpatialAxes R).symm x)),
    actualPhysicalPoint_transport X j E x,S.transport_apply,S.transport_apply,hpos,hneg]
include ha in
theorem actualRotation_shell {i j:ι}
    (hRot:∀ x u v,(X.fields.form i).read x u v=(X.fields.form j).read (X.action.position a x)
      (X.action.transform a u) (X.action.transform a v))
    {E:ℝ} (hE:0≤E) (θ:ℝ) (f:𝓢(Momentum,ℂ)):
    ‖shellRead f θ (S.moving (physicalPoint (X.fields.form i) E 0) E 1)‖≤
      ‖shellRead (actualRotateTest (actualSpatialAxes R) f) θ
        (S.moving (physicalPoint (X.fields.form j) E 0) E 1)‖:=by
  let Y:=physicalPoint (X.fields.form i) E 0
  let Z:=physicalPoint (X.fields.form j) E 0
  let A:=S.moving Y E 1
  let B:=S.moving Z E 1
  let W:=actualRotationUnitary X a
  let Push:(H→L[ℂ] H)→L[ℂ](H→L[ℂ] H):=ContinuousLinearMap.mulLeftRight ℂ _ (ContinuousLinearMap.adjoint W) W
  obtain ⟨grid⟩:=band_grid hE
  let T:TransferBand E A:=by simpa using grid.transfer S Y hE (by norm_num:0≤(1:ℝ))
  have h:=actualTransferRotate_read T (actualSpatialAxes R) θ f
  change ‖shellRead f θ A‖≤‖shellRead (actualRotateTest (actualSpatialAxes R) f) θ B‖
  rw [h]
  have hp (k:ι) (x:Momentum):S.moving (physicalPoint (X.fields.form k) E 0) E 1 x=physicalPoint (X.fields.form k) E x:=by
    unfold JointSpectrum.moving
    rw [one_smul,show compressed (S.cut E) (physicalPoint (X.fields.form k) E 0)=
      physicalPoint (X.fields.form k) E 0 from physicalPoint_nested _ le_rfl _,←actualPhysicalPoint_transport X k E x]
  have hEq:∀ x,A ((actualSpatialAxes R).symm x)=Push (B x):=by
    intro x
    unfold A B Y Z
    rw [hp,hp]
    exact actualRotation_point X a R ha hRot E x
  simp_rw [hEq]
  unfold shellRead
  simp_rw [←map_smul]
  rw [Push.integral_comp_comm ((S.moving_regular Z hE 1).integrable (inverseKernel _) θ)]
  have hW:‖W‖≤1:=actualRotationUnitary_contract X a
  have hW':‖ContinuousLinearMap.adjoint W‖≤1:=by simpa only [LinearIsometryEquiv.norm_map] using hW
  change ‖(ContinuousLinearMap.adjoint W)*(∫ x,inverseKernel (actualRotateTest (actualSpatialAxes R) f) x • B (shellShift θ x))*W‖≤_
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hW).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hW')))
#print axioms XuGap.actualRotation_cut
#print axioms XuGap.actualRotation_move
#print axioms XuGap.actualRotationUnitary_contract
#print axioms XuGap.actualRotation_point
#print axioms XuGap.actualRotation_shell
end XuGap
