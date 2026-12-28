import XuGap.ActualPointLabelLinearRead
import XuGap.RealCutoff
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] {S:JointSpectrum H}
 (F:ContinuumFields S.resolution ι) (P:PointMultiplet F.susy V SpaceTest)
 (K:ActualPointCompactRegistration F P)
 (one φ:V) (v:ℂ)
 (hOne:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→
    P.smear f false one=(∫ x,f x) • (1:Module.End ℂ S.resolution.smooth))
include hOne in
theorem actualPointLabel_identity (x:Momentum) (u w:S.resolution.smooth):
    (F.form (K.label false one)).read x u w=⟪(u:H),(w:H)⟫_ℂ:=by
  let G(x:Momentum):=(F.form (K.label false one)).read x u w-⟪(u:H),(w:H)⟫_ℂ
  have hG:Continuous G:=((F.form (K.label false one)).continuous u w).sub continuous_const
  have hz:=actualCompactTest_detect G hG (fun f hf=>?_) x
  · exact sub_eq_zero.mp hz
  have h:=(K.realize false one f hf).trans (hOne f hf)
  have hh:=congrArg (fun A:Module.End ℂ S.resolution.smooth=>⟪(u:H),(A w:H)⟫_ℂ) h
  simp only [LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_smul,inner_smul_right,F.sample _ f hf] at hh
  unfold G
  simp_rw [mul_sub]
  rw [integral_sub (actualPointLabel_read_integrable F P K false one f hf u w)
      ((f.integrable (μ:=volume)).mul_const _),integral_mul_const,hh,sub_self]
include hOne in
theorem actualCenteredLabel_read (x:Momentum) (u w:S.resolution.smooth):
    (F.form (K.label false (φ-v • one))).read x u w=
      (F.form (K.label false φ)).read x u w-v*⟪(u:H),(w:H)⟫_ℂ:=by
  change actualPointLabelRead F P K false x u w (φ-v • one)=_
  rw [map_sub,map_smul,smul_eq_mul]
  change (F.form (K.label false φ)).read x u w-v*(F.form (K.label false one)).read x u w=_
  rw [actualPointLabel_identity F P K one hOne]
include hOne in
theorem actualCenteredLabel_point (e:ℝ) (x:Momentum):
    physicalPoint (F.form (K.label false (φ-v • one))) e x=
      physicalPoint (F.form (K.label false φ)) e x-v • S.cut e:=by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_right,inner_smul_right,
    physicalPoint_element,physicalPoint_element,actualCenteredLabel_read F P K one φ v hOne]
  congr 1
  congr 1
  change ⟪S.cut e u,S.cut e w⟫_ℂ=⟪u,S.cut e w⟫_ℂ
  rw [ (S.cut_band e).hermitian,(S.cut_band e).idem]
#print axioms XuGap.actualPointLabel_identity
#print axioms XuGap.actualCenteredLabel_read
#print axioms XuGap.actualCenteredLabel_point
end XuGap
