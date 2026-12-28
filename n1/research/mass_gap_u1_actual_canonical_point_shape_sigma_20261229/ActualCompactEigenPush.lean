import XuGap.ActualShapePushforward
import XuGap.ActualUnitTimeLinear
import XuGap.ContinuumSector
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (A:LorentzAction S L)
def actualLorentzCoreEquiv (a:L):S.resolution.smooth≃ₗ[ℂ]S.resolution.smooth where
  toFun:=A.transform a
  invFun:=A.transform a⁻¹
  left_inv v:=by
    apply Subtype.ext
    change (A.motion a⁻¹).W ((A.motion a).W v)=v
    rw [←A.product,inv_mul_cancel,A.one]
  right_inv v:=by
    apply Subtype.ext
    change (A.motion a).W ((A.motion a⁻¹).W v)=v
    rw [←A.product,mul_inv_cancel,A.one]
  map_add' v w:=Subtype.ext (map_add (A.motion a).W _ _)
  map_smul' c v:=Subtype.ext (map_smul (A.motion a).W _ _)
omit [CompleteSpace H] in
theorem actualLorentzCoreEquiv_inner (a:L) (u v:S.resolution.smooth):
    ⟪(actualLorentzCoreEquiv A a u:H),(actualLorentzCoreEquiv A a v:H)⟫_ℂ=⟪(u:H),(v:H)⟫_ℂ:=
  (A.motion a).W.inner_map_map _ _
variable {ι:Type*} (X:ContinuumSector S L ι) (a:L) (i:ι) (c:ℂ)
 (hEigen:∀ x u v,(X.fields.form i).read x u v=c*(X.fields.form i).read (X.action.position a x)
    (X.action.transform a u) (X.action.transform a v))
theorem actualShapePush_compact (g:SpaceTest) (hf:HasCompactSupport (⇑g:Momentum→ℂ)):
    HasCompactSupport (⇑(actualShapePush (X.action.position a) g):Momentum→ℂ):=by
  have h:=hf.comp_homeomorph (X.action.position a).symm.toContinuousLinearEquiv.toHomeomorph
  have he:(⇑(actualShapePush (X.action.position a) g):Momentum→ℂ)=
      fun y=>((actualShapeJacobian (X.action.position a):ℝ):ℂ)*g ((X.action.position a).symm y):=
    funext (actualShapePush_apply (X.action.position a) g)
  rw [he]
  exact h.mul_left
include hEigen in
theorem actualCompactEigenPush (g:SpaceTest) (hf:HasCompactSupport (⇑g:Momentum→ℂ))
    (v:S.resolution.smooth):
    actualLorentzCoreEquiv X.action a ((X.fields.smear i g).act v)=
      c • (X.fields.smear i (actualShapePush (X.action.position a) g)).act
      (actualLorentzCoreEquiv X.action a v):=by
  let W:=actualLorentzCoreEquiv X.action a
  apply actualSmoothCore_inner_ext S
  intro U
  let u:=W.symm U
  have hu:W u=U:=W.apply_symm_apply U
  rw [←hu,actualLorentzCoreEquiv_inner,Submodule.coe_smul,inner_smul_right,
    X.fields.sample i g hf,X.fields.sample i _ (actualShapePush_compact X a g hf)]
  have hi:=actualShapePush_integral (X.action.position a) g
    (fun x=>(X.fields.form i).read x (W u) (W v))
  simp only [smul_eq_mul] at hi
  rw [hi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change g x*(X.fields.form i).read x u v= c*(g x*(X.fields.form i).read (X.action.position a x)
    (X.action.transform a u) (X.action.transform a v))
  rw [hEigen x u v]
  ring
#print axioms XuGap.actualLorentzCoreEquiv_inner
#print axioms XuGap.actualShapePush_compact
#print axioms XuGap.actualCompactEigenPush
end XuGap
