import XuGap.ActualCommonChartCovarianceFromMix
import XuGap.ActualCompactEigenPush
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] {S:JointSpectrum H}
  (Z:ContinuumSector S L (Bool×W))
  (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (read:∀ f p w,R f p w=(Z.fields.smear (p,w) f.val).act)
  (a:L→*Module.End ℂ W)
  (hMix:∀ g p w,(Z.mix g (p,w)).sum (fun j c=>c • j.2)=a g w)
  (hParity:∀ g p w j,j∈(Z.mix g (p,w)).support→j.1=p)
include read hMix hParity in
/-- The same original point covariance, registered from Z.transform and
the literal common class action, gives actual compact-smear covariance. -/
theorem actualTaggedCompactCovariance_fromMix (g:L) (p:Bool) (w:W)
    (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (v:S.resolution.smooth):
    actualLorentzCoreEquiv Z.action g ((Z.fields.smear (p,w) f).act v)=
      (Z.fields.smear (p,a g w) (actualShapePush (Z.action.position g) f)).act
        (actualLorentzCoreEquiv Z.action g v):=by
  let U:=actualLorentzCoreEquiv Z.action g
  apply actualSmoothCore_inner_ext S
  intro x
  let u:=U.symm x
  have hu:U u=x:=U.apply_symm_apply x
  rw [←hu,actualLorentzCoreEquiv_inner,Z.fields.sample (p,w) f hf,
    Z.fields.sample (p,a g w) _ (actualShapePush_compact Z g f hf)]
  have hi:=actualShapePush_integral (Z.action.position g) f
    (fun y=>(Z.fields.form (p,a g w)).read y (U u) (U v))
  simp only [smul_eq_mul] at hi
  rw [hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [actualTaggedPointRead_mix Z R read a hMix hParity g p w y u v]
  rfl
#print axioms XuGap.actualTaggedCompactCovariance_fromMix
end XuGap
