import XuGap.ActualTaggedPointReadLinear
import XuGap.ActualFaithfulChartCommonForms
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H L W:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] [AddCommGroup W] [Module ℂ W] {S:JointSpectrum H}
  (Z:ContinuumSector S L (Bool×W))
  (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (read:∀ f p w,R f p w=(Z.fields.smear (p,w) f.val).act)
  (a:L→*Module.End ℂ W)
  (hMix:∀ g p w,(Z.mix g (p,w)).sum (fun j c=>c • j.2)=a g w)
  (hParity:∀ g p w j,j∈(Z.mix g (p,w)).support→j.1=p)
include read hMix hParity in
theorem actualTaggedPointRead_mix (g:L) (p:Bool) (w:W)
    (x:Momentum) (u v:S.resolution.smooth):
    (Z.fields.form (p,w)).read x u v=(Z.fields.form (p,a g w)).read
      (Z.action.position g x) (Z.action.transform g u) (Z.action.transform g v):=by
  let P:=actualTaggedPointRead Z R read p (Z.action.position g x)
    (Z.action.transform g u) (Z.action.transform g v)
  change (Z.fields.form (p,w)).read x u v=P (a g w)
  rw [Z.transform,←hMix]
  unfold Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul]
  have h : (p,j.2)=j:=Prod.ext (hParity g p w j hj).symm rfl
  change (Z.mix g (p,w)) j*(Z.fields.form j).read
    (Z.action.position g x) (Z.action.transform g u) (Z.action.transform g v)=
    (Z.mix g (p,w)) j*(Z.fields.form (p,j.2)).read
      (Z.action.position g x) (Z.action.transform g u) (Z.action.transform g v)
  rw [h]

variable (K:ActualOperators8Labels Z.fields) (A:ActualFreeFZAnchors Z.fields)
  (L₀:ActualFreeLabelClosure Z.fields)
  (e:ActualFaithfulFieldSpace Z.fields K A→W)
  (act:L→*Module.End ℂ (ActualFaithfulFieldSpace Z.fields K A))
  (ha:∀ g v,e (act g v)=a g (e v))
  (hRead:∀ t p v,(actualFaithfulPointMultiplet Z.fields K A).smear t p v=
    (Z.fields.smear (p,e v) t.val).act)
include read hMix hParity ha hRead in
theorem actualCommonChart_covariance_fromMix (g:L)
    (v:ActualFaithfulFieldSpace Z.fields K A) (u w:S.resolution.smooth):
    let C:=actualFaithfulChart Z K A L₀
    (Z.fields.form (C.label false v)).read 0 u w+
    (Z.fields.form (C.label true v)).read 0 u w=
    (Z.fields.form (C.label false (act g v))).read 0 (Z.action.transform g u) (Z.action.transform g w)+
    (Z.fields.form (C.label true (act g v))).read 0 (Z.action.transform g u) (Z.action.transform g w):=by
  dsimp only
  rw [actualFaithfulChart_commonForms Z K A L₀ e (fun p w=>(p,w)) hRead v,
    actualFaithfulChart_commonForms Z K A L₀ e (fun p w=>(p,w)) hRead (act g v),ha]
  have h (p:Bool): (Z.fields.form (p,e v)).read 0 u w=
      (Z.fields.form (p,a g (e v))).read 0 (Z.action.transform g u) (Z.action.transform g w):=by
    simpa only [map_zero] using actualTaggedPointRead_mix Z R read a hMix hParity g p (e v) 0 u w
  rw [h false,h true]
#print axioms XuGap.actualTaggedPointRead_mix
#print axioms XuGap.actualCommonChart_covariance_fromMix
end XuGap
