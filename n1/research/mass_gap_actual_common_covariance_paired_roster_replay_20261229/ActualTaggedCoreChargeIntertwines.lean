import XuGap.ActualTaggedCompactCovarianceFromMix
import XuGap.ActualTaggedPolarQ
import XuGap.ActualCoreChargeIntertwining
import XuGap.ActualOriginalChargeSeminorm
import XuGap.ActualLorentzTransformGraph
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] {S:JointSpectrum H}
  (Z:ContinuumSector S L (Bool×W))
  (K:ActualOperators8Labels Z.fields)
  (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (read:∀ f p w,R f p w=(Z.fields.smear (p,w) f.val).act)
  (a:L→*Module.End ℂ W)
  (hMix:∀ g p w,(Z.mix g (p,w)).sum (fun j c=>c • j.2)=a g w)
  (hParity:∀ g p w j,j∈(Z.mix g (p,w)).support→j.1=p)
  (hTag:∀ i,Z.fields.parity i=i.1)
  (q:Fin 2→Module.End ℂ W)
  (hq:∀ i p w,K.qLabel i (p,w)=(!p,q i w))
include read hMix hParity hTag hq in
theorem actualTaggedCoreCharge_intertwines (g:L) (u u':WeylPair)
    (hAction:∀ w,a g (spinEval u q w)=spinEval u' q (a g w))
    (hc:Z.fields.cyclic)
    (v:S.resolution.smooth):
    spinEval u' Z.fields.susy.Q (actualLorentzCoreEquiv Z.action g v)=
      actualLorentzCoreEquiv Z.action g (spinEval u Z.fields.susy.Q v):=by
  let U:=actualLorentzCoreEquiv Z.action g
  have hWΩ:U Z.fields.vacuum=Z.fields.vacuum:=Subtype.ext (Z.fixed g)
  have hQΩ (z:WeylPair):spinEval z Z.fields.susy.Q Z.fields.vacuum=0:=by
    simp [spinEval,LinearMap.add_apply,LinearMap.smul_apply,(Z.vacuum_susy 0).1,(Z.vacuum_susy 1).1]
  have hW:ActualSeminormRegular S U.toLinearMap:=by
    intro m
    obtain ⟨C,hC,h⟩:=Z.action.bounded g
    refine ⟨m+2,2*(1+C)^m,by positivity,fun v=>?_⟩
    simpa only [mul_left_comm,mul_comm,mul_assoc] using actualLorentzTransform_p_bound Z.action g hC h v m
  have hr (i:Fin 2):ActualSeminormRegular S (Z.fields.susy.Q i):=by
    simpa [actualPlainCharge] using actualPlainCharge_semiregular Z false i
  have hQ (z:WeylPair):ActualSeminormRegular S (spinEval z Z.fields.susy.Q):=by
    unfold spinEval
    exact ((hr 0).smul S (z 0)).add S ((hr 1).smul S (z 1))
  apply actualCoreChargeIntertwines_of_regular Z.fields U.toLinearMap
    (spinEval u Z.fields.susy.Q) (spinEval u' Z.fields.susy.Q)
    hWΩ (hQΩ u) (hQΩ u') _ hc hW (hQ u) (hQ u')
  intro A
  obtain ⟨⟨p,w⟩,f,hf,hs,hA⟩:=A.property
  let f':=actualShapePush (Z.action.position g) f
  have hf':HasCompactSupport (⇑f':Momentum→ℂ):=actualShapePush_compact Z g f hf
  refine ⟨p,(Z.fields.smear (p,a g w) f').act,?_,?_⟩
  · intro x
    rw [hA]
    exact actualTaggedCompactCovariance_fromMix Z R read a hMix hParity g p w f hf x
  · intro x
    rw [hA,actualTaggedPolarQ_variation Z K R read hTag q hq u p w f hf,
      actualTaggedPolarQ_variation Z K R read hTag q hq u' p (a g w) f' hf']
    simpa only [hAction] using actualTaggedCompactCovariance_fromMix Z R read a hMix hParity
      g (!p) (spinEval u q w) f hf x
#print axioms XuGap.actualTaggedCoreCharge_intertwines
end XuGap
