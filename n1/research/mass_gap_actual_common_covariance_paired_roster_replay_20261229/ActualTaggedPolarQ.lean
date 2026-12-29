import XuGap.ActualTaggedPointReadLinear
import XuGap.PointMultiplet
import XuGap.ActualFiniteWardRoster
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] {S:JointSpectrum H}
  (Z:ContinuumSector S L (Bool×W))
  (K:ActualOperators8Labels Z.fields)
  (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (read:∀ f p w,R f p w=(Z.fields.smear (p,w) f.val).act)
  (hParity:∀ i,Z.fields.parity i=i.1)
  (q:Fin 2→Module.End ℂ W)
  (hq:∀ a p w,K.qLabel a (p,w)=(!p,q a w))
include read hParity hq in
theorem actualTaggedPolarQ_variation (u:WeylPair) (p:Bool) (w:W)
    (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    gradedDiff (spinEval u Z.fields.susy.Q) (Z.fields.smear (p,w) f).act p=
      (Z.fields.smear (!p,spinEval u q w) f).act:=by
  have h (i:Fin 2):gradedDiff (Z.fields.susy.Q i) (Z.fields.smear (p,w) f).act p=
      actualTaggedCompactSmear R f (!p) (q i w):=by
    have e:=K.qIdentity i (p,w) f hf
    rw [hParity,hq] at e
    rw [actualTaggedCompactSmear_read Z R read f hf,←e]
  rw [←actualTaggedCompactSmear_read Z R read f hf (!p) (spinEval u q w)]
  unfold spinEval
  rw [actualGradedDiff_add,actualGradedDiff_smul,actualGradedDiff_smul,h 0,h 1]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
#print axioms XuGap.actualTaggedPolarQ_variation
end XuGap
