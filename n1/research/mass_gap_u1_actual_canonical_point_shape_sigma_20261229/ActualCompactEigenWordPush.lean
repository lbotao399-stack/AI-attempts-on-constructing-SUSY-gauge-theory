import XuGap.ActualCompactEigenPush
noncomputable section
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι L J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (a:L) (idx:J→ι) (c:J→ℂ) (g:J→SpaceTest)
 (hc:∀ i:J,HasCompactSupport (⇑(g i):Momentum→ℂ))
 (he:∀ i:J,∀ x u v,(X.fields.form (idx i)).read x u v=c i*(X.fields.form (idx i)).read (X.action.position a x)
      (X.action.transform a u) (X.action.transform a v))
include hc he in
theorem actualCompactEigenWordPush (l:List J) (v:S.resolution.smooth):
    actualLorentzCoreEquiv X.action a ((l.map fun i=>(X.fields.smear (idx i) (g i)).act).prod v)=
      (l.map c).prod • (l.map fun i=>(X.fields.smear (idx i)
        (actualShapePush (X.action.position a) (g i))).act).prod (actualLorentzCoreEquiv X.action a v):=by
  induction l with
  | nil=>simp
  | cons i l ih=>
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
    rw [actualCompactEigenPush X a (idx i) (c i) (he i) (g i) (hc i),ih,map_smul,smul_smul]
#print axioms XuGap.actualCompactEigenWordPush
end XuGap
