import XuGap.ActualFreeFZAnchors
import XuGap.ActualCompactAdjointRow
noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
theorem actualRealCompactAdjoint (i:ι) (f:OriginalRealCompactTest):
    CoreAdjoint (F.smear i f.val).act (F.smear (F.conjugate i) f.val).act:=by
  have hr : actualCompConjugated f.val=f.val := by
    ext x
    rw [actualCompConjugated_apply,f.property.2]
  intro u v
  change ⟪((F.smear i f.val).act u:H),(v:H)⟫_ℂ =
    ⟪(u:H),((F.smear (F.conjugate i) f.val).act v:H)⟫_ℂ
  have hb:=actualCompactSmear_back F i f.val f.property.1
  rw [hr] at hb
  rw [←hb]
  exact (F.smear i f.val).formal u v

variable (K:ActualOperators8Labels F)
theorem actualEvenOriginalBar (a:Fin 2) (i:ι) (hi:F.parity i=false)
    (f:OriginalRealCompactTest):
    gradedAction (F.susy.bar a) false (F.smear i f.val).act=
      (F.smear (K.barLabel a i) f.val).act:=by
  change gradedDiff (F.susy.bar a) (F.smear i f.val).act false=_
  rw [←hi]
  exact K.barIdentity a i f.val f.property.1
theorem actualEvenOriginalQ (a:Fin 2) (i:ι) (hi:F.parity i=false)
    (f:OriginalRealCompactTest):
    gradedAction (F.susy.Q a) false (F.smear i f.val).act=
      (F.smear (K.qLabel a i) f.val).act:=by
  change gradedDiff (F.susy.Q a) (F.smear i f.val).act false=_
  rw [←hi]
  exact K.qIdentity a i f.val f.property.1

/-- Actual real-smear FZ object from the original even field labels,
compact adjoints, and the exact tested common original Ward relation.
The common descent phase cancels; the scalar offset multiplies the
identity and contributes no charge variation. -/
def actualFZ_fromOriginalWard
    (s:ι) (J:Fin 2→Fin 2→ι) (hs:F.parity s=false)
    (hJ:∀ i j,F.parity (J i j)=false)
    (hReal:∀ i j,F.conjugate (J i j)=J j i)
    (cX c₀:ℂ) (hcX:cX≠0)
    (hChiral:∀ (f:OriginalRealCompactTest) i,(F.smear (K.barLabel i s) f.val).act=0)
    (hWard:∀ (f:OriginalRealCompactTest) i,
      (F.smear (K.barLabel 1 (J i 0)) f.val).act-
      (F.smear (K.barLabel 0 (J i 1)) f.val).act=
      cX • (F.smear (K.qLabel i s) f.val).act)
    (f:OriginalRealCompactTest):FZ F.susy where
  cX:=cX
  nonzero:=hcX
  offset:=c₀*(∫ x,f.val x)
  scalar:=(F.smear s f.val).act
  scalarStar:=(F.smear (F.conjugate s) f.val).act
  adjoint:=actualRealCompactAdjoint F s f
  J i j:=(F.smear (J i j) f.val).act
  reality i j:=by simpa only [hReal] using actualRealCompactAdjoint F (J i j) f
  chiral i:=by rw [actualEvenOriginalBar F K i s hs f,hChiral]
  constraint i:=by
    rw [anomaly,map_add,map_smul,map_smul]
    have hz:F.susy.undotted i false 1=0:=rotatedAction_one _
    rw [hz,smul_zero,add_zero]
    simp only [Superalgebra.dotted,Superalgebra.undotted,rotatedAction,
      LinearMap.smul_apply,actualEvenOriginalBar F K _ _ (hJ _ _) f,
      actualEvenOriginalQ F K _ _ hs f,←smul_sub,hWard]
    rw [smul_comm]
#print axioms XuGap.actualRealCompactAdjoint
#print axioms XuGap.actualEvenOriginalBar
#print axioms XuGap.actualEvenOriginalQ
#print axioms XuGap.actualFZ_fromOriginalWard
end XuGap
