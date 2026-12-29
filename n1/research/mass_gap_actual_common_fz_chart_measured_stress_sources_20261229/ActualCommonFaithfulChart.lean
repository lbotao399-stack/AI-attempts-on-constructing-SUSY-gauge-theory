import XuGap.ActualFZAnchorsFromCommonClasses
import XuGap.ActualFaithfulScalarLabelAnchors
import XuGap.ActualFaithfulLabelPoint
noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} (Z:ContinuumSector S L (Bool×W))
  (K:ActualOperators8Labels Z.fields)
  (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (read:∀ f p w,R f p w=(Z.fields.smear (p,w) f.val).act)
  (hParity:∀ i,Z.fields.parity i=i.1)
  (q bar:Fin 2→Module.End ℂ W)
  (hq:∀ a p w,K.qLabel a (p,w)=(!p,q a w))
  (hb:∀ a p w,K.barLabel a (p,w)=(!p,bar a w))
  (s:W) (J:Fin 2→Fin 2→W)
  (hReal:∀ i j,Z.fields.conjugate (false,J i j)=(false,J j i))
  (cX c₀:ℂ) (hcX:cX≠0)
  (hChiral:∀ i,bar i s=0)
  (hWard:∀ i,bar 1 (J i 0)-bar 0 (J i 1)=cX • q i s)
  (sstar one B:W) (hStar:Z.fields.conjugate (false,s)=(false,sstar))
  (hOne:∀ f:OriginalRealCompactTest,R f false one=(∫ x,f.val x) • 1)
  (hCurl:(-1/(2*cX):ℂ) •
      (actualCommonClassDeriv q bar 1 0 (bar 0 (J 0 0))-
       actualCommonClassDeriv q bar 0 0 (bar 0 (J 1 0)))=bar 1 B)
local notation "A" => actualFreeFZAnchors_fromCommonClasses Z.fields K R read hParity q bar hq hb
  s J hReal cX c₀ hcX hChiral hWard sstar one B hStar hOne hCurl
local notation "L₀" => ActualFreeLabelClosure.fromTagged Z.fields hParity R read
/-- There is one literal actual FZ/faithful chart, using the common field
labels and actual sector rather than an independently matched pointfamily. -/
def actualCommonFaithfulChart:MultipletChart Z (actualFaithfulPointMultiplet Z.fields K A):=
  actualFaithfulChart Z K A L₀
def actualCommonFaithfulScalarAnchors:ActualFreeScalarAnchors Z A:=
  ActualFreeScalarAnchors.fromLabels Z A (false,s) (false,one)
    (hParity _) (hParity _) (fun _=>rfl) (fun f=>(read f false one).symm.trans (hOne f))
theorem actualCommonFaithful_originalScalar_cut (E:ℝ):
    (actualFaithfulChart Z K A L₀).full
      (actualFaithfulScalar Z K A (actualCommonFaithfulScalarAnchors Z K R read hParity q bar hq hb
        s J hReal cX c₀ hcX hChiral hWard sstar one B hStar hOne hCurl)) E=
      physicalPoint (Z.fields.form (false,s)) E 0:=by
  exact actualFaithfulLabel_full Z K A L₀ (false,s) E
theorem actualCommonFaithful_originalUnit_cut (E:ℝ):
    (actualFaithfulChart Z K A L₀).full
      (actualFaithfulOne Z K A (actualCommonFaithfulScalarAnchors Z K R read hParity q bar hq hb
        s J hReal cX c₀ hcX hChiral hWard sstar one B hStar hOne hCurl)) E=
      physicalPoint (Z.fields.form (false,one)) E 0:=by
  exact actualFaithfulLabel_full Z K A L₀ (false,one) E
#print axioms XuGap.actualCommonFaithfulChart
#print axioms XuGap.actualCommonFaithfulScalarAnchors
#print axioms XuGap.actualCommonFaithful_originalScalar_cut
#print axioms XuGap.actualCommonFaithful_originalUnit_cut
end XuGap
