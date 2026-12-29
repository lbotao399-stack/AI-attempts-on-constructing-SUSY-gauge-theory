import XuGap.ActualFarLiteralStrong
import XuGap.ActualCommonGraphFarDirect
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hTrans in
theorem actualGroundCorner_exactOdd (l:List (ActualGroundAtom F))
    (hOdd:actualGroundWordParity l=true):actualGroundAtomCorner l=0:=
  actualGroundCorner_directOdd F hTrans (actualFarLiteral_strong S) l hOdd

include hTrans in
theorem actualGroundCorner_exactComm (l q:List (ActualGroundAtom F)):
    Commute (actualGroundAtomCorner l) (actualGroundAtomCorner q):=
  actualGroundCorner_directComm F hTrans (actualFarLiteral_strong S) l q

include hDense hGround hTrans in
theorem actualCommonGraph_exactAbelian (X Y:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hY:GraphComm S.resolution.dense (F.fields univ) Y):Commute X Y:=
  actualCommonGraph_farDirectAbelian F hDense hGround hTrans (actualFarLiteral_strong S) X Y hX hY

#print axioms XuGap.actualGroundCorner_exactOdd
#print axioms XuGap.actualGroundCorner_exactComm
#print axioms XuGap.actualCommonGraph_exactAbelian
end XuGap
