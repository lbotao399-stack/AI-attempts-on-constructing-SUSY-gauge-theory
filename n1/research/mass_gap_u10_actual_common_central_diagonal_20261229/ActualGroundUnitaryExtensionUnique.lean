import XuGap.ActualGroundUnitaryExtensionRestrict
import XuGap.ActualCommonGraphFaithful
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hZE:S.cut 0 * Z=Z)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hZ':ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)*ContinuousLinearMap.adjoint Z=S.cut 0)
  (hComm':∀ l:List (ActualGroundAtom F),Commute (ContinuousLinearMap.adjoint Z) (actualGroundAtomCorner l))
  (hZE':S.cut 0 * ContinuousLinearMap.adjoint Z=ContinuousLinearMap.adjoint Z)

include hZE hTrans hZ' hComm' hZE' in
theorem actualGroundUnitaryExtend_unique (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hXv:X F.vacuum=Z F.vacuum):
    X=actualGroundUnitaryExtend Z hZ hComm hDense hGround:=by
  have hAtom:∀ y:Momentum,∀ A:F.fields univ,∃ B:F.fields univ,∀ u:S.resolution.smooth,
      S.translate y (A.val.act u)=B.val.act (S.translate y u):=by
    intro y A
    obtain ⟨a,ha⟩:=actualGroundAtom_field_surjective F A
    refine ⟨(a.shift y).field,?_⟩
    intro u
    rw [←ha]
    exact hTrans a.i a.f a.compact y u
  apply actualCommonGraph_faithful F hDense hGround hAtom X _
    hX (actualGroundUnitaryExtend_graph Z hZ hComm hDense hGround hZE hTrans hZ' hComm' hZE')
  rw [actualGroundUnitaryExtend_vacuum Z hZ hComm hDense hGround hZE]
  exact hXv

#print axioms XuGap.actualGroundUnitaryExtend_unique
end XuGap
