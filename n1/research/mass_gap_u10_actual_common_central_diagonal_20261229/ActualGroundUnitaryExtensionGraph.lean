import XuGap.ActualGroundUnitaryExtensionCore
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
theorem actualGroundUnitaryExtend_graph:
    GraphComm S.resolution.dense (F.fields univ)
      (actualGroundUnitaryExtend Z hZ hComm hDense hGround):=by
  intro B hB
  let A:F.fields univ:=⟨B,hB⟩
  constructor
  · apply B.reduces
    intro v
    exact ⟨⟨_,actualGroundUnitaryExtend_smooth Z hZ hComm hDense hGround hZE hTrans v⟩,
      rfl, (actualGroundUnitaryExtend_core Z hZ hComm hDense hGround hZE hTrans hZ' hComm' A v).symm⟩
  · rw [actualGroundUnitaryExtend_adjoint Z hZ hComm hDense hGround hZ' hComm']
    have hZ'' : ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z))*
        ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)=S.cut 0:=by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using hZ
    have hComm'' : ∀ l:List (ActualGroundAtom F),Commute
        (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)) (actualGroundAtomCorner l):=by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using hComm
    apply B.reduces
    intro v
    exact ⟨⟨_,actualGroundUnitaryExtend_smooth (ContinuousLinearMap.adjoint Z) hZ' hComm' hDense hGround hZE' hTrans v⟩,
      rfl, (actualGroundUnitaryExtend_core (ContinuousLinearMap.adjoint Z) hZ' hComm' hDense hGround hZE' hTrans hZ'' hComm'' A v).symm⟩

#print axioms XuGap.actualGroundUnitaryExtend_graph
end XuGap
