import XuGap.ActualCommonGraphAlgebra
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
theorem actualGroundUnitaryExtend_unitary:
    let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
    ContinuousLinearMap.adjoint T*T=1 ∧ T*ContinuousLinearMap.adjoint T=1:=by
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  let T':=actualGroundUnitaryExtend (ContinuousLinearMap.adjoint Z) hZ' hComm' hDense hGround
  have hT:ContinuousLinearMap.adjoint T=T':=
    actualGroundUnitaryExtend_adjoint Z hZ hComm hDense hGround hZ' hComm'
  have hX:GraphComm S.resolution.dense (F.fields univ) T:=
    actualGroundUnitaryExtend_graph Z hZ hComm hDense hGround hZE hTrans hZ' hComm' hZE'
  have hX':GraphComm S.resolution.dense (F.fields univ) T':=by
    rw [←hT]
    exact actualCommonGraph_adjoint T hX
  have hAtom:∀ y:Momentum,∀ A:F.fields univ,∃ B:F.fields univ,∀ u:S.resolution.smooth,
      S.translate y (A.val.act u)=B.val.act (S.translate y u):=by
    intro y A
    obtain ⟨a,ha⟩:=actualGroundAtom_field_surjective F A
    refine ⟨(a.shift y).field,?_⟩
    intro u
    rw [←ha]
    exact hTrans a.i a.f a.compact y u
  have hZ'' : ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z))*
      ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)=S.cut 0:=by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hZ
  have hComm'' : ∀ l:List (ActualGroundAtom F),Commute
      (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)) (actualGroundAtomCorner l):=by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hComm
  have hZE'' : S.cut 0 * ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)=
      ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z):=by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hZE
  have h0:S.cut 0 (Z F.vacuum)=Z F.vacuum:=congrArg (fun A:H→L[ℂ]H=>A F.vacuum) hZE
  have h0':S.cut 0 (ContinuousLinearMap.adjoint Z F.vacuum)=ContinuousLinearMap.adjoint Z F.vacuum:=
    congrArg (fun A:H→L[ℂ]H=>A F.vacuum) hZE'
  change ContinuousLinearMap.adjoint T*T=1 ∧ T*ContinuousLinearMap.adjoint T=1
  rw [hT]
  constructor
  · apply actualCommonGraph_faithful F hDense hGround hAtom _ _
      (actualCommonGraph_mul T' T hX' hX) actualCommonGraph_one
    change T' (T F.vacuum)=F.vacuum
    rw [actualGroundUnitaryExtend_vacuum Z hZ hComm hDense hGround hZE,
      actualGroundUnitaryExtend_restrict (ContinuousLinearMap.adjoint Z) hZ' hComm' hDense hGround hZE' hTrans hZ'' hComm'' hZE'' _ h0,
      ←ContinuousLinearMap.mul_apply,hZ,hGround]
  · apply actualCommonGraph_faithful F hDense hGround hAtom _ _
      (actualCommonGraph_mul T T' hX hX') actualCommonGraph_one
    change T (T' F.vacuum)=F.vacuum
    rw [actualGroundUnitaryExtend_vacuum (ContinuousLinearMap.adjoint Z) hZ' hComm' hDense hGround hZE',
      actualGroundUnitaryExtend_restrict Z hZ hComm hDense hGround hZE hTrans hZ' hComm' hZE' _ h0',
      ←ContinuousLinearMap.mul_apply]
    have h:=hZ'
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    rw [h,hGround]

#print axioms XuGap.actualGroundUnitaryExtend_unitary
end XuGap
