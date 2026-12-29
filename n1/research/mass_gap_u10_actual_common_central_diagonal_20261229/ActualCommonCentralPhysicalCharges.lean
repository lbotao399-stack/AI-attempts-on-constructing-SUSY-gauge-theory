import XuGap.ActualCommonCentralOperators8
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
  (hGen:IsTranslationGenerator S 0 (F.susy.P 0))
  (K:ActualOperators8Labels F)

include hZE hTrans hZ' hComm' hZE' K in
theorem actualCommonCentral_physicalCutCharges {e:ℝ} (he:0≤e) (i:Fin 2):
    let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
    Commute T (F.susy.cutQ hGen.cutoff he i) ∧
      Commute T (F.susy.cutBar hGen.cutoff he i):=
  actualCommonCentral_cutCharges Z hZ hComm hDense hGround hZE hTrans hZ' hComm' hZE'
    hGen.cutoff he i (actualLocalChargeAction_Q K i) (actualLocalChargeAction_bar K i)

#print axioms XuGap.actualCommonCentral_physicalCutCharges
end XuGap
