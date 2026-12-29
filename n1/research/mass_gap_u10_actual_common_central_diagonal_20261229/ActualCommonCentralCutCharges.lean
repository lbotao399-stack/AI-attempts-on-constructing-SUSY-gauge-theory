import XuGap.ActualCommonCentralSupercharges
import XuGap.ChargeBounds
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
  (hEnergy:EnergyCut (F.susy.P 0) S.cut)

include hZ' hComm' hZE' hEnergy hZE hTrans in
theorem actualCommonCentral_cutCharges {e:ℝ} (he:0≤e) (i:Fin 2)
    (hQ:ActualLocalChargeAction F (F.susy.Q i))
    (hB:ActualLocalChargeAction F (F.susy.bar i)):
    let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
    Commute T (F.susy.cutQ hEnergy he i) ∧ Commute T (F.susy.cutBar hEnergy he i):=by
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  have hCut:Commute T (S.cut e):=
    actualSectorsReadComm S T (actualGroundUnitaryExtend_U Z hZ hComm hDense hGround hZE hTrans)
      (energySymbol_bounded e)
  have hw (v:H):hEnergy.core he (T v)=
      (⟨T (hEnergy.core he v:H),actualGroundUnitaryExtend_smooth Z hZ hComm hDense hGround hZE hTrans (hEnergy.core he v)⟩:S.resolution.smooth):=by
    apply Subtype.ext
    change S.cut e (T v)=T (S.cut e v)
    exact congrArg (fun A:H→L[ℂ]H=>A v) hCut.eq.symm
  change Commute T (F.susy.cutQ hEnergy he i) ∧ Commute T (F.susy.cutBar hEnergy he i)
  constructor <;> apply ContinuousLinearMap.ext <;> intro v
  · change T (F.susy.Q i (hEnergy.core he v):H)=(F.susy.Q i (hEnergy.core he (T v)):H)
    rw [hw]
    exact (actualCommonCentral_supercharges Z hZ hComm hDense hGround hZE hTrans hZ' hComm' hZE'
      hEnergy i (hEnergy.core he v) hQ hB).1
  · change T (F.susy.bar i (hEnergy.core he v):H)=(F.susy.bar i (hEnergy.core he (T v)):H)
    rw [hw]
    exact (actualCommonCentral_supercharges Z hZ hComm hDense hGround hZE hTrans hZ' hComm' hZE'
      hEnergy i (hEnergy.core he v) hQ hB).2

#print axioms XuGap.actualCommonCentral_cutCharges
end XuGap
