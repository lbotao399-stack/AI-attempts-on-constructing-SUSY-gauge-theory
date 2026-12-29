import XuGap.ActualCommonGraphSupercharges
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (X:H→L[ℂ]H)
  (hX:GraphComm S.resolution.dense (F.fields univ) X)
  (hEnergy:EnergyCut (F.susy.P 0) S.cut)

include hDense hGround hTrans hX hEnergy in
theorem actualCommonGraph_cutCharges {e:ℝ} (he:0≤e) (i:Fin 2)
    (hQ:ActualLocalChargeAction F (F.susy.Q i))
    (hB:ActualLocalChargeAction F (F.susy.bar i)):
    Commute X (F.susy.cutQ hEnergy he i) ∧ Commute X (F.susy.cutBar hEnergy he i):=by
  let hAtom:=actualCommonGraph_atomCovariant hTrans
  have hCut:Commute X (S.cut e):=
    actualSectorsReadComm S X (actualCommonGraph_U F hDense hGround hAtom X hX)
      (energySymbol_bounded e)
  have hw (v:H):hEnergy.core he (X v)=
      (⟨X (hEnergy.core he v:H),actualCommonGraph_smooth F hDense hGround hAtom X hX (hEnergy.core he v)⟩:S.resolution.smooth):=by
    apply Subtype.ext
    change S.cut e (X v)=X (S.cut e v)
    exact congrArg (fun A:H→L[ℂ]H=>A v) hCut.eq.symm
  constructor <;> apply ContinuousLinearMap.ext <;> intro v
  · change X (F.susy.Q i (hEnergy.core he v):H)=(F.susy.Q i (hEnergy.core he (X v)):H)
    rw [hw]
    exact (actualCommonGraph_supercharges hDense hGround hTrans X hX hEnergy i (hEnergy.core he v) hQ hB).1
  · change X (F.susy.bar i (hEnergy.core he v):H)=(F.susy.bar i (hEnergy.core he (X v)):H)
    rw [hw]
    exact (actualCommonGraph_supercharges hDense hGround hTrans X hX hEnergy i (hEnergy.core he v) hQ hB).2

variable (hGen:IsTranslationGenerator S 0 (F.susy.P 0)) (K:ActualOperators8Labels F)

include hDense hGround hTrans hX K in
theorem actualCommonGraph_physicalCutCharges {e:ℝ} (he:0≤e) (i:Fin 2):
    Commute X (F.susy.cutQ hGen.cutoff he i) ∧ Commute X (F.susy.cutBar hGen.cutoff he i):=
  actualCommonGraph_cutCharges hDense hGround hTrans X hX hGen.cutoff he i
    (actualLocalChargeAction_Q K i) (actualLocalChargeAction_bar K i)

#print axioms XuGap.actualCommonGraph_cutCharges
#print axioms XuGap.actualCommonGraph_physicalCutCharges
end XuGap
