import ActualOldOrdinaryVariableBandOrigin432

/-! Literal regular occupied old band at the cover momentum origin:
P(0)=(1−γ5)/2. This is NOT a finite AP constant mode. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem rawTopNativeOriginalProjectionOrigin432(steps:List ActualOrdinaryHistoryStep):
    actualOldOrdinaryVariableSpinProjectionLiteral432 steps 0=
      actualOldOrdinaryPaperBandProjection432 0 (fun _=>0):=by
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  have hq:histScale M 0=0:=by funext i;simp [histScale]
  have hK:actualOldOrdinaryBandKLiteral432 (0:HistMomentum)=-1:=by simp [actualOldOrdinaryBandKLiteral432]
  have hO:actualOldOrdinaryBandOmegaLiteral432 (0:HistMomentum)=1:=by simp [actualOldOrdinaryBandOmegaLiteral432,hK]
  have hD:actualOldOrdinarySpinPrincipalDLiteral432 steps 0=0:=by
    change (M:ℂ)^2*(actualOldOrdinaryBandOmegaLiteral432 (histScale M 0)+actualOldOrdinaryBandKLiteral432 (histScale M 0))=0
    rw [hq,hK,hO];ring
  have hd:actualOldOrdinarySpinPrincipaldLiteral432 steps 0=(fun _=>0):=by
    funext i
    change (M:ℂ)*Complex.sin (histScale M 0 i)=0
    rw [hq];simp
  have hN:actualOldOrdinaryVariableSpinNum432 steps 0=(fun _=>0):=by
    unfold actualOldOrdinaryVariableSpinNum432
    rw [hD,hd]
    exact (originalBandAtOrigin (K:=ℂ) (actualOldOrdinarySpinPrincipalALiteral432 steps 0)
      (actualOldOrdinarySpinNonprincipalLiteral432 steps 0)).2
  unfold actualOldOrdinaryVariableSpinProjectionLiteral432
  simp [hD,hN]

theorem rawTopNativeOriginalProjectionChiralOrigin432(steps:List ActualOrdinaryHistoryStep):
    actualOldOrdinaryVariableSpinProjectionLiteral432 steps 0=
      (1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)-actualOldOrdinaryPaperGammaFive432):=by
  rw [rawTopNativeOriginalProjectionOrigin432]
  simp [actualOldOrdinaryPaperBandProjection432,actualOldOrdinaryPaperGBlock432,sub_eq_add_neg]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeOriginalProjectionOrigin432
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeOriginalProjectionChiralOrigin432
