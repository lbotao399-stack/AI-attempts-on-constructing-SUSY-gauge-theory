import ActualOldOrdinaryVariableBandGraphBlocks432
/-! Literal old B7 variable occupied denominator origin. Same true
variable ordered box filter is exactly 1, actual Wilson K(0)=-1,
Ω(0)=1, D=d=0, A=1, W=2, hence original Hden(0)=2.
No principal graph division at zero. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableSpinFilterZero432(steps:List ActualOrdinaryHistoryStep):
    actualOldOrdinarySpinFilterLiteral432 steps 0=1:=by
  induction steps with
  | nil=>rfl
  | cons s tail ih=>
    have hq:(fun i:Fin 4=>(actualOldOrdinarySpinWidthLiteral432 tail:ℂ)*(0:HistMomentum) i)=0:=by funext i;simp
    simp [actualOldOrdinarySpinFilterLiteral432,ih]
    change (histBox s.L (0:HistMomentum))^(s.J-1)=1
    rw [histBox_zero s.L s.hL] <;> simp

theorem actualOldOrdinaryVariableBandDenOrigin432(steps:List ActualOrdinaryHistoryStep):
    actualOldOrdinaryVariableSpinHden432 steps 0=2:=by
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  have hq:histScale M 0=0:=by funext i;simp [histScale]
  have hK:actualOldOrdinaryBandKLiteral432 (0:HistMomentum)=-1:=by simp [actualOldOrdinaryBandKLiteral432]
  have hO:actualOldOrdinaryBandOmegaLiteral432 (0:HistMomentum)=1:=by simp [actualOldOrdinaryBandOmegaLiteral432,hK]
  have hD:actualOldOrdinarySpinPrincipalDLiteral432 steps 0=0:=by
    change (M:ℂ)^2*(actualOldOrdinaryBandOmegaLiteral432 (histScale M 0)+actualOldOrdinaryBandKLiteral432 (histScale M 0))=0
    rw [hq,hK,hO];ring
  have hA:actualOldOrdinarySpinPrincipalALiteral432 steps 0=1:=by
    change actualOldOrdinarySpinFilterLiteral432 steps (histScale M 0)^2=1
    rw [hq,actualOldOrdinaryVariableSpinFilterZero432];norm_num
  have hd:actualOldOrdinarySpinPrincipaldLiteral432 steps 0=(fun _=>0):=by
    funext i
    change (M:ℂ)*Complex.sin (histScale M 0 i)=0
    rw [hq];simp
  have hW:actualOldOrdinarySpinPrincipalWLiteral432 steps 0=2:=by
    change actualOldOrdinaryBandOmegaLiteral432 (histScale M 0)-actualOldOrdinaryBandKLiteral432 (histScale M 0)=2
    rw [hq,hK,hO];ring
  unfold actualOldOrdinaryVariableSpinHden432
  rw [hD,hA,hW,hd]
  exact (originalBandAtOrigin (K:=ℂ) 1 (actualOldOrdinarySpinNonprincipalLiteral432 steps 0)).1.trans (by norm_num)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableSpinFilterZero432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableBandDenOrigin432
