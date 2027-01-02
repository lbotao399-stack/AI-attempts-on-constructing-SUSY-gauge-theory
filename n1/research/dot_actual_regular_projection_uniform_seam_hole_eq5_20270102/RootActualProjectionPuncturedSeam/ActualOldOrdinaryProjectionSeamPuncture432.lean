import ActualOldOrdinarySpinGraphAliasSeam432
import ActualOldOrdinaryVariableBandGraphParameters432
/-! Actual regular projection agrees across a genuine coarse 2π seam
where both original principal denominators and Hden are nonzero.
The literal full graph seam provides v equality, hence f equality
from exact graph normalization f(1+v.v)=1. No separately assumed
phase of principal/remainder pieces or totalized inverse. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryProjectionSeamPuncture432(steps:List ActualOrdinaryHistoryStep)
    (h:1<actualOldOrdinarySpinWidthLiteral432 steps)(p:HistMomentum)(axis:Fin 4)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 steps p≠0)
    (hD':actualOldOrdinarySpinPrincipalDLiteral432 steps
        (actualHistoryMomentumTranslate432 p (Pi.single axis 1))≠0)
    (hH':actualOldOrdinaryVariableSpinHden432 steps
        (actualHistoryMomentumTranslate432 p (Pi.single axis 1))≠0):
    actualOldOrdinaryVariableSpinProjectionLiteral432 steps
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
    actualOldOrdinaryVariableSpinProjectionLiteral432 steps p:=by
  let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  let v:=fun x:HistMomentum=>fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) x
  let f:=fun x:HistMomentum=>actualOldOrdinarySpinPrincipalDLiteral432 steps x/actualOldOrdinaryVariableSpinHden432 steps x
  have hv:v p'=v p:=funext fun i=>actualOldOrdinarySpinGraphAliasSeam432 steps h p axis i
  have h0:=actualOldOrdinaryVariableBandGraphParameters432 steps p hD hH
  have h1:=actualOldOrdinaryVariableBandGraphParameters432 steps p' hD' hH'
  have hh0:f p*(1+actualOldOrdinaryPaperDot432 (v p))=1:=h0.2
  have hh1:f p'*(1+actualOldOrdinaryPaperDot432 (v p'))=1:=h1.2
  rw [hv] at hh1
  have hd:(1+actualOldOrdinaryPaperDot432 (v p))≠0:=by
    intro he
    rw [he,mul_zero] at hh0
    exact zero_ne_one hh0
  have hh:(f p'-f p)*(1+actualOldOrdinaryPaperDot432 (v p))=0:=by rw [sub_mul,hh1,hh0,sub_self]
  have hf:f p'=f p:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hd)
  change actualOldOrdinaryVariableSpinProjectionLiteral432 steps p'=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
  change actualOldOrdinaryVariableSpinProjectionLiteral432 steps p=
      actualOldOrdinaryPaperBandProjection432 (f p) (fun i=>f p*v p i) ∧ _ at h0
  change actualOldOrdinaryVariableSpinProjectionLiteral432 steps p'=
      actualOldOrdinaryPaperBandProjection432 (f p') (fun i=>f p'*v p' i) ∧ _ at h1
  rw [h1.1,h0.1,hf,hv]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryProjectionSeamPuncture432
