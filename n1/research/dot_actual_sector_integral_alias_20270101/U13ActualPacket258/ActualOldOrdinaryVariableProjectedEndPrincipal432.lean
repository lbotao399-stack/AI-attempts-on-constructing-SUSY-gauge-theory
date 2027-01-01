import ActualOldOrdinaryProjectedGraphPrincipal432
import ActualOldOrdinaryVariableBandGraphParameters432
/-! Actual original B7 variable occupied Eq(6), same coarse
H=regular variable band, true old J-1 aliases and true X_l
from same incoming history. On punctured D,Hden, exact principal
projected alias is represented with no incoming principal pole.
This gives genuine physical projection/graph source on the
punctured domain, before true physical AF/AG Gram readback. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex Step17Source.Occupied.Marked
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableBandGraphColumn432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 steps p≠0)(j:Fin 4):
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
    let X:=actualOldOrdinaryPaperGraphX432 (fun i=>
      actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p)
    X *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)=
      (fun k=>H (actualOldOrdinaryMinusSpin432 k) j):=by
  dsimp
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
  let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
  let f:=actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p
  let z:Fin 4→ℂ:=Pi.single j 1
  have hp:=actualOldOrdinaryVariableBandGraphParameters432 steps p hD hH
  have hR:=actualOldOrdinaryPaperGraphRange432 f v hp.2 z
  have hcol:H *ᵥ z=fun k=>H k j:=by
    funext k
    simp [Matrix.mulVec,dotProduct,z,Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  change actualOldOrdinaryPaperGraphX432 v *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)=
      (fun k=>H (actualOldOrdinaryMinusSpin432 k) j)
  have hpH:H=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i):=hp.1
  rw [←hpH] at hR
  change actualOldOrdinarySpinMinusRead432 (H *ᵥ z)=actualOldOrdinaryPaperGraphX432 v *ᵥ actualOldOrdinarySpinPlusRead432 (H *ᵥ z) at hR
  rw [hcol] at hR
  exact hR.symm

theorem actualOldOrdinaryVariableProjectedEndPrincipal432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)(hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)(j:Fin 4)(i:Fin 2)
    (a:HistAlias s.L)(ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p a≠0):
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let X:=fun l:HistAlias s.L=>actualOldOrdinaryPaperGraphX432 (fun i=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum s.L p l))
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
    (X a *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i=
      (t a^2)⁻¹*(H (actualOldOrdinaryMinusSpin432 i) j-
        ∑l∈Finset.univ.erase a,t l^2*(X l *ᵥ (fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i):=by
  dsimp
  exact actualOldOrdinaryProjectedGraphPrincipal432
    (actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p)
    (fun l=>actualOldOrdinaryPaperGraphX432 (fun i=>actualOldOrdinarySpinGraphAlias432 tail
      (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum s.L p l)))
    (actualOldOrdinaryPaperGraphX432 (fun i=>actualOldOrdinarySpinGraphAlias432 (s::tail)
      (actualOldOrdinaryBandKernelLiteral432 i) p))
    (actualOldOrdinaryVariableGraphTransfer432 s tail hL hM p).1
    (actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p) j i
    (actualOldOrdinaryVariableBandGraphColumn432 (s::tail) p hD hH j) a ha

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableBandGraphColumn432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableProjectedEndPrincipal432
