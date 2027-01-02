import ActualOldOrdinaryVariableSpinGraphAliasGrouping432
/-! Original empty incoming history: cumulative width1,
single centered alias, filter1. The literal graph is exactly
microscopic kernel, not an arbitrary base/fitted band. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryEmptySpinGraph432(k:HistMomentum→ℂ)(p:HistMomentum):
    actualOldOrdinarySpinGraphAlias432 [] k p=k p:=by
  unfold actualOldOrdinarySpinGraphAlias432
  simp only [actualOldOrdinarySpinWidthLiteral432,Nat.cast_one]
  change (∑r:HistAlias 1,(actualOldOrdinarySpinFilterLiteral432 [] (histAliasMomentum 1 p r))^2*
    k (histAliasMomentum 1 p r))/(1:ℂ)=_
  let c:=histPrincipalAlias 1 (by decide)
  have hc(r:HistAlias 1):r=c:=by
    funext i
    apply Fin.ext
    have h0:(r i).val=0:=by have h:=(r i).isLt;omega
    exact h0
  have hr(r:HistAlias 1):histAliasMomentum 1 p r=p:=by
    rw [hc r]
    change histAliasMomentum 1 p (histPrincipalAlias 1 (by decide))=p
    rw [histAliasPrincipalMomentum]
    funext i;simp [histScale]
  simp [actualOldOrdinarySpinFilterLiteral432,hr,Fintype.card_fun,Fintype.card_fin]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryEmptySpinGraph432
