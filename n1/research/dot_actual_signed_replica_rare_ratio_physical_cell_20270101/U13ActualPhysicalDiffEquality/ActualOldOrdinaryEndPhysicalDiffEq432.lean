import ActualOldOrdinaryEndPhysicalDiffCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
set_option maxHeartbeats 1200000

theorem actualOldOrdinaryEndPhysicalDiffEq432(L:ℕ)(hL:0<L)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(r:ActualOldOrdinaryFineCell432 L)(μ:Fin 4)(d:LiftVector)
    (hf:actualOldOrdinaryEndIntegrable432 L F (actualOldOrdinaryFineForwardResidue432 L hL r.1 μ,r.2)
      (d-Pi.single μ (actualOldOrdinaryFineForwardCarry432 L r.1 μ)))
    (hg:actualOldOrdinaryEndIntegrable432 L F r d):
    actualOldOrdinaryEndAliasPhysicalDiff432 L hL F r μ d=
      actualOldOrdinaryEndAliasDiffCoefficient432 L hL F r μ d:=by
  unfold actualOldOrdinaryEndAliasPhysicalDiff432 actualOldOrdinaryEndAliasPhysical432
    actualOldOrdinaryEndAliasDiffCoefficient432 actualOldOrdinaryEndAliasDifferenceSymbol432
  exact actualOldOrdinaryPhysicalCarryIntegral432
    (fun p:Momentum=>actualOldOrdinaryEndAliasSymbol432 L F
      (actualOldOrdinaryFineForwardResidue432 L hL r.1 μ,r.2) (fun i=>(p i:ℂ)))
    (fun p:Momentum=>actualOldOrdinaryEndAliasSymbol432 L F r (fun i=>(p i:ℂ))) d μ
    (actualOldOrdinaryFineForwardCarry432 L r.1 μ) hf hg
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryEndPhysicalDiffEq432
