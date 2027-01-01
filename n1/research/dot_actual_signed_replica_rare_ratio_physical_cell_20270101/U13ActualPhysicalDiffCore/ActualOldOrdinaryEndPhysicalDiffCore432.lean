import ActualOldOrdinaryEndAliasSymbolCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryEndIntegrable432(L:ℕ)(F:HistMomentum→HistAlias L→Fin 4→ℂ)
    (r:ActualOldOrdinaryFineCell432 L)(d:LiftVector):Prop:=
  IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p d:ℂ))*
    actualOldOrdinaryEndAliasSymbol432 L F r (fun i=>(p i:ℂ))) physicalMomentumBox

def actualOldOrdinaryEndAliasDiffCoefficient432(L:ℕ)(hL:0<L)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(r:ActualOldOrdinaryFineCell432 L)(μ:Fin 4)(d:LiftVector):ℂ:=
  actualPhysicalScalarComplexCoeff432 (fun p:Momentum=>
    actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ (fun i=>(p i:ℂ))) d

def actualOldOrdinaryEndAliasPhysicalDiff432(L:ℕ)(hL:0<L)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(r:ActualOldOrdinaryFineCell432 L)(μ:Fin 4)(d:LiftVector):ℂ:=
  actualOldOrdinaryEndAliasPhysical432 L F
        (actualOldOrdinaryFineForwardResidue432 L hL r.1 μ,r.2)
        (d-Pi.single μ (actualOldOrdinaryFineForwardCarry432 L r.1 μ))-
        actualOldOrdinaryEndAliasPhysical432 L F r d
end Step17Source.Occupied.Marked
