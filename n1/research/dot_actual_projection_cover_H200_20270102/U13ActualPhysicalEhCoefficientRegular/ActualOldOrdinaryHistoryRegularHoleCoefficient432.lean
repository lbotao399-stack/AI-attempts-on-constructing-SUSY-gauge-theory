import ActualOldOrdinaryHistoryHoleCoefficientAE432
import ActualOldOrdinaryHistoryRegularHoleAlias432
/-! Exact actual continuous ORIGINAL physical Eh Fourier coefficient
equals same true regular weighted alias end, not a fitted coefficient.
All puncture guards actual. The exceptional point p=0 is measure zero.
No analytic price is asserted beyond this coefficient readback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryHistoryRegularHoleCoefficient432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)(j:Fin 4)
    (r:ActualOldOrdinaryFineCell432 s.L)(d:LiftVector):
    actualPhysicalScalarComplexCoeff432
      (fun x:Momentum=>actualOldOrdinaryHistoryCellEhLiteral432 s tail (actualHistoryRealEmbed432 x) r j) d=
      actualOldOrdinaryEndAliasPhysical432 s.L (actualOldOrdinaryHistoryRegularHoleAlias432 s tail j) r d:=by
  exact actualOldOrdinaryHistoryHoleCoefficientAE432 s tail hodd j
    (actualOldOrdinaryHistoryRegularHoleAlias432 s tail j)
    (actualOldOrdinaryHistoryRegularHoleAliasRealizes432 s tail hodd j) r d

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryRegularHoleCoefficient432
