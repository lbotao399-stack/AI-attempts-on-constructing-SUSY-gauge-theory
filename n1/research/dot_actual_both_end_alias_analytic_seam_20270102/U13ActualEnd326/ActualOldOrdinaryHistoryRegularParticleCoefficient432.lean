import ActualOldOrdinaryHistoryParticleCoefficientAE432
import ActualOldOrdinaryHistoryRegularParticleRowAlias432
import ActualOldOrdinaryPhysicalReflectedFourier432
/-! Original reconstructed continuous physical particle coefficient
equals its genuine regular row bank with opposite alias and momentum.
Exactly the signed cover lift changes d→−d, by actual Haar Lebesgue
reflection. No complex conjugation at nonreal strip and no p0 fitted
value. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryHistoryRegularParticleCoefficient432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)(j:Fin 4)
    (r:ActualOldOrdinaryFineCell432 s.L)(d:LiftVector):
    actualPhysicalScalarComplexCoeff432
      (fun x:Momentum=>actualOldOrdinaryHistoryCellEpLiteral432 s tail (actualHistoryRealEmbed432 x) j r) d=
      actualOldOrdinaryEndAliasPhysical432 s.L
        (actualOldOrdinaryParticleReflectedAlias432 s.L
          (actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j)) r (-d):=by
  let F:=actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j
  let G:=actualOldOrdinaryParticleReflectedAlias432 s.L F
  let f:Momentum→ℂ:=fun x=>actualOldOrdinaryEndAliasSymbol432 s.L G r (actualHistoryRealEmbed432 x)
  have h1:actualPhysicalScalarComplexCoeff432
      (fun x:Momentum=>actualOldOrdinaryHistoryCellEpLiteral432 s tail (actualHistoryRealEmbed432 x) j r) d=
      actualPhysicalScalarComplexCoeff432 (fun x=>f (-x)) d:=
    actualOldOrdinaryHistoryParticleCoefficientAE432 s tail hodd j F
      (actualOldOrdinaryHistoryRegularParticleRowAliasRealizes432 s tail hodd j) r d
  exact h1.trans (actualOldOrdinaryPhysicalReflectedFourier432 f d)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryRegularParticleCoefficient432
