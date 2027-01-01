import ActualOldOrdinaryAliasInverseSumPrice432
import ActualOldOrdinaryFineCellL2Price432
import ActualOldOrdinaryPhysicalCarryIntegral432
import ActualOldOrdinaryComplexCoverDecay432
/-! Smooth inherited original end pointwise source (j=J−1≥4), prior actual alias
strip representation and analytic periodic extension as explicit
inputs. Exact residue/spin cell and true fine shift in physical
Fourier integral. No new continuum, startup or principal graph claim. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval
set_option maxHeartbeats 1400000

def actualOldOrdinaryEndAliasSymbol432(L:ℕ)(F:HistMomentum→HistAlias L→Fin 4→ℂ)
    (r:ActualOldOrdinaryFineCell432 L)(p:HistMomentum):ℂ:=
  actualOldOrdinaryAliasInverse432 L p (fun l=>F p l r.2) r.1

def actualOldOrdinaryEndAliasDifferenceSymbol432(L:ℕ)(hL:0<L)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)
    (r:ActualOldOrdinaryFineCell432 L)(μ:Fin 4)(p:HistMomentum):ℂ:=
  Complex.exp (Complex.I*p μ*(actualOldOrdinaryFineForwardCarry432 L r.1 μ:ℂ))*
    actualOldOrdinaryEndAliasSymbol432 L F (actualOldOrdinaryFineForwardResidue432 L hL r.1 μ,r.2) p-
      actualOldOrdinaryEndAliasSymbol432 L F r p

def actualOldOrdinaryEndAliasPhysical432(L:ℕ)(F:HistMomentum→HistAlias L→Fin 4→ℂ)
    (r:ActualOldOrdinaryFineCell432 L)(d:LiftVector):ℂ:=
  actualPhysicalScalarComplexCoeff432
    (fun p:Momentum=>actualOldOrdinaryEndAliasSymbol432 L F r (fun i=>(p i:ℂ))) d

end Step17Source.Occupied.Marked
