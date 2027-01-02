import ActualOldOrdinaryAliasCellDFT432
import ActualOldOrdinaryVariableAliasTransferBounds432
import ActualHistoryAliasSeam432
/-! Literal actual alias reindex at coarse 2π seam.
True fine momentum wrap is a genuine integer period; each
residue Fourier phase and true t_l are preserved at reindexed
actual l. Not separate t_l periodicity at fixed alias. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Complex Step17Source.Occupied.Marked
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryFineResiduePhasePeriod432(L:ℕ)(q:HistMomentum)
    (r:HistAlias L)(d:ActualHistoryIntShift432):
    Complex.exp (Complex.I*∑i:Fin 4,actualHistoryMomentumTranslate432 q d i*(actualHistAliasOffset432 L r i:ℂ))=
      Complex.exp (Complex.I*∑i:Fin 4,q i*(actualHistAliasOffset432 L r i:ℂ)):=by
  let n:ℤ:=∑i:Fin 4,d i*actualHistAliasOffset432 L r i
  have he:(∑i:Fin 4,actualHistoryMomentumTranslate432 q d i*(actualHistAliasOffset432 L r i:ℂ))=
    (∑i:Fin 4,q i*(actualHistAliasOffset432 L r i:ℂ))+(2*Real.pi:ℂ)*(n:ℂ):=by
    unfold actualHistoryMomentumTranslate432
    simp_rw [add_mul,mul_assoc]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    congr 1
    dsimp [n]
    push_cast
    rfl
  rw [he]
  exact actualHistoryExpIntegerPeriod432 _ n

theorem actualOldOrdinaryAliasPhaseComplexSeam432(L:ℕ)(hL:1<L)(p:HistMomentum)(axis:Fin 4)(l r:HistAlias L):
    actualAliasPhysicalPhase432 L (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l r=
      actualAliasPhysicalPhase432 L p (actualHistoryAliasShift432 L (by omega) axis l) r:=by
  rw [←actualOldOrdinaryAliasPhaseExisting432,←actualOldOrdinaryAliasPhaseExisting432]
  unfold actualOldOrdinaryFineAliasPhase432
  rw [actualHistoryAliasMomentumSeam432 L hL p axis l]
  exact actualOldOrdinaryFineResiduePhasePeriod432 L _ r _

theorem actualOldOrdinaryAliasTComplexSeam432(L m:ℕ)(hL:1<L)(p:HistMomentum)(axis:Fin 4)(l:HistAlias L):
    actualOldOrdinaryVariableAliasT432 L m (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l=
      actualOldOrdinaryVariableAliasT432 L m p (actualHistoryAliasShift432 L (by omega) axis l):=by
  unfold actualOldOrdinaryVariableAliasT432
  rw [actualHistoryAliasMomentumSeam432 L hL p axis l,actualHistBoxPeriod432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFineResiduePhasePeriod432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasPhaseComplexSeam432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasTComplexSeam432
