import ActualOrdinaryPhysicalQuotientGauge432
import ActualHistoryIntegerMomentumPeriod432

/-! Exact literal one-step straight connector gauge response on
each actual alias. The quotient representative preserves the
same one soft noise row before any estimate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualOrdinaryAliasQLine432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(i:Fin 4):
    histQ (histAliasMomentum step.L p l) i*histLine step.L (histAliasMomentum step.L p l) i=
      histQ p i:=by
  let d:ActualHistoryIntShift432:=fun i=>((l i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)
  have he:histAliasMomentum step.L p l=
      histScale step.L (actualHistoryMomentumTranslate432 p d):=by
    funext j
    unfold histAliasMomentum histScale actualHistoryMomentumTranslate432 d
    push_cast
    ring
  rw [he,actualHistLineQChain432 step.L step.hL,actualHistQPeriod432]

theorem actualOrdinaryAliasQFilter432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(i:Fin 4):
    histFilter step.L step.J (histAliasMomentum step.L p l) i*
      histQ (histAliasMomentum step.L p l) i=
      actualOrdinaryQuotientBox432 step p l*histQ p i:=by
  unfold histFilter actualOrdinaryQuotientBox432
  rw [show histLine step.L (histAliasMomentum step.L p l) i*
      histQ (histAliasMomentum step.L p l) i=histQ p i from by
    rw [mul_comm,actualOrdinaryAliasQLine432]]
  <;> ring

def actualOrdinaryAliasNoiseMode432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(i:Fin 4):ℂ:=
  (∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*a l i)-
      histQ p i*χ

theorem actualOrdinaryQuotientNoiseInvariant432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(i:Fin 4):
    actualOrdinaryAliasNoiseMode432 step p
      (actualOrdinaryQuotientFine432 step p a χ)
      (actualOrdinaryQuotientCoarse432 step p a χ) i=
      actualOrdinaryAliasNoiseMode432 step p a χ i:=by
  unfold actualOrdinaryAliasNoiseMode432 actualOrdinaryQuotientFine432 actualOrdinaryQuotientCoarse432
  simp_rw [mul_sub,←mul_assoc,actualOrdinaryAliasQFilter432,Finset.sum_sub_distrib]
  have he:(∑l:HistAlias step.L,
      actualOrdinaryQuotientBox432 step p l*histQ p i*
        actualOrdinaryQuotientPotential432 step p a χ l)=
      histQ p i*(∑l:HistAlias step.L,
        actualOrdinaryQuotientBox432 step p l*actualOrdinaryQuotientPotential432 step p a χ l):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryQuotientNoiseInvariant432
