import ActualOldOrdinaryComplementDefinitionCore432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
def ActualOrdinaryCorrectedTTransferAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Prop:=
  ∀l:HistAlias step.L,
    let k:=histAliasMomentum step.L p l
    let O:=actualOrdinaryPoleStep S step
    histD1star k*actualRegularTAlias S step p l=
      (1/(step.L:ℂ)^4) • (histF1Diag step (-k)*histD1star p) ∧
    actualRegularTAlias S step p l*(actualRegularHsymbol O p*histD1 p)=
      actualRegularHsymbol S k*histD1 k*actualRegularA0Alias S step p l


end Step17Source.Occupied.HardTwo
