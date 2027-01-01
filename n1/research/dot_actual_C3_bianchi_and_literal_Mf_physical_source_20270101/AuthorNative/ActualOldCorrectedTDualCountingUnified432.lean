import ActualOrdinaryCorrectedTRealTransfer432
import ActualOrdinaryNegativeAliasCore432
import ActualOrdinaryPositiveRowsSymbol432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
theorem actualCorrectedTRealDualAtAlias432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(p:HistMomentum)
    (h:ActualOrdinaryCorrectedTTransferAt432 S step (-p))(l:HistAlias step.L):
    actualRegularTAliasDual S step p l*histD1 (histAliasMomentum step.L p l)=
      (1/(step.L:ℂ)^4) •
        (histD1 p*histF1Diag step (histAliasMomentum step.L p l)):=by
  have h1:=(h (actualOrdinaryNegativeAlias step l)).1
  rw [actualOrdinaryNegativeAliasMomentum step hodd p l] at h1
  have ht:=congrArg Matrix.transpose h1
  simpa only [Matrix.transpose_mul,Matrix.transpose_smul,histD1star,neg_neg,
    Matrix.transpose_transpose,actualRegularTAliasDual,histF1Diag,Matrix.diagonal_transpose] using ht


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualCorrectedTRealDualAtAlias432
