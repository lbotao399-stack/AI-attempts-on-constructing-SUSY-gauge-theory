import ActualOrdinaryCorrectedComplementDeficitDecomposition432
import ActualOrdinaryCorrectedTRealTransfer432
import ActualHistoryExteriorD2D1432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix
theorem actualOldFineComplementKillsExact432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hT:ActualOrdinaryCorrectedTTransferAt432 S step p)
    (hH:IsUnit (actualRegularHsymbol S (histAliasMomentum step.L p l))):
    actualOrdinaryFineComplement432 S step p l*
      (actualRegularHsymbol (actualOrdinaryPoleStep S step) p*histD1 p)=0:=by
  unfold actualOrdinaryFineComplement432
  -- use corrected transfer with exact nesting
  simp only [Matrix.mul_assoc]
  rw [(hT l).2]
  have hu:(actualRegularHsymbol S (histAliasMomentum step.L p l))⁻¹*
      actualRegularHsymbol S (histAliasMomentum step.L p l)=1:=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH)
  have hx:(actualRegularHsymbol S (histAliasMomentum step.L p l))⁻¹*
      (actualRegularHsymbol S (histAliasMomentum step.L p l)*histD1 (histAliasMomentum step.L p l)*
        actualRegularA0Alias S step p l)=
      histD1 (histAliasMomentum step.L p l)*actualRegularA0Alias S step p l:=by
    simp only [←Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [hx,←Matrix.mul_assoc,actualHistD2D1Zero432,Matrix.zero_mul]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementKillsExact432
