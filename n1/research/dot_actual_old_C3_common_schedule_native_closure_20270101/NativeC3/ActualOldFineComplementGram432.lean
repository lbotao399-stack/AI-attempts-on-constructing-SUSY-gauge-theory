import ActualOldFineComplementUniformRealCap432
import ActualOrdinaryC3DefectRange432
import ActualOldUniformTAliasReality432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
theorem actualOldFineComplementGram432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hReal:∀l:HistAlias step.L,∀i,(histAliasMomentum step.L p l i).im=0)
    (hHi:∀l:HistAlias step.L,((actualRegularHsymbol S (histAliasMomentum step.L p l))⁻¹).IsHermitian)
    (hT:∀l:HistAlias step.L,actualRegularTAliasDual S step p l=(actualRegularTAlias S step p l)ᴴ):
    actualOrdinaryFineComplementGram432 S step p=(step.L:ℂ)^4 •
      ∑l:HistAlias step.L,(actualOrdinaryFineComplement432 S step p l)ᴴ*actualOrdinaryFineComplement432 S step p l:=by
  unfold actualOrdinaryFineComplementGram432 actualOrdinaryFineComplement432
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  dsimp only
  rw [hT l,actualHistDnextRealStar432 2 _ (hReal l),Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    show ((actualRegularHsymbol S (histAliasMomentum step.L p l))⁻¹)ᴴ=
      (actualRegularHsymbol S (histAliasMomentum step.L p l))⁻¹ from hHi l]
  simp only [Matrix.mul_assoc]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementGram432
