import ActualOldActualWickTotalParity432
import ActualOldOuterCompletedOrderedBankCovariance432

/-! Permuting the actual already OUTER-COMPLETED total-even
bank factors is allowed by the original external sign and
physical exterior parity. This does not permit permuting raw
operator letters before Wick. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
noncomputable section
open scoped BigOperators
variable {E O:Type}[Fintype E][LinearOrder E][Fintype O][LinearOrder O]
local notation "Bank"=>ExternalBank (ExtLabel:=E)(Out:=O)

theorem actualOldFullBankUnitEven432(odd:E→Bool):
    actualOldEvenTotalBank432 odd (actualFullBankUnit (ExtLabel:=E)(Out:=O)):=by
  intro I
  by_cases h:I=∅
  · subst I
    simp [actualFullBankUnit,actualOldOddMarkCount432,actualOldExteriorOneParity432]
  · simp only [actualFullBankUnit,h,if_false]
    exact actualOldExteriorParityZero432 _

theorem actualOldFullBankOrderedProdEven432(odd:E→Bool)(L:List Bank)
    (h:∀F∈L,actualOldEvenTotalBank432 odd F):
    actualOldEvenTotalBank432 odd (actualFullBankOrderedProd odd L):=by
  induction L with
  | nil=>exact actualOldFullBankUnitEven432 odd
  | cons F fs ih=>
    exact actualOldEvenTotalBankProduct432 odd F _ (h F (by simp))
      (ih (fun G hg=>h G (by simp [hg])))

theorem actualOldFullBankOrderedProdPerm432(odd:E→Bool)(L L':List Bank)
    (hPerm:L.Perm L')(hEven:∀F∈L,actualOldEvenTotalBank432 odd F):
    actualFullBankOrderedProd odd L=actualFullBankOrderedProd odd L':=by
  induction hPerm with
  | nil=>rfl
  | cons F h ih=>
    simp only [actualFullBankOrderedProd]
    rw [ih (fun G hg=>hEven G (by simp [hg]))]
  | swap F G fs=>
    simp only [actualFullBankOrderedProd]
    rw [←actualOldExternalBankAssoc432,←actualOldExternalBankAssoc432]
    rw [actualOldEvenTotalBankComm432 odd G F (hEven G (by simp)) (hEven F (by simp))]
  | trans h₁ h₂ ih₁ ih₂=>
    exact (ih₁ hEven).trans (ih₂ (fun F hF=>hEven F (h₁.mem_iff.mpr hF)))

/-- The physical signed order transport may produce a
different literal finite enumeration of the same actual
selected flagged/omitted-correction copies. An actual
permutation receipt, including original repetitions and
multiplicities, is enough when all those complete factors
are total-even. The true real prefactor is once. -/
theorem actualOldFullBankRestoredPermMove432
    (σ:ℂ→+*ℂ)(Φ:CoeffExt (Out:=O)→+*CoeffExt (Out:=O))
    (hc:∀c:ℂ,∀F:CoeffExt (Out:=O),Φ(c•F)=σ c•Φ F)
    (odd:E→Bool)(hSign:∀I J:Finset E,σ(actualExternalProductSign odd I J)=actualExternalProductSign odd I J)
    (c c':ℂ)(L L':List Bank)
    (hEven:∀F∈L.map (fun B I=>Φ(B I)),actualOldEvenTotalBank432 odd F)
    (hPerm:L'.Perm (L.map (fun B I=>Φ(B I))))(hcc:σ c=c')(I:Finset E):
    Φ(c•actualFullBankOrderedProd odd L I)=
      c'•actualFullBankOrderedProd odd L' I:=by
  have h0:Φ(actualFullBankOrderedProd odd L I)=
        actualFullBankOrderedProd odd (L.map (fun B I=>Φ(B I))) I:=by
    induction L generalizing I with
    | nil=>by_cases h:I=∅ <;> simp [actualFullBankOrderedProd,actualFullBankUnit,h]
    | cons A rest ih=>
      simp only [actualFullBankOrderedProd,List.map_cons,actualEvaluatedExternalProduct]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro J _
      apply Finset.sum_congr rfl
      intro K _
      by_cases h:Disjoint J K∧J∪K=I
      · simp [h,hc,hSign,map_mul,ih]
      · simp [h]
  rw [hc,hcc,h0,actualOldFullBankOrderedProdPerm432 odd _
    L' hPerm.symm hEven]

end
end Step17Source.Occupied.Marked
