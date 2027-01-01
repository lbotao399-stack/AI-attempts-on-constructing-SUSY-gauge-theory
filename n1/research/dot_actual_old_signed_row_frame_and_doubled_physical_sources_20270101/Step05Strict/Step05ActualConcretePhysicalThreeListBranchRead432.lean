import Step05ActualThreeListPhysicalExteriorBaseRead432

/-! Exact original physical path coefficient read on the concrete
raw/inherited/comparison exterior input source expansion. Every
branch occurrence has its actual distinct finite physical key,
and the original actualPathWickRead is used literally, not a new
coefficient oracle. The finite branch list is the independently
proved concrete source replacement, not an inferred old wrapper. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
variable {f c:Type}[Fintype f][LinearOrder f][LinearOrder (SignedSlot f)]
  [Fintype c][LinearOrder (SignedSlot c)]
variable {n:ℕ}{Owner Read:Type*}
variable (e:Fin n≃f)
variable (raw:ExteriorAlgebra ℂ (f→₀ℂ))
variable (old:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ))
variable (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read)))
variable (O:PathMatrix (ActualSlots f) (SignedSlot c))
variable (A:PathMatrix (ActualSlots f) (ActualSlots f))
local notation "C"=>continuedPath actualSide A
local notation "B"=>actualThreeListConcreteSourceBranchWords432 e raw old rs

def actualConcretePhysicalThreeListBranchRead432
    (h:ℝ)(out:Finset (SignedSlot c))(i:Fin (B).length):ℂ:=
  let w:=(B).get i
  let key:=actualThreeListConcreteSourceKey432 e raw old rs w.1 w.2.1 w.2.2 (List.get_mem _ _)
  (w.1.1*w.2.1.1*w.2.2.1)*actualPathWickRead key O C h out

theorem actualConcretePhysicalThreeListBranchRead432_exact
    (h:ℝ)(out:Finset (SignedSlot c))(i:Fin (B).length):
    actualConcretePhysicalThreeListBranchRead432 e raw old rs O A h out i =
      actualOutputCoefficient out
        (actualOpenTransfer (actualThreeListPhysicalOpenVector432 O)
          (actualThreeListConcreteSourceBranchValue432 (signed A) h ((B).get i))) :=by
  unfold actualConcretePhysicalThreeListBranchRead432 actualThreeListConcreteSourceBranchValue432
  simp only
  let w:=(B).get i
  let hh:=actualThreeListConcreteSourceBranchDistinct432 e raw old rs w.1 w.2.1 w.2.2 (List.get_mem _ _)
  change (w.1.1*w.2.1.1*w.2.2.1)*
      actualPathWickRead (actualThreeListKeyEmbedding432 w.1.2 w.2.1.2 w.2.2.2 hh.1 hh.2.1 hh.2.2)
        O C h out = _
  rw [actualThreeListPhysicalExteriorWordsRead432]
  unfold actualThreeListPhysicalExteriorWick432
  rw [actualThreeListExteriorInputWickWords432,map_smul,map_smul,smul_eq_mul]

theorem actualConcretePhysicalThreeListExteriorRead432 (h:ℝ)(out:Finset (SignedSlot c)):
    actualOutputCoefficient out
      (actualThreeListPhysicalExteriorWick432 O A h raw old
        (actualWholeComparisonSymbol ((rs.map fun r=>r.map ActualComparisonSelectedRegionTerm432.term).map
          fun r=>r.map (actualComparisonOccurrenceTermPhysical432 e)))) =
      ∑ i:Fin (B).length,actualConcretePhysicalThreeListBranchRead432 e raw old rs O A h out i:=by
  unfold actualThreeListPhysicalExteriorWick432
  rw [actualThreeListConcreteSourceExpansion432,map_list_sum,map_list_sum]
  simp only [List.map_map,Function.comp_def]
  rw [Fin.sum_univ_def]
  rw [List.finRange,List.map_ofFn]
  congr 1
  conv_lhs => rw [←List.ofFn_get B,List.map_ofFn]
  congr 1
  funext i
  exact (actualConcretePhysicalThreeListBranchRead432_exact e raw old rs O A h out i).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualConcretePhysicalThreeListExteriorRead432
