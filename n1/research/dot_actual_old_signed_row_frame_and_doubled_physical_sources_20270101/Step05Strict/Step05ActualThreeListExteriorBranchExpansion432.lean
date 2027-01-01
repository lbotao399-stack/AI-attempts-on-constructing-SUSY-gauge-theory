import Step05ActualWickRelabelOpenTransfer432

/-! Explicit exact finite branch presentation of the original formal
three-list Wick operator, proven by actual separate exterior linearity.
All original branch list multiplicities and signs retained. No
assumption of the separately absent historical branch constructor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualWickOrderedRecords851
variable {f:Type*}[DecidableEq f]

abbrev ActualExteriorSourceWord432 (σ:Type*):=ℂ×List σ

def actualExteriorSourceWordValue432 {σ:Type*}[DecidableEq σ]
    (w:ActualExteriorSourceWord432 σ):ExteriorAlgebra ℂ (σ→₀ℂ):=
  w.1 • actualWickSideExteriorWord432 w.2

local notation "Wick" => actualThreeListExteriorInputWick432

theorem actualThreeListExteriorInputWickListRaw432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (raw:List (ActualExteriorSourceWord432 f))
    (old comp:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)):
    Wick c h (raw.map actualExteriorSourceWordValue432).sum old comp =
      (raw.map fun a=>Wick c h (actualExteriorSourceWordValue432 a) old comp).sum:=by
  induction raw with
  | nil=>simp [actualThreeListExteriorInputWick432]
  | cons a raw ih=>simp only [List.map_cons,List.sum_cons,
      actualThreeListExteriorInputWickAddRaw432,ih]

theorem actualThreeListExteriorInputWickListOld432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))
    (old:List (ActualExteriorSourceWord432 (SignedSlot f)))
    (comp:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)):
    Wick c h raw (old.map actualExteriorSourceWordValue432).sum comp =
      (old.map fun b=>Wick c h raw (actualExteriorSourceWordValue432 b) comp).sum:=by
  induction old with
  | nil=>simp [actualThreeListExteriorInputWick432]
  | cons b old ih=>simp only [List.map_cons,List.sum_cons,
      actualThreeListExteriorInputWickAddOld432,ih]

theorem actualThreeListExteriorInputWickListComparison432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))(old:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ))
    (comp:List (ActualExteriorSourceWord432 (SignedSlot f))):
    Wick c h raw old (comp.map actualExteriorSourceWordValue432).sum =
      (comp.map fun q=>Wick c h raw old (actualExteriorSourceWordValue432 q)).sum:=by
  induction comp with
  | nil=>simp [actualThreeListExteriorInputWick432]
  | cons q comp ih=>simp only [List.map_cons,List.sum_cons,
      actualThreeListExteriorInputWickAddComparison432,ih]

theorem actualThreeListExteriorInputWickSingleBranch432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (a:ActualExteriorSourceWord432 f)(b q:ActualExteriorSourceWord432 (SignedSlot f)):
    Wick c h (actualExteriorSourceWordValue432 a)
      (actualExteriorSourceWordValue432 b) (actualExteriorSourceWordValue432 q) =
      (a.1*b.1*q.1) • actualThreeListFormalWick432 c h (threeListKey a.2 b.2 q.2):=by
  simp [actualExteriorSourceWordValue432,actualThreeListExteriorInputWickSMulRaw432,
    actualThreeListExteriorInputWickSMulOld432,actualThreeListExteriorInputWickSMulComparison432,
    actualThreeListExteriorInputWickWords432,smul_smul,mul_assoc]
  congr 1
  ring

theorem actualThreeListExteriorInputWickBranchExpansion432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (raw:List (ActualExteriorSourceWord432 f))
    (old comp:List (ActualExteriorSourceWord432 (SignedSlot f))):
    Wick c h (raw.map actualExteriorSourceWordValue432).sum
      (old.map actualExteriorSourceWordValue432).sum
      (comp.map actualExteriorSourceWordValue432).sum =
      (raw.map fun a=>(old.map fun b=>(comp.map fun q=>
        (a.1*b.1*q.1) • actualThreeListFormalWick432 c h
          (threeListKey a.2 b.2 q.2)).sum).sum).sum:=by
  rw [actualThreeListExteriorInputWickListRaw432]
  simp_rw [actualThreeListExteriorInputWickListOld432]
  simp_rw [actualThreeListExteriorInputWickListComparison432]
  simp only [actualThreeListExteriorInputWickSingleBranch432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualThreeListExteriorInputWickBranchExpansion432
