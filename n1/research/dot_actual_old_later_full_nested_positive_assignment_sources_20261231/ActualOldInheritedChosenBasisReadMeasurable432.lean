import ActualOldInheritedChosenBasisEnvelope432

/-! Measurable coefficient closure for the exact old numbered
external split tree. All disjoint-union and Koszul masks depend
only on the fixed selected structural subsets. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo XuGap.ActualWickOrderedRecords851
open scoped BigOperators
open MeasureTheory
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))


variable {Z:Type}[MeasurableSpace Z]

theorem actualOldInheritedChosenBasisRead_measurable432 (odd:Mark→Bool)
    (w:List (Z→Finset Mark→OldInheritedExt432 N.val))
    (hm:∀F∈w,∀I:Finset Mark,∀A:Basis,
      Measurable (fun z:Z=>actualOutputCoefficient A (F z I)))
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))(A:Basis):
    Measurable (fun z:Z=>actualOutputCoefficient A
      (actualOldChronologicalInheritedChoice432 odd (w.map (fun F=>F z)) S cs)):=by
  classical
  induction w generalizing S cs A with
  | nil=>
    cases cs <;> simp only [List.map_nil,actualOldChronologicalInheritedChoice432] <;>
      exact measurable_const
  | cons F rest ih=>
    cases cs with
    | nil=>
      simp only [List.map_cons,actualOldChronologicalInheritedChoice432]
      exact measurable_const
    | cons ij cs=>
      by_cases h:Disjoint ij.1 ij.2∧ij.1∪ij.2=S
      · simp only [List.map_cons,actualOldChronologicalInheritedChoice432,if_pos h,
          map_smul,smul_eq_mul,actualExteriorProductCoefficient]
        apply Measurable.mul measurable_const
        apply Finset.measurable_sum
        intro B _
        apply Finset.measurable_sum
        intro C _
        exact ((hm F (by simp) ij.1 B).mul
          (ih (fun G hG=>hm G (by simp [hG])) ij.2 cs C)).mul measurable_const
      · simp only [List.map_cons,actualOldChronologicalInheritedChoice432,if_neg h]
        exact measurable_const

end
end Step17Source.Occupied.Marked
