import ActualOldInheritedChosenBasisProvenance432
import ActualOldInheritedChosenBasisReadMeasurable432

/-! Per-provenance Borel coefficient follows exact original
numbered role/path scalar products, not aggregation before
physical guard/rare choice. Every structural mask fixed. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo XuGap.ActualWickOrderedRecords851
open MeasureTheory
noncomputable section
variable {N:ℕ+}{Mark Z:Type}[Fintype Mark][LinearOrder Mark][MeasurableSpace Z]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))

theorem actualOldInheritedChosenProvenanceMeasurable432 (odd:Mark→Bool)
    (w:List (Z→Finset Mark→OldInheritedExt432 N.val))
    (hm:∀F∈w,∀I:Finset Mark,∀A:Basis,
      Measurable (fun z:Z=>actualOutputCoefficient A (F z I)))
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))(A:Basis)(bs:List (Basis×Basis)):
    Measurable (fun z:Z=>actualOldInheritedChosenProvenance432 odd
      (w.map (fun F=>F z)) S cs A bs):=by
  classical
  induction w generalizing S cs A bs with
  | nil=>cases cs <;> cases bs <;> simp only [List.map_nil,actualOldInheritedChosenProvenance432] <;>
      exact measurable_const
  | cons F rest ih=>
    cases cs <;> cases bs <;> simp only [List.map_cons,actualOldInheritedChosenProvenance432]
    all_goals try exact measurable_const
    rename_i ij cs bc bs
    by_cases h:Disjoint ij.1 ij.2∧ij.1∪ij.2=S
    · simp only [if_pos h]
      exact ((measurable_const.mul (hm F (by simp) ij.1 bc.1)).mul
        (ih (fun G hG=>hm G (by simp [hG])) ij.2 cs bc.2 bs)).mul measurable_const
    · simp only [if_neg h]
      exact measurable_const

end
end Step17Source.Occupied.Marked
