import ActualOldRawCanonicalChronology432
import ActualOldLaterInheritedMarkAssignedStep432
import ActualOldNativeSelectedAssignmentCharge432

/-! The actual later no-birth key is canonical sorted inherited
A followed by canonical sorted comparison C, DISJOINT type
summands. Its true signed charge sum is exactly both basis
sums, regardless of coincident physical coordinates. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))

theorem actualOldLaterInheritedKeyCharge432 (A C:Basis):
    ((List.finRange _).map (fun i=>actualOldPhysicalInputCharge432
      (actualOldLaterInheritedThreeListKey432 A C i))).sum=
        (∑i∈A,actualOldSignedCharge432 i)+(∑i∈C,actualOldSignedCharge432 i):=by
  classical
  let w:=actualOldThreeListWord ([]:List (OldRawIndex N.val))
    (A.sort (·≤·)) (C.sort (·≤·))
  change ((List.finRange w.length).map (fun i=>actualOldPhysicalInputCharge432 (w.get i))).sum=_
  rw [List.finRange,List.map_ofFn,←List.map_ofFn,List.ofFn_get]
  unfold w actualOldThreeListWord
  simp only [List.map_nil,List.nil_append,List.map_append,List.map_map,List.sum_append]
  have hA:((A.sort (·≤·)).map (fun i=>actualOldPhysicalInputCharge432
      (.inr (.inl i)))).sum=∑i∈A,actualOldSignedCharge432 i:=by
    have he:(fun i:SignedSlot (Slot N.val)=>actualOldPhysicalInputCharge432 (.inr (.inl i)))=
        actualOldSignedCharge432:=by
      funext i;cases i <;> rfl
    rw [he,←List.sum_toFinset _ (Finset.sort_nodup _ _)]
    simp
  have hC:((C.sort (·≤·)).map (fun i=>actualOldPhysicalInputCharge432
      (.inr (.inr i)))).sum=∑i∈C,actualOldSignedCharge432 i:=by
    have he:(fun i:SignedSlot (Slot N.val)=>actualOldPhysicalInputCharge432 (.inr (.inr i)))=
        actualOldSignedCharge432:=by
      funext i;cases i <;> rfl
    rw [he,←List.sum_toFinset _ (Finset.sort_nodup _ _)]
    simp
  simpa [Function.comp_def] using congrArg₂ (·+·) hA hC

end
end Step17Source.Occupied.Marked
