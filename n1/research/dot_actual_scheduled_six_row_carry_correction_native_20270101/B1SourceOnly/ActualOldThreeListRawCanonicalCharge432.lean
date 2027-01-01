import ActualOldLaterInheritedKeyCharge432

/-! All three actual numbered lists, including true native raw
physical coordinates via original slotOrder.symm. Raw canonical
sorting only permutes its original physical spin-charge labels. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]

theorem actualOldThreeListKeyCharge432
    (raw:List (OldRawIndex N.val))(A C:List (SignedSlot (Slot N.val)))
    (hr:raw.Nodup)(ha:A.Nodup)(hc:C.Nodup):
    ((List.finRange _).map (fun i=>actualOldPhysicalInputCharge432
      (actualOldThreeListKey raw A C hr ha hc i))).sum=
      ((raw.map (fun i=>if actualOldNativeChiralSide432 ((slotOrder N.val).symm i)
        then (1:ZMod 4) else -1)).sum+
        (A.map actualOldSignedCharge432).sum)+(C.map actualOldSignedCharge432).sum:=by
  classical
  let w:=actualOldThreeListWord raw A C
  change ((List.finRange w.length).map (fun i=>actualOldPhysicalInputCharge432 (w.get i))).sum=_
  rw [List.finRange,List.map_ofFn,←List.map_ofFn,List.ofFn_get]
  unfold w actualOldThreeListWord
  simp only [List.map_append,List.map_map,List.sum_append]
  have hRaw:(fun i:OldRawIndex N.val=>actualOldPhysicalInputCharge432
      (.inl ((slotOrder N.val).symm i)))=
      fun i=>if actualOldNativeChiralSide432 ((slotOrder N.val).symm i) then 1 else -1:=rfl
  have hA:(fun i:SignedSlot (Slot N.val)=>actualOldPhysicalInputCharge432 (.inr (.inl i)))=
      actualOldSignedCharge432:=by
    funext i;cases i <;> rfl
  have hC:(fun i:SignedSlot (Slot N.val)=>actualOldPhysicalInputCharge432 (.inr (.inr i)))=
      actualOldSignedCharge432:=by
    funext i;cases i <;> rfl
  simpa [Function.comp_def,hRaw,hA,hC,add_assoc]

theorem actualOldRawCanonicalCharge432
    (l:List (Slot N.val))(a:ℂ)(w:List (OldRawIndex N.val))
    (h:actualOldRawCanonical l=some (a,w)):
    (w.map (fun i=>if actualOldNativeChiralSide432 ((slotOrder N.val).symm i)
      then (1:ZMod 4) else -1)).sum=
      (l.map (fun i=>if actualOldNativeChiralSide432 i then (1:ZMod 4) else -1)).sum:=by
  obtain ⟨_,hp,_⟩:=actualCanonicalOpenData (l.map (slotOrder N.val)) a w h
  have he:=hp.map (fun i=>if actualOldNativeChiralSide432 ((slotOrder N.val).symm i)
    then (1:ZMod 4) else -1)
  simpa [List.map_map,Function.comp_def] using he.sum_eq

end
end Step17Source.Occupied.Marked
