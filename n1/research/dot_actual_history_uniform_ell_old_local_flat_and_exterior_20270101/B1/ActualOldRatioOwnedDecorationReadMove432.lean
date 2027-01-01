import ActualOldPhysicalTwoListOwnerDecoration432

/-! The original selected d-dependent path/target read list
assigned to each genuine old/region owner is identical under
a literal injective old-key rebind. No new ratio unit owns a
slot/path. This keeps the complete ordered read list including
repeats; physical guard ownership is NOT reassigned merely
by changing artificial send direction. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {K Out Read Old New:Type}[Fintype K][Fintype Out]
  [DecidableEq Old][DecidableEq New]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(P:PathMatrix K K)
variable (o:ActualPathReadRegistry432 O Read)(p:ActualPathReadRegistry432 P Read)
variable (slotRead:K→List Read)(outRead:Out→List Read)
variable (own:K→Option Old)(own':K→Option New)
variable (e:Old↪New)(hOwn:∀k,own' k=(own k).map e)
variable (d:ActualPhysicalAssignment key O P)

theorem actualOldRatioOldOwnerDecorationReadEq432(v:Old):
    actualOldOwnedDecorationReads432 key O P o p slotRead outRead own' d (e v)=
      actualOldOwnedDecorationReads432 key O P o p slotRead outRead own d v:=by
  unfold actualOldOwnedDecorationReads432
  congr 1
  apply List.filter_congr
  intro i _
  rw [hOwn]
  cases hh:own (key i) <;> simp [e.injective.eq_iff]

theorem actualOldRatioNewUnitOwnerDecorationEmpty432(v:New)
    (hv:∀q:Old,e q≠v):
    actualOldOwnedDecorationReads432 key O P o p slotRead outRead own' d v=[]:=by
  unfold actualOldOwnedDecorationReads432
  have he:(List.finRange n).filter (fun i=>own' (key i)==some v)=[]:=by
    apply List.filter_eq_nil.mpr
    intro i _
    rw [hOwn]
    cases hh:own (key i) <;> simp [hv]
  rw [he]
  rfl

end
end Step17Source.Occupied.Marked
