import ActualOldRatioOwnedDecorationReadMove432
import ActualOldRatioCompressedComponentReadSet432
import ActualOldProvenanceRegisteredBranchFromReads432

/-! Actual per-key complete branch-query list. The new ratio unit
does not own an old/comparison slot. Existing true role/guard/repair
base read list is retained under the old-key embedding. This is
a read-list identity, not a numerical observer or a changed graph.
Source only. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualRecordPathAssignments851
noncomputable section
variable {K Out Read Old New:Type}[Fintype K][Fintype Out]
  [DecidableEq Old][DecidableEq New]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(P:PathMatrix K K)
variable (o:ActualPathReadRegistry432 O Read)(p:ActualPathReadRegistry432 P Read)
variable (slotRead:K→List Read)(outRead:Out→List Read)
variable (own:K→Option Old)(own':K→Option New)
variable (e:Old↪New)(hOwn:∀k,own' k=(own k).map e)
variable (d:ActualPhysicalAssignment key O P)
variable (b:Old→List Read)(b':New→List Read)(hb:∀v,b'(e v)=b v)

theorem actualOldRatioOldKeyCompleteQueryEq432(v:Old):
    b'(e v)++actualOldOwnedDecorationReads432 key O P o p slotRead outRead own' d (e v)=
      b v++actualOldOwnedDecorationReads432 key O P o p slotRead outRead own d v:=by
  rw [hb,actualOldRatioOldOwnerDecorationReadEq432 key O P o p slotRead outRead own own' e hOwn d]

theorem actualOldRatioNewUnitCompleteQueryEq432(v:New)
    (hv:∀u:Old,e u≠v):
    b' v++actualOldOwnedDecorationReads432 key O P o p slotRead outRead own' d v=b' v:=by
  rw [actualOldRatioNewUnitOwnerDecorationEmpty432 key O P o p slotRead outRead own own' e hOwn d v hv]
  simp

end
end Step17Source.Occupied.Marked
