import ActualEmittedWindowClosureJan02

/-! Exact projections for insertion of newly needed direct
frozen raw tokens in the original base read list. Newly needed
held coarse inputs enter guardCoarse, NOT coarse repaired-role
tokens. All ordered role paths and matched labels stay fixed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "Read"=>ActualOldPhysicalRead432 n m
local notation "rawSeg" s=>s.toList.map ActualOldPhysicalRead432.raw

/-- Replacing the single metadata segment changes only its
raw read set. Its list order does not carry an exterior sign
or a numerical path, which are in the immutable other segments. -/
theorem actualEmittedRawSegmentProjectionJan02
    (pre post:List Read)(raw extra:Finset (Link n)):
    ActualOldPhysicalRead432.rawSet (pre++rawSeg (raw∪extra)++post)=
        ActualOldPhysicalRead432.rawSet (pre++rawSeg raw++post)∪extra ∧
    ActualOldPhysicalRead432.columnSet (pre++rawSeg (raw∪extra)++post)=
        ActualOldPhysicalRead432.columnSet (pre++rawSeg raw++post) ∧
    ActualOldPhysicalRead432.incomingSet (pre++rawSeg (raw∪extra)++post)=
        ActualOldPhysicalRead432.incomingSet (pre++rawSeg raw++post) ∧
    ActualOldPhysicalRead432.coarseSet (pre++rawSeg (raw∪extra)++post)=
        ActualOldPhysicalRead432.coarseSet (pre++rawSeg raw++post):=by
  classical
  constructor
  · unfold ActualOldPhysicalRead432.rawSet
    simp [List.filterMap_append,List.filterMap_map,Function.comp_def,
      ActualOldPhysicalRead432.rawRead,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm]
  · simp [ActualOldPhysicalRead432.columnSet,ActualOldPhysicalRead432.incomingSet,
      ActualOldPhysicalRead432.coarseSet,List.filterMap_append,List.filterMap_map,
      Function.comp_def,ActualOldPhysicalRead432.columnRead,ActualOldPhysicalRead432.incomingRead,
      ActualOldPhysicalRead432.coarseRead]

theorem actualEmittedFullRawClosureJan02{FineCell:Type}
    (pre post:List Read)(raw extra guardRaw:Finset (Link n))
    (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n)(Cell:=FineCell)):
    ActualOldPhysicalRead432.fullRawSet (pre++rawSeg (raw∪extra)++post) F CF (guardRaw∪extra)=
      ActualOldPhysicalRead432.fullRawSet (pre++rawSeg raw++post) F CF guardRaw∪extra:=by
  classical
  obtain ⟨hr,hcol,hinc,_⟩:=actualEmittedRawSegmentProjectionJan02 pre post raw extra
  unfold ActualOldPhysicalRead432.fullRawSet
    actualOldCompleteRawReadUnion432
  rw [hr,hcol,hinc]
  ext e
  simp [or_assoc,or_comm,or_left_comm]

theorem actualEmittedFullCoarseClosureJan02{CoarseCell:Type}
    (pre post:List Read)(raw extra:Finset (Link n))
    (guardCoarse heldExtra:Finset (Link m))(L:ℕ)(CC:CellComplex (n:=m)(Cell:=CoarseCell)):
    ActualOldPhysicalRead432.fullCoarseSet (pre++rawSeg (raw∪extra)++post)
        L CC (guardCoarse∪heldExtra)=
      ActualOldPhysicalRead432.fullCoarseSet (pre++rawSeg raw++post) L CC guardCoarse∪heldExtra:=by
  classical
  obtain ⟨_,hcol,_,hcoarse⟩:=actualEmittedRawSegmentProjectionJan02 pre post raw extra
  unfold ActualOldPhysicalRead432.fullCoarseSet
  rw [hcol,hcoarse]
  ext e
  simp [or_assoc,or_comm,or_left_comm]

end
end Step17Source.Occupied.Marked
