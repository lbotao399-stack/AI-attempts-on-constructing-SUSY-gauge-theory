import Step05ActualFirstChosenAssignmentRouteRecord432
import Step05ActualFirstAugmentedFullWindowRouteContains432

/-! Exact actual selected open output structural site. The original
finite route registry appends outRead to each open token list;
its coarseSite read is present even if numerical coefficient zero. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.Sprint19 XuGap.ActualRepairReferenceCell851
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (cutN:Paper.Lattice N)(cutC:Paper.Lattice M)

def actualFirstOpenTargetNativeSite432 (q:SignedSlot (Slot M)):NativeSite M.val:=
  toNativeSite ((siteEquiv M cutC).symm (((actualSpinSlotSplit M (Sum.elim id id q)).1).1))

variable {n:ℕ}
variable (key:Fin n↪ActualSlots (Slot N))
variable (O:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
variable (C:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
variable [LinearOrder (SignedSlot (Slot M))]
variable (rO:ActualPathReadRegistry432 O (ActualFirstPhysicalRead432 N M))
variable (rC:ActualPathReadRegistry432 C (ActualFirstPhysicalRead432 N M))
variable (d:ActualPhysicalAssignment key O C)

theorem actualFirstChosenOpenTargetRead432 (i:Fin n)(p:OpenOccurrence key O i)
    (hd:d i=.inl p):
    ActualFirstPhysicalRead432.coarseSite
      ((siteEquiv M cutC).symm (((actualSpinSlotSplit M (Sum.elim id id p.1)).1).1))∈
      actualFirstChosenAssignmentRouteReads432 N M cutN cutC key O C rO rC d i:=by
  unfold actualFirstChosenAssignmentRouteReads432 actualAssignedSlotReadList432
  simp [hd,actualFirstActualCoarseSlotSite432]

variable (L:ℕ)(cutF:Paper.Lattice (N*2))
variable {I:Type}[Fintype I][DecidableEq I]
variable (w:Windows I (Link (N*2).val×Fin 3))
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (guard:Fin n→ActualFirstChosenRouteGuardRecord432 N M (I:=I))
local notation "W"=>actualFirstCompatibleCommonFineExpansion432 N M F L

theorem actualFirstChosenOpenTargetSupport432 (i:Fin n)(p:OpenOccurrence key O i)
    (hd:d i=.inl p):
    actualFirstOpenTargetNativeSite432 M cutC p.1∈
      (actualFirstChosenAssignmentRouteRecord432 N M cutN cutC key O C rO rC d guard i).support
        W L cutF cutN F CF CC w:=by
  classical
  have hr:=actualFirstChosenOpenTargetRead432 N M cutN cutC key O C rO rC d i p hd
  unfold ActualFirstCompleteSupportRecord432.support
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  unfold actualFirstOpenTargetNativeSite432 ActualFirstPhysicalRead432.coarseSiteSet
  apply Finset.mem_image.mpr
  refine ⟨_,?_,rfl⟩
  apply List.mem_toFinset.mpr
  apply List.mem_filterMap.mpr
  exact ⟨_,hr,rfl⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstChosenOpenTargetSupport432
