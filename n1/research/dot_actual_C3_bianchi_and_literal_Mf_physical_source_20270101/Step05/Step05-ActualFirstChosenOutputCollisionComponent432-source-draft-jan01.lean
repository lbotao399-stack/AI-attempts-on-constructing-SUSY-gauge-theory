import Step05ActualFirstChosenOpenTargetSupport432

/-! The actual finite chosen path's literal output site enters the
same actual augmented selected read, including own-window closure.
Equal output coordinates force one physical selected component. -/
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
variable (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(cutC:Paper.Lattice M)
variable {I:Type}[Fintype I][DecidableEq I]
variable (w:Windows I (Link (N*2).val×Fin 3))
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable {n:ℕ}
variable (key:Fin n↪ActualSlots (Slot N))
variable (O:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
variable (C:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
variable [LinearOrder (SignedSlot (Slot M))]
variable (rO:ActualPathReadRegistry432 O (ActualFirstPhysicalRead432 N M))
variable (rC:ActualPathReadRegistry432 C (ActualFirstPhysicalRead432 N M))
variable (d:ActualPhysicalAssignment key O C)
variable (guard:Fin n→ActualFirstChosenRouteGuardRecord432 N M (I:=I))
variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (Bank:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
local notation "V"=>ActualSelectedGasKey Bank
local notation "Aug"=>actualWickAugmentedBank Bank n
variable (old:V→ActualFirstCompleteSupportRecord432 N M (I:=I))
variable (oldRead:V→ActualOutputDecoratedRead N M)
variable (routeRead:Fin n→ActualOutputDecoratedRead N M)
local notation "T"=>actualFirstChosenAssignmentAugmentedRecord432 N M cutN cutC
  key O C rO rC d guard Bank old
local notation "fullRead"=>actualFirstAugmentedGasWithWindows432 N M L cutF cutN w F CF CC
  Bank n oldRead routeRead T

theorem actualFirstChosenOpenTargetFullRead432 (i:Fin n)(p:OpenOccurrence key O i)
    (hd:d i=.inl p):
    actualFirstOpenTargetNativeSite432 M cutC p.1∈projectedDecoratedSupport N M L cutN
      (fullRead (actualWickAugmentedRouteKey Bank n i)):=by
  classical
  let k:=actualWickAugmentedRouteKey Bank n i
  have hdecode:actualWickAugmentedDecode Bank n k=.inr i:=rfl
  apply actualProjectedSupportOwnWindowEnlarge432 N M L cutN _ _
  rw [actualFirstAugmentedGasSupport432]
  apply Finset.mem_union_right
  unfold actualFirstChosenAssignmentAugmentedRecord432
  rw [show actualWickAugmentedDecode Bank n k=.inr i from rfl]
  exact actualFirstChosenOpenTargetSupport432 N M cutN cutC key O C rO rC d L cutF w F CF CC guard i p hd

theorem actualFirstChosenOutputCollisionSameComponent432
    (i j:Fin n)(p:OpenOccurrence key O i)(q:OpenOccurrence key O j)
    (hi:d i=.inl p)(hj:d j=.inl q)(he:p.1=q.1):
    actualPhysicalComponentOf N M L cutN Aug fullRead (actualWickAugmentedRouteKey Bank n i)=
      actualPhysicalComponentOf N M L cutN Aug fullRead (actualWickAugmentedRouteKey Bank n j):=by
  apply (actualPhysicalComponentOf_exact N M L cutN Aug fullRead _ _).mpr
  apply actualProjectedSharedRead_join N M L cutN fullRead _ _
    (actualFirstOpenTargetNativeSite432 M cutC p.1)
  · exact actualFirstChosenOpenTargetFullRead432 N M L cutF cutN cutC w F CF CC key O C rO rC d
      guard Bank old oldRead routeRead i p hi
  · rw [he]
    exact actualFirstChosenOpenTargetFullRead432 N M L cutF cutN cutC w F CF CC key O C rO rC d
      guard Bank old oldRead routeRead j q hj

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstChosenOutputCollisionSameComponent432
