import ActualOldProvenanceRegisteredBranchFromReads432
import ActualOldOrdinaryPerOwnerDecoratedGraphReads432
import ActualOldOrdinaryProjectedGraphAdapter432

/-! Explicit literal selected input/send/accept/open-output
site incidence before the original graph. Existing actual
owned reads already carry the sender/target dependency;
this makes physical site tokens explicit even for a path
with no gauge links. All assigned input slots and output
coordinates retain their exact original owner. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualOrdinaryProjectedComponentWindow851 XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
variable {N M:ℕ+}{Owner:Type}[DecidableEq Owner]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
local notation "K0"=>ActualSlots (Slot N.val)
local notation "Out"=>SignedSlot (Slot M.val)
def actualExplicitInputPhysicalSiteJan02:K0→Site N.val
  | .inl a=>(actualOldComparisonUnderlyingCoord432 a).1
  | .inr (.inl a)=>(actualOldComparisonUnderlyingCoord432 a).1
  | .inr (.inr a)=>(actualOldComparisonUnderlyingCoord432 a).1

variable {n:ℕ}(key:Fin n↪K0)
variable (OP:PathMatrix K0 Out)(CP:PathMatrix K0 K0)
variable (own:K0→Option Owner)
variable (d:ActualPhysicalAssignment key OP CP)

/-- Every original assigned input site, the target of each
selected send, and actual output of each open occurrence.
Do not choose an owner by a nonzero coefficient. -/
def actualExplicitAssignedSlotSitesJan02(i:Fin n):List Read:=
  [.fineSite (actualExplicitInputPhysicalSiteJan02 (key i))]++
    (match d i with
      | .inl p=>[.coarseSite (actualOldComparisonUnderlyingCoord432 p.1).1]
      | .inr (.inl p)=>[.fineSite (actualExplicitInputPhysicalSiteJan02 (key p.1))]
      | .inr (.inr _)=>[])

def actualExplicitInputOwnerSiteReadsJan02(r:Owner):List Read:=
  ((List.finRange n).filter (fun i=>own (key i)==some r)).flatMap
    (actualExplicitAssignedSlotSitesJan02 key OP CP d)

theorem actualExplicitInputOwnerSiteMemJan02(i:Fin n)(r:Owner)
    (hi:own (key i)=some r):
    (.fineSite (actualExplicitInputPhysicalSiteJan02 (key i)):Read)∈
      actualExplicitInputOwnerSiteReadsJan02 key OP CP own d r:=by
  unfold actualExplicitInputOwnerSiteReadsJan02
  exact List.mem_flatMap.mpr ⟨i,by simp [hi],by simp [actualExplicitAssignedSlotSitesJan02]⟩

theorem actualExplicitSendOwnerTargetMemJan02(i j:Fin n)(r:Owner)
    (hi:own (key i)=some r)(p:CP.Path (key i) (key j))
    (hs:d i=.inr (.inl ⟨j,p⟩)):
    (.fineSite (actualExplicitInputPhysicalSiteJan02 (key j)):Read)∈
      actualExplicitInputOwnerSiteReadsJan02 key OP CP own d r:=by
  unfold actualExplicitInputOwnerSiteReadsJan02
  exact List.mem_flatMap.mpr ⟨i,by simp [hi],by simp [actualExplicitAssignedSlotSitesJan02,hs]⟩

theorem actualExplicitOpenOwnerOutputMemJan02(i:Fin n)(r:Owner)
    (hi:own (key i)=some r)(p:OpenOccurrence key OP i)(ho:d i=.inl p):
    (.coarseSite (actualOldComparisonUnderlyingCoord432 p.1).1:Read)∈
      actualExplicitInputOwnerSiteReadsJan02 key OP CP own d r:=by
  unfold actualExplicitInputOwnerSiteReadsJan02
  exact List.mem_flatMap.mpr ⟨i,by simp [hi],by simp [actualExplicitAssignedSlotSitesJan02,ho]⟩

/-- Attach actual selected incidence, and the original full
old owner/repair reads, before original graph. A selected
send cannot cross the actual graph's connected components. -/
variable (B:Owner→ActualOrdinaryDecoratedRead N.val M.val)
variable (baseRead:Owner→List Read)
variable (raw:Owner→List Read→Finset (Link N.val))
variable (coarse:Owner→List Read→Finset (Link M.val))
variable (L:ℕ)(cutN:Paper.Lattice N)
local notation "rs" r=>baseRead r++actualExplicitInputOwnerSiteReadsJan02 key OP CP own d r
local notation "D" r=>actualOldOrdinaryDecorateOwnerRead432 (B r) (rs r) (raw r (rs r)) (coarse r (rs r))

theorem actualExplicitSelectedSendSameGraphJan02(i j:Fin n)(r s:Owner)
    (hi:own (key i)=some r)(hj:own (key j)=some s)
    (p:CP.Path (key i) (key j))(hs:d i=.inr (.inl ⟨j,p⟩)):
    (actualOrdinaryProjectedComponents (fun r=>D r) L).Reachable r s:=by
  apply actualOldOrdinaryOwnerSharedFineSiteJoin432 B rs (fun r=>raw r (rs r))
    (fun r=>coarse r (rs r)) L r s (actualExplicitInputPhysicalSiteJan02 (key j))
  · exact List.mem_append_right _ (actualExplicitSendOwnerTargetMemJan02 key OP CP own d i j r hi p hs)
  · exact List.mem_append_right _ (actualExplicitInputOwnerSiteMemJan02 key OP CP own d j s hj)

/-- The adapter graph in the actual original branch mask is
the same physical graph, not a second finer graph. -/
theorem actualExplicitSelectedSendSameProjectedGraphJan02(i j:Fin n)(r s:Owner)
    (hi:own (key i)=some r)(hj:own (key j)=some s)
    (p:CP.Path (key i) (key j))(hs:d i=.inr (.inl ⟨j,p⟩)):
    (actualProjectedDecoratedComponents N M L cutN
      (fun r=>actualOldOrdinaryProjectedGraphAdapter432 cutN (D r))).Reachable r s:=by
  have hh:=actualOldOrdinaryProjectedGraphAdapter_graph432 (N:=N)(M:=M) L cutN (fun r=>D r)
  rw [hh]
  exact actualExplicitSelectedSendSameGraphJan02 key OP CP own d B baseRead raw coarse L i j r s hi hj p hs

end Step17Source.Occupied.Marked
