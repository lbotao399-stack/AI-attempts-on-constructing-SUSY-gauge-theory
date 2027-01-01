import B7ActualOldRHSXiDecodedInstruction432
import B7ActualOldRHSXiLocalAuxQueries432
import ActualOldPhysicalReadToken432
import ActualOldOrdinaryPerOwnerDecoratedGraphReads432

/-! Original direct RHS repair physical read attachment on the
same selected provenance vertex. Use its actual decoded full
cell geometry, and only true repair token closure, separate
from raw U/V guard rows and actual tree routes. Physical
auxiliary query windows are the original registered ξ
determination windows, not marked-priority owner scans.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairedRouteReadSupport851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable (RF:ActualOldRHSRepairInstruction432 (n:=n))
variable (RC:ActualOldRHSRepairInstruction432 (n:=m))
variable (F:ActualAuxiliaryForestPaths n)(L:ℕ)
variable (rs:List (ActualOldPhysicalRead432 n m))
variable (guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))

def actualOldRHSCompleteFineRawRead432:Finset (Link n):=
  ActualOldPhysicalRead432.fullRawSet rs F (actualExtendedRepairCellComplex432 RF.cells) guardRaw

def actualOldRHSCompleteCoarseRawRead432:Finset (Link m):=
  ActualOldPhysicalRead432.fullCoarseSet rs L (actualExtendedRepairCellComplex432 RC.cells) guardCoarse

/-- Exact requested reference link rosters; raw column X only
requests coarse repair on true centered crossing, while
incoming P1 requests the actual fine reference. -/
def actualOldRHSNeededFineRepairLinks432:Finset (Link n):=
  ActualOldPhysicalRead432.incomingSet rs

def actualOldRHSNeededCoarseRepairLinks432:Finset (Link m):=
  ActualOldPhysicalRead432.coarseSet rs ∪
    ((ActualOldPhysicalRead432.columnSet rs).filter fun e=>crosses L e.1 e.2).image
      (fun e=>(physicalParent L e.1,e.2))

def actualOldRHSFineRepairRawClosure432:Finset (Link n):=
  (actualOldRHSNeededFineRepairLinks432 rs).biUnion fun e=>RF.cells.closure (RF.cells.owns e)
def actualOldRHSCoarseRepairRawClosure432:Finset (Link m):=
  (actualOldRHSNeededCoarseRepairLinks432 L rs).biUnion fun e=>RC.cells.closure (RC.cells.owns e)

def actualOldRHSFineFrameRead432:Finset (Site n):=
  actualOldPhysicalLinkEndpoints432 (actualOldRHSFineRepairRawClosure432 RF rs)
def actualOldRHSCoarseFrameRead432:Finset (Site m):=
  actualOldPhysicalLinkEndpoints432 (actualOldRHSCoarseRepairRawClosure432 RC L rs)

/-- Actual original ξ determination windows already chosen
for each requested repair link. The proved containing-radius
bound is not substituted for original graph membership;
queries are the complete actually registered possible centers.
Read the entire actual finite raw color/mark record there. -/
variable (xiF:Link n→Finset (XuGap.ActualNativeFaceSelectorBall851.Site n))
variable (xiC:Link m→Finset (XuGap.ActualNativeFaceSelectorBall851.Site m))
def actualOldRHSFineXiCenters432:Finset (XuGap.ActualNativeFaceSelectorBall851.Site n):=
  (actualOldRHSNeededFineRepairLinks432 rs).biUnion xiF
def actualOldRHSCoarseXiCenters432:Finset (XuGap.ActualNativeFaceSelectorBall851.Site m):=
  (actualOldRHSNeededCoarseRepairLinks432 L rs).biUnion xiC

variable (rF rC:ℕ)
def actualOldRHSFineXiColorQueries432:=
  actualOldRHSColorCompleteQueries432 rF (actualOldRHSFineXiCenters432 rs xiF)
def actualOldRHSCoarseXiColorQueries432:=
  actualOldRHSColorCompleteQueries432 rC (actualOldRHSCoarseXiCenters432 L rs xiC)
def actualOldRHSFineXiMarkQueries432:=
  actualOldRHSMarkCompleteQueries432 rF (actualOldRHSFineXiCenters432 rs xiF)
def actualOldRHSCoarseXiMarkQueries432:=
  actualOldRHSMarkCompleteQueries432 rC (actualOldRHSCoarseXiCenters432 L rs xiC)

/-- Actual single per-owner physical decorated source.
Keep selected current negative/base/priority/outer tests from
B. Attach exact raw and held links from true RHS physical
repair and actual ξ centers and sampled Haar frame endpoints
BEFORE the original graph (not the final output flag halo).
Original measured/window/rare explicit Z remain separately
registered and are not manufactured by this attachment.
The actual original full color/mark dependence margin is kept
in B.tagLawReads and B.outputSupport; adding these literal
center/frame tokens does not prove disjoint-window law by
center disjointness alone. -/
def actualOldRHSDecorateOwnerRead432(B:ActualOrdinaryDecoratedRead n m):
    ActualOrdinaryDecoratedRead n m:=
  let D:=actualOldOrdinaryDecorateOwnerRead432 B rs
    (actualOldRHSCompleteFineRawRead432 RF F rs guardRaw)
    (actualOldRHSCompleteCoarseRawRead432 RC L rs guardCoarse)
  {D with
    repairReads:=D.repairReads∪actualOldRHSFineFrameRead432 RF rs,
    tagLawReads:=D.tagLawReads∪(actualOldRHSFineXiCenters432 rs xiF).image (fromNativeSite (m:=n)),
    outputSupport:=D.outputSupport∪actualOldRHSCoarseXiCenters432 L rs xiC∪
      (actualOldRHSCoarseFrameRead432 RC L rs).image toNativeSite}

end
end Step17Source.Occupied.Marked
