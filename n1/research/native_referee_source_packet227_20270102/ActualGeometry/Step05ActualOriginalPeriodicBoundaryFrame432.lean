import Step05ActualOriginalPeriodicCellComplexBinding432
import Step05ActualOriginalBoundaryRatioFit432
import ActualOldNativeOriginalBoundaryUniformFill432
/-! Actual periodic integer vertices and exact repaired boundary
frame receiver. The fitting witness is evaluated at true vertex
owners, not arbitrary corner assignment. Already adjusted lower
strata agree on their actual owned vertices. This source does not
yet construct the adjusted frames (finite mesh fills supply that
induction). -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairReferenceCell851
  ActualRepairInstructionOrbit851 ActualGeneratedSeedGeometry851
  ActualReplicaParent851 ActualRepairReferenceSchedule851
  ActualFiniteSU2OverlapU01 ActualRepairCompactAngle851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

def actualPhysicalVertexPoint432(x:ActualFiniteSU2OverlapU01.Site n):QPoint432:=
  fun j=>(actualSiteLift432 (toNativeSite x) j:ℚ)

theorem actualPeriodicOwnedEdgeVertices432 {H:ℕ}(P:PeriodicRect432 n H)
    (e:ActualFiniteSU2OverlapU01.Link n)
    (he:periodicRectContains432 P (actualStoredLinkMid432 e)):
    periodicRectContains432 P (actualPhysicalVertexPoint432 e.1)∧
      periodicRectContains432 P (actualPhysicalVertexPoint432
        (ActualFiniteSU2OverlapU01.advance e.1 e.2)):=by
  obtain ⟨t,ht⟩:=he
  change contains _ (actualLiftedLinkMid432
    (actualSiteLift432 (toNativeSite e.1)) e.2) at ht
  obtain ⟨hx,hy⟩:=actualLiftedLinkWhole432 _ _ _ ht
  refine ⟨⟨t,hx⟩,?_⟩
  obtain ⟨k,hk⟩:=actualAdvanceLiftPeriod432 e.1 e.2
  have hy':periodicRectContains432 P
      (fun j=>((actualSiteLift432 (toNativeSite e.1) j+
        actualAxisUnit432 e.2 j:ℤ):ℚ)):=⟨t,hy⟩
  have hs:=periodicContainsShift432 P _ k hy'
  have hEq:actualPhysicalVertexPoint432 (ActualFiniteSU2OverlapU01.advance e.1 e.2)=
      periodicPointShift432 n
      (fun j=>((actualSiteLift432 (toNativeSite e.1) j+
        actualAxisUnit432 e.2 j:ℤ):ℚ)) k:=by
    unfold actualPhysicalVertexPoint432 periodicPointShift432
    rw [hk];funext j;norm_num [Pi.add_apply,Int.cast_add]
  rw [hEq];exact hs

variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "Cell" => ActualPeriodicCell432 r a originalCubes

def actualVertexOwner432(G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (x:ActualFiniteSU2OverlapU01.Site n):Cell:=
  actualCellOfPoint432 r a originalCubes G (actualPhysicalVertexPoint432 x)

theorem actualVertexOwnerContained432(G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (c:Cell)(x:ActualFiniteSU2OverlapU01.Site n)
    (hx:periodicRectContains432 c.val (actualPhysicalVertexPoint432 x)):
    (∀y,periodicRectContains432 (actualVertexOwner432 r a originalCubes G x).val y → 
      periodicRectContains432 c.val y)∧
    (actualVertexOwner432 r a originalCubes G x≠c → 
      actualPeriodicDimensionRank432 r a originalCubes
        (actualVertexOwner432 r a originalCubes G x)<
      actualPeriodicDimensionRank432 r a originalCubes c):=
  G.lower c _ _ hx (actualCellOfPointInterior432 r a originalCubes G _)

def actualOwnerAssembledFrame432(G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (adjusted:Cell → ActualFiniteSU2OverlapU01.Site n → SU2):
    ActualFiniteSU2OverlapU01.Site n → SU2:=
  fun x=>adjusted (actualVertexOwner432 r a originalCubes G x) x

/-- Exact original boundaryFit from lower actual cells and compatibility
at their own true vertex owners. Each boundary edge has its lower
midpoint owner d; both endpoint vertex owners are either d or strictly
lower and containment is the same actual whole-period receipt. -/
theorem actualAssembledPhysicalBoundaryFit432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (V:ActualFiniteSU2OverlapU01.Config n)(c:Cell)(K:ℝ)
    (adjusted:Cell → ActualFiniteSU2OverlapU01.Site n → SU2)
    (hFit:∀d:Cell,actualPeriodicDimensionRank432 r a originalCubes d<
        actualPeriodicDimensionRank432 r a originalCubes c → 
          fit (actualPeriodicCellComplex432 r a originalCubes G) V d (adjusted d) K)
    (hCompatible:∀d:Cell,actualPeriodicDimensionRank432 r a originalCubes d<
        actualPeriodicDimensionRank432 r a originalCubes c → ∀x,
        periodicRectContains432 d.val (actualPhysicalVertexPoint432 x) → 
        adjusted d x=adjusted (actualVertexOwner432 r a originalCubes G x) x):
    boundaryFit (actualPeriodicCellComplex432 r a originalCubes G) V c
      (actualOwnerAssembledFrame432 r a originalCubes G adjusted) K:=by
  classical
  intro e he hb
  let C:=actualPeriodicCellComplex432 r a originalCubes G
  let d:=C.owns e
  have hd:actualPeriodicDimensionRank432 r a originalCubes d<
      actualPeriodicDimensionRank432 r a originalCubes c:=
    actualPeriodicDimensionRankLower432 r a originalCubes G c e he hb
  have heD:e∈C.closure d:=C.ownedMem e
  have hMid:periodicRectContains432 d.val (actualStoredLinkMid432 e):=
    (Finset.mem_filter.mp heD).2
  obtain ⟨hx,hy⟩:=actualPeriodicOwnedEdgeVertices432 d.val e hMid
  have h1:=hCompatible d hd e.1 hx
  have h2:=hCompatible d hd (ActualFiniteSU2OverlapU01.advance e.1 e.2) hy
  have hf:=hFit d hd e heD
  unfold actualOwnerAssembledFrame432
  rw [←h1,←h2]
  exact hf

#print axioms actualPeriodicOwnedEdgeVertices432
#print axioms actualAssembledPhysicalBoundaryFit432
end
end XuGap.ActualRepairRectCuts432
