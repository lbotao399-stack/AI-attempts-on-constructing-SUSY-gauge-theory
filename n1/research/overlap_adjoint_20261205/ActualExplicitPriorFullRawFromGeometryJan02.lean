import ActualExplicitDecodedWholeSitePacketJan02
import B7ActualOldRHSXiPhysicalReadAttachment432
import B7ActualOldWholeSiteCompleteGuardFullRaw432
import ActualOldEmittedPriorRoleBank432
import ActualCorrectedOwnerOrbitReadJan02

/-! Actual raw U argument register is built before remoteness and
owner eligibility. The original prior emitter/indicator and each
selected geometric leg's own U path reads are retained. This does
not include unrelated covariance-only windows or seed test geometry.
Source-only pending native dependency replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualPathMatrixWickRead851 XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Owner Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [Fintype (Slot N.val)][Fintype (Slot M.val)]
variable {n:ℕ}(key:Fin n↪ActualSlots (Slot N.val))
variable (OP:PathMatrix (ActualSlots (Slot N.val)) (SignedSlot (Slot M.val)))
variable (CP:PathMatrix (ActualSlots (Slot N.val)) (ActualSlots (Slot N.val)))
variable (o:ActualPathReadRegistry432 OP Read)(p:ActualPathReadRegistry432 CP Read)
variable (d:ActualPhysicalAssignment key OP CP)

-- Geometry packet used only for its literal slot/owner/deco/argument
-- fields and valid resolution. Eligibility and other are assigned later.
variable (P:ActualExplicitWholeSiteAdmissionPacketJan02 (Owner:=Owner) key OP CP o p d)
local instance : Fintype P.Leg:=P.finiteLeg
local instance : DecidableEq P.Leg:=P.decLeg

/-- Changing the final original eligibility and other guard does not
change any geometric input/output read or source identity. Reuse the
same numbered coordinate resolution. This permits a proof-free initial
geometry with eligible=True, then actual guards from the full U list. -/
def actualExplicitRebindGeometryEligibilityJan02 (eligible:Owner→Prop)(other:Prop):
    ActualExplicitWholeSiteAdmissionPacketJan02 (Owner:=Owner) key OP CP o p d where
  Leg:=P.Leg
  finiteLeg:=P.finiteLeg
  decLeg:=P.decLeg
  OGeom:=P.OGeom
  PGeom:=P.PGeom
  tensor:={P.tensor with actualEligible:=eligible}
  resolution:={
    leg:=P.resolution.leg
    own:=P.resolution.own
    openGeom:=P.resolution.openGeom
    pairGeom:=P.resolution.pairGeom
    slot_eq:=P.resolution.slot_eq
    owner_eq:=P.resolution.owner_eq
    decoration_eq:=P.resolution.decoration_eq
    completeOwnRead:=P.resolution.completeOwnRead}
  other:=other

/-- Full selected ORIGINAL tensor whole-site reads before the
eligibility decision. Distinguish owner guard from ordered local
leg path records (the latter's owner is fixed geometrically). -/
def actualExplicitGeometryOnlyOwnerArgumentReadsJan02 (k:Owner):List Read:=
  P.tensor.guardReads k++
    ((List.finRange n).filter (fun i=>P.tensor.owner (P.resolution.leg i)=k)).flatMap
      (fun i=>P.tensor.ownReads (P.resolution.leg i))

/-- The complete COLOR-ORBIT dependency roster (sets only).
Retain literal geometry and original ownership, forgetting only
the color index when joining the true physical-type fibers.
This is an additional structural read list, never an ordered
numeric path product. Guard reads remain attached to their own
original owner; the numerical leg record is unchanged. -/
def actualExplicitGeometryOrbitArgumentReadsJan02(k:Owner):Finset Read:=by
  classical
  exact (P.tensor.guardReads k).toFinset∪
    actualColorOrbitOwnerReadSetJan02 key
      (fun s=>if h:s∈Set.range key then
        some (P.tensor.owner (P.resolution.leg (Classical.choose h))) else none)
      (fun i=>P.tensor.ownReads (P.resolution.leg i)) k

theorem actualExplicitGeometryOwnerOrbitContainsJan02(k:Owner)(v:Read)
    (hv:v∈actualExplicitGeometryOnlyOwnerArgumentReadsJan02 key OP CP o p d P k):
    v∈actualExplicitGeometryOrbitArgumentReadsJan02 key OP CP o p d P k:=by
  classical
  unfold actualExplicitGeometryOnlyOwnerArgumentReadsJan02 at hv
  unfold actualExplicitGeometryOrbitArgumentReadsJan02
  rcases List.mem_append.mp hv with h|h
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h)
  · obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp h
    have ho: P.tensor.owner (P.resolution.leg i)=k:=
      (List.mem_filter.mp hi).2
    let own := fun s=>if h:s∈Set.range key then
        some (P.tensor.owner (P.resolution.leg (Classical.choose h))) else none
    have hi':own (key i)=some k:=by
      have hx:key i∈Set.range key:=⟨i,rfl⟩
      have hh:Classical.choose hx=i:=key.injective (Classical.choose_spec hx)
      simp [own,hx,hh,ho]
    exact Finset.mem_union_right _
      (actualColorOrbitOwnerReadContainsJan02 key own _ i k hi' v hv)

theorem actualExplicitGeometryRebindReadsJan02(k:Owner)(eligible:Owner→Prop)(other:Prop):
    actualExplicitGeometryOnlyOwnerArgumentReadsJan02 key OP CP o p d
      (actualExplicitRebindGeometryEligibilityJan02 key OP CP o p d P eligible other) k=
      actualExplicitGeometryOnlyOwnerArgumentReadsJan02 key OP CP o p d P k:=rfl

end

section OriginalReboundAdmission
variable {N M:ℕ+}{G E Seed K Optional Read:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [Fintype (Slot N.val)][Fintype (Slot M.val)]
variable (D SLog:PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Key"=>ActualSelectedGasKey (actualOccupiedSelectedBank mult Bset Kset O)
variable (keys:List Key)
variable {n:ℕ}(key:Fin n↪ActualSlots (Slot N.val))
variable (OP:PathMatrix (ActualSlots (Slot N.val)) (SignedSlot (Slot M.val)))
variable (CP:PathMatrix (ActualSlots (Slot N.val)) (ActualSlots (Slot N.val)))
variable (o:ActualPathReadRegistry432 OP Read)(p:ActualPathReadRegistry432 CP Read)
variable (d:ActualPhysicalAssignment key OP CP)
variable (P:ActualExplicitWholeSiteAdmissionPacketJan02 (Owner:=Key) key OP CP o p d)
local instance : Fintype P.Leg:=P.finiteLeg
local instance : DecidableEq P.Leg:=P.decLeg

/-- Exact old physical admission after eligibility rebind.
The list of actual coordinate owners is sufficient because
the original tensor leg resolution is a bijection; every
zero-leg E/K is tested by the separate immutable prior roster.
No complete source legality is inferred from a nonzero term. -/
theorem actualExplicitReboundAdmissionIffJan02(eligible:Key→Prop)(other:Prop):
    actualExplicitWholeSiteAdmissionJan02 key OP CP o p d D SLog mult Bset Kset O keys
      (actualExplicitRebindGeometryEligibilityJan02 key OP CP o p d P eligible other)↔
      P.tensor.jointMatching ∧
      (∀i:Fin n,eligible (P.tensor.owner (P.resolution.leg i))) ∧
      (∀k∈actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O keys,eligible k) ∧ other:=by
  unfold actualExplicitWholeSiteAdmissionJan02 actualOldFixedWholeSiteBranchAdmitted432
    actualOldPregraphWholeSiteAllPriorOwners432 ActualOldWholeSiteAllPriorOwners432.admitted
    ActualOldWholeSiteTensorRecord432.admitted
  change ((P.tensor.jointMatching∧(∀i:P.Leg,eligible (P.tensor.owner i)))∧
      (∀k∈actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O keys,eligible k))∧other↔_
  constructor
  · intro h
    exact ⟨h.1.1.1,fun i=>h.1.1.2 (P.resolution.leg i),h.1.2,h.2⟩
  · rintro ⟨hj,hl,hp,ho⟩
    refine ⟨⟨⟨hj,?_⟩,hp⟩,ho⟩
    intro i
    simpa using hl (P.resolution.leg.symm i)

end OriginalReboundAdmission

section ActualRaw
variable {N M:ℕ+}{Owner:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (forest:ActualAuxiliaryForestPaths N.val)
-- literal original prior coefficient read, all actual geometric
-- owner U/column/incoming paths and original direct indicator U inputs
variable (priorReads geometryReads:Owner→List Read)
variable (priorFineSupport:Owner→Finset (Site N.val))
variable (intrinsicRaw:Owner→Finset (Link N.val))

/-- Direct actual physical U argument decoder (before any rare
profile/primary remote decision). All true U arguments of original
inherited factor, its fine indicator and selected geometric Wick
stencils are included. Physical raw/column/incoming source roles
are decoded by actual original repair/tree closure, with no
additional test-only seed/window dependencies. -/
def actualExplicitPriorOwnerFullRawJan02(k:Owner):Finset (Link N.val):=
  actualOldRHSCompleteFineRawRead432 RF forest
    (priorReads k++geometryReads k)
    (intrinsicRaw k∪actualOldOccupiedIncomingGoodReads432 (priorFineSupport k))

theorem actualExplicitPriorOwnerFullRawIntrinsicJan02(k:Owner)(e:Link N.val)
    (h:e∈intrinsicRaw k∪actualOldOccupiedIncomingGoodReads432 (priorFineSupport k)):
    e∈actualExplicitPriorOwnerFullRawJan02 RF forest priorReads geometryReads
      priorFineSupport intrinsicRaw k:=by
  -- actual complete raw union's raw contribution is literal
  unfold actualExplicitPriorOwnerFullRawJan02 actualOldRHSCompleteFineRawRead432
    ActualOldPhysicalRead432.fullRawSet actualOldCompleteRawReadUnion432
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))

end ActualRaw
end Step17Source.Occupied.Marked
