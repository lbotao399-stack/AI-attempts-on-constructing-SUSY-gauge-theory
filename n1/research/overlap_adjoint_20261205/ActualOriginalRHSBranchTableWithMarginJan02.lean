import ActualOriginalRHSTagMarginJan02
import ActualOldProvenanceRegisteredBranchFromReads432
import ActualOldComparisonOwnedOriginalRoster432
import B7ActualOldOptionalCurrentPhysicalReadDispatcher432
import B7ActualOldRHSXiPhysicalReadAttachment432
import ActualOldSelectedComponentPostReadRegistry432
import ActualExplicitGlobalSlotIncidenceJan02

/-! Same actual original branch table, with true finite original ξ determination and instruction law margin inserted on every actual complete per-key read list before component graph. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.OriginalRHSTagMarginJan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I RR E K Optional Seed Mark Region Chart:Type}
 [Fintype I][DecidableEq I][Fintype RR][Fintype E][DecidableEq E]
 [Fintype Seed][DecidableEq K][DecidableEq Optional]
 [Fintype Mark][LinearOrder Mark][DecidableEq Region]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "NS"=>Slot M.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
local notation "Bs"=>Finset (SignedSlot (Slot N.val))
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder NS][LinearOrder (SignedSlot NS)][DecidableEq NS]

variable (D SLog:ActualHeldPathFamily Chart NS NS)
local notation "DP"=>D.shape
local notation "SP"=>SLog.shape
local instance : Fintype (ActualPostGraphKey DP):=by
  letI:∀i j:NS,Fintype (DP.Path i j):=DP.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SP):=by
  letI:∀i:NS,Fintype (SP.Path i i):=fun i=>SP.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey DP):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SP):=Classical.decEq _
variable (mult:ActualStageExponentKey DP SP E→ℕ)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
local notation "Bset"=>actualOldGlobalFullOwnerRoster432 sites r
variable (Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (read0:Key→ActualOrdinaryDecoratedRead N.val M.val)
local notation "read"=>actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Kset O cutN read0
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (selected:ActualOldOrderedComponentKeys432 DP SP mult Bset Kset O N M L cutN read c)
local notation "Roles"=>actualOldComponentInheritedRoles432 DP SP mult Bset Kset O N M L cutN read c selected
local notation "Role"=>ActualOldComponentInheritedRole432 DP SP mult
variable (W0:ActualOldResolvedWick432 N M Read)
variable (z0:Chart)
variable (regions:List (Region×List(ActualOldPricedNumberedWord432 (Slot N.val) Read Chart)))
local notation "Lw"=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0 (regions.map Prod.snd)
variable (regionKey:Region→Key)
variable (hRegion:∀r:Region,regionKey r∈selected.keys)

local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val I
variable (mandatoryPacket:Owner→Packet)(optionalPacket:Optional→Packet)(priorPacket:Key→Packet)
variable (priorSupport:Key→Finset (NativeSite M.val))
variable (w:Windows I (Link N.val×Fin 3))
/-- Globally registered actual current gauge key packet from the
existing original selected ticket dispatch and whole owner
product. For other physical keys use their original role
source, not a fabricated numerical gauge particle. --/
def actualCorrectedRHSProvenanceCurrentPacketRemotePacketJan02(k:Key):Packet:=
  actualOldCurrentReadPacketUnion432 (priorPacket k) (match k.val with
    | .inl o=>mandatoryPacket o
    | .inr (.inr (.inl q))=>optionalPacket q
    | _=>{})

variable (rD:ActualPathReadRegistry432 DP Read)(rS:ActualPathReadRegistry432 SP Read)
variable (globalReads:Key→List Read)(globalRaw:Key→Finset (Link N.val))
variable (globalCoarse:Key→Finset (Link M.val))
variable (priorRead:Role→Finset Mark→Bs→List Read)
variable (comparisonRead:Fin Lw.count→Region→List Read)

/-- The actual per-key prior read of this numbered occurrence,
external subset and canonical basis. Other component metadata
remains in true global original source. ComparisonRegionRead
must retain full local chosen numbered word path, including
deleted letters and original tests, not simply surviving C. -/
def actualCorrectedRHSSelectedPriorKeyReadsRemotePacketJan02
    (cs:List (Finset Mark×Finset Mark))(hcs:cs.length=Roles.length)
    (bs:List(Bs×Bs))(hbs:bs.length=Roles.length)(k:Key):List Read:=
  ((List.finRange Roles.length).map fun i=>
    if actualOldComponentInheritedRole432 DP SP mult Bset Kset O k=some (Roles.get i)
    then priorRead (Roles.get i)
      (cs.get ⟨i.val,hcs.symm ▸ i.isLt⟩).1 (bs.get ⟨i.val,hbs.symm ▸ i.isLt⟩).1
    else []).flatten

/-- Original Regions: every raw comparison letter remains at its
actual region owner BEFORE whole CAR. Even if its sign partner
deletes it, the physical site joins both relevant regions.
This token is an actual raw-coordinate support read, not an
extra numerical gauge evaluation or a new CAR slot. -/
def actualCorrectedRHSSelectedBranchBaseReadsRemotePacketJan02
    (cs:List (Finset Mark×Finset Mark))(hcs:cs.length=Roles.length)
    (j:Fin Lw.count)(bs:List(Bs×Bs))(hbs:bs.length=Roles.length)(k:Key):List Read:=
  let P:=actualCorrectedRHSProvenanceCurrentPacketRemotePacketJan02 DP SP mult sites r Kset O mandatoryPacket optionalPacket priorPacket k
  globalReads k++
  (P.raw.toList.map ActualOldPhysicalRead432.raw)++
  actualOldSelectedPostRoleReads432 D SLog rD rS
    (actualOldSelectedPostRoleOfKey432 D SLog mult Bset Kset O k)++
  actualCorrectedRHSSelectedPriorKeyReadsRemotePacketJan02 D SLog mult sites r Kset O L cutN read0 c selected
    priorRead cs hcs bs hbs k++
  ((regions.map Prod.fst).filter fun a=>regionKey a=k).flatMap (comparisonRead j)++
  (((actualOldComparisonOwnedRosterAt432 z0 regions j).letters.filter
      (fun a=>regionKey a.1=k)).map
      (fun a=>ActualOldPhysicalRead432.fineSite
        (actualOldComparisonUnderlyingCoord432 a.2).1))

variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (forest:ActualAuxiliaryForestPaths N.val)
variable (xiF:Link N.val→Finset (NativeSite N.val))
variable (xiC:Link M.val→Finset (NativeSite M.val))
variable (cF cC:ℕ)

local notation "CPacket"=>actualCorrectedRHSProvenanceCurrentPacketRemotePacketJan02 DP SP mult sites r Kset O mandatoryPacket optionalPacket priorPacket
local notation "rr"=>fun k rs=>actualOldRHSCompleteFineRawRead432 RF forest rs (globalRaw k∪(CPacket k).raw)
local notation "cr"=>fun k rs=>actualOldRHSCompleteCoarseRawRead432 RC L rs (globalCoarse k∪(CPacket k).held)

/-- True base current gauge packet and actual exact RHS repair
reads are attached to complete d-dependent read list BEFORE
the original graph. Includes mandatory 500r full-owner hull
using precisely original owner's physical key. The same hull
may be unioned again by the consumer; set union is idempotent. -/
def actualCorrectedRHSBranchDecoratedBaseRemotePacketJan02(k:Key)(rs:List Read):
    ActualOrdinaryDecoratedRead N.val M.val:=
  let P:=CPacket k
  let B:=read0 k
  let D:ActualOrdinaryDecoratedRead N.val M.val:=
    {B with
      base:=B.base∪actualOldPhysicalLinkEndpoints432 P.raw,
      windowReads:=B.windowReads∪P.columns.image (fun a=>a.1.1)∪
        ((actualOldComponentCoordinates432 w (rr k rs) P.z).biUnion w.patch).image (fun a=>a.1.1),
      outputSupport:=B.outputSupport∪priorSupport k∪
        ((actualOldPhysicalLinkEndpoints432 P.held∪P.siteTags∪
          actualOldPhysicalLinkEndpoints432 P.bondTags).image toNativeSite)}
  let H:=actualRHSDecorateOwnerWithMargin RF RC forest L rs (globalRaw k∪P.raw)
    (globalCoarse k∪P.held) xiF xiC cF cC D
  match k.val with
  | .inl o=>{H with outputSupport:=H.outputSupport∪actualOldGlobalFullOwnerHull432 sites r o}
  | _=>H

local notation "Table"=>ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) DP SP mult Bset Kset O

/-- Exact original whole-site tensor term, label and geometric
admissibility source. This is not implied by canonical basis
bs alone: true unaggregated original tensor/leg provenance is
required or a genuine invariance receipt. No numerical
coefficient equality supplies it. -/
variable (admitted:Finset Mark→List(Finset Mark×Finset Mark)→Fin Lw.count→
  ∀A C:Bs,ActualOldLaterInheritedWickAssignment432 W0 A C→List(Bs×Bs)→Prop)

def actualCorrectedRHSConcreteProvenanceBranchTableRemotePacketJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs)):Table:=by
  classical
  let word:=actualOldComparisonOwnedRosterAt432 z0 regions j
  by_cases hvalid:actualOldValidBasisProvenance432 A bs∧bs.length=Roles.length∧
      cs.length=Roles.length∧C⊆word.value.raw.toFinset
  · let own:=actualOldPregraphPhysicalSlotGasKey432 DP SP mult Bset Kset O selected.keys
      regionKey A C bs hvalid.1 hvalid.2.1 word hvalid.2.2.2
    let rb0:=actualCorrectedRHSSelectedBranchBaseReadsRemotePacketJan02 D SLog rD rS mult sites r Kset O L cutN read0 c selected
      z0 regions regionKey globalReads priorRead comparisonRead mandatoryPacket optionalPacket priorPacket
      cs hvalid.2.2.1 j bs hvalid.2.1
    let rb:=fun k=>rb0 k++actualExplicitInputOwnerSiteReadsJan02
      (actualOldLaterInheritedThreeListKey432 A C)
      (actualOldResolvedOpen432 N M W0).bank
      (actualOldResolvedPair432 N M W0).bank own d k
    let base:=fun k=>actualCorrectedRHSBranchDecoratedBaseRemotePacketJan02 D SLog mult sites r Kset O L cutN read0
      mandatoryPacket optionalPacket priorPacket priorSupport w globalRaw globalCoarse RF RC forest xiF xiC cF cC k
      (actualOldProvenanceKeyCompleteRead432 W0 A C d own rb k)
    exact actualOldProvenanceRegisteredBranchFromReads432 DP SP mult W0 Bset Kset O A C d
      own base rb rr cr selected.keys
      (admitted I0 cs j A C d bs∧actualOldProvenancePhysicalMatch432 W0 A C d)
  · exact {decorated:=read0,completeRead:=[],admissible:=False}

end
end Step17Source.Occupied.Marked
