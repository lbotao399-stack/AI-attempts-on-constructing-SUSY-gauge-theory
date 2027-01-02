import ActualOriginalFixedRHSReadJan02
import ActualOriginalRHSTagMarginJan02
import ActualOldProvenanceRegisteredBranchFromReads432
import ActualOldComparisonOwnedOriginalRoster432
import B7ActualOldOptionalCurrentPhysicalReadDispatcher432
import B7ActualOldRHSXiPhysicalReadAttachment432
import ActualOldSelectedComponentPostReadRegistry432
import ActualExplicitGlobalSlotIncidenceJan02

/-! Complete original GLOBAL pregraph branch record before
any target component or Used is selected. Clone the actual corrected
per-key RHS/owner/read/physical matching source, replacing
component-conditioned roles by the true full original ordered key
roster. Actual prior, mandatory and optional packets for EVERY
key are structural inputs from that same global source; no
empty fallback for unselected old roles. Numeric fit/price not
part of this source. Native replay pending. -/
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
variable (keys:List Key)(hKeys:keys.Nodup)(hAll:∀k:Key,k∈keys)
local notation "Roles"=>keys.filterMap (actualOldComponentInheritedRole432 DP SP mult Bset Kset O)
local notation "Role"=>ActualOldComponentInheritedRole432 DP SP mult
variable (W0:ActualOldResolvedWick432 N M Read)
variable (z0:Chart)
variable (regions:List (Region×List(ActualOldPricedNumberedWord432 (Slot N.val) Read Chart)))
local notation "Lw"=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0 (regions.map Prod.snd)
variable (regionKey:Region→Key)
variable (hRegion:∀r:Region,regionKey r∈keys)

local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val I
variable (mandatoryPacket:Owner→Packet)(optionalPacket:Optional→Packet)(priorPacket:Key→Packet)
variable (priorSupport:Key→Finset (NativeSite M.val))
variable (w:Windows I (Link N.val×Fin 3))
/-- Globally registered actual current gauge key packet from the
existing original selected ticket dispatch and whole owner
product. For other physical keys use their original role
source, not a fabricated numerical gauge particle. --/
def actualExplicitGlobalCurrentPacketJan02(k:Key):Packet:=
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
def actualExplicitGlobalPriorKeyReadsJan02
    (cs:List (Finset Mark×Finset Mark))(hcs:cs.length=Roles.length)
    (bs:List(Bs×Bs))(hbs:bs.length=Roles.length)(k:Key):List Read:=
  ((List.finRange Roles.length).map fun i=>
    if actualOldComponentInheritedRole432 DP SP mult Bset Kset O k=some (Roles.get i)
    then priorRead (Roles.get i)
      (cs.get ⟨i.val,hcs.symm ▸ i.isLt⟩).1 (bs.get ⟨i.val,hbs.symm ▸ i.isLt⟩).1
    else []).flatten

/-- Original Regions: every raw comparison letter remains at its
actual region owner BEFORE whole CAR. Even if its sign partner
deletes it, the physical site joins both relevant regions. -/
def actualExplicitGlobalComparisonRawReadsJan02(j:Fin Lw.count)(k:Key):List Read:=
  (((actualOldComparisonOwnedRosterAt432 z0 regions j).letters.filter
      (fun a=>regionKey a.1=k)).map
      (fun a=>ActualOldPhysicalRead432.fineSite
        (actualOldComparisonUnderlyingCoord432 a.2).1))

/-- Actual raw-coordinate support read, not an extra
numerical gauge evaluation or a new CAR slot. -/
def actualExplicitGlobalBranchBaseReadsJan02
    (cs:List (Finset Mark×Finset Mark))(hcs:cs.length=Roles.length)
    (j:Fin Lw.count)(bs:List(Bs×Bs))(hbs:bs.length=Roles.length)(k:Key):List Read:=
  let P:=actualExplicitGlobalCurrentPacketJan02 DP SP mult sites r Kset O mandatoryPacket optionalPacket priorPacket k
  globalReads k++
  (P.raw.toList.map ActualOldPhysicalRead432.raw)++
  actualOldSelectedPostRoleReads432 D SLog rD rS
    (actualOldSelectedPostRoleOfKey432 D SLog mult Bset Kset O k)++
  actualExplicitGlobalPriorKeyReadsJan02 D SLog mult sites r Kset O keys
    priorRead cs hcs bs hbs k++
  ((regions.map Prod.fst).filter fun a=>regionKey a=k).flatMap (comparisonRead j)++
  actualExplicitGlobalComparisonRawReadsJan02 D SLog mult sites r Kset O z0 regions regionKey j k

variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (forest:ActualAuxiliaryForestPaths N.val)
variable (xiF:Link N.val→Finset (NativeSite N.val))
variable (xiC:Link M.val→Finset (NativeSite M.val))
variable (cF cC:ℕ)

local notation "CPacket"=>actualExplicitGlobalCurrentPacketJan02 DP SP mult sites r Kset O mandatoryPacket optionalPacket priorPacket
local notation "rr"=>fun k rs=>actualOldRHSCompleteFineRawRead432 RF forest rs (globalRaw k∪(CPacket k).raw)
local notation "cr"=>fun k rs=>actualOldRHSCompleteCoarseRawRead432 RC L rs (globalCoarse k∪(CPacket k).held)

/-- True base current gauge packet and actual exact RHS repair
reads are attached to complete d-dependent read list BEFORE
the original graph. Includes mandatory 500r full-owner hull
using precisely original owner's physical key. The same hull
may be unioned again by the consumer; set union is idempotent. -/
def actualExplicitGlobalBranchDecoratedBaseJan02(k:Key)(rs:List Read):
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

/-- The actual complete registered prior/query support is
preserved by every physical repair/read decorator and the
original mandatory owner halo addition. This is set support,
not a second numerical factor. -/
theorem actualExplicitGlobalPriorSupportInBaseJan02(k:Key)(rs:List Read):
    priorSupport k⊆(actualExplicitGlobalBranchDecoratedBaseJan02 D SLog mult sites r Kset O
      L cutN read0 mandatoryPacket optionalPacket priorPacket priorSupport w
      globalRaw globalCoarse RF RC forest xiF xiC cF cC k rs).outputSupport:=by
  classical
  intro x hx
  unfold actualExplicitGlobalBranchDecoratedBaseJan02 actualRHSDecorateOwnerWithMargin
    actualOldRHSDecorateOwnerRead432 actualOldOrdinaryDecorateOwnerRead432
  rcases h:k.val with o|⟨j|⟨p|v⟩⟩ <;> simp [h,hx]

/-- All genuine raw-held endpoints of the prior packet remain
within the actual registered output support. In particular
the direct region boundary Bad reads do not disappear for
an original comparison word of degree zero. -/
theorem actualExplicitGlobalPriorHeldInBaseJan02(k:Key)(rs:List Read):
    (actualOldPhysicalLinkEndpoints432 (priorPacket k).held).image toNativeSite⊆
      (actualExplicitGlobalBranchDecoratedBaseJan02 D SLog mult sites r Kset O
        L cutN read0 mandatoryPacket optionalPacket priorPacket priorSupport w
        globalRaw globalCoarse RF RC forest xiF xiC cF cC k rs).outputSupport:=by
  classical
  intro x hx
  obtain ⟨y,hy,hyx⟩:=Finset.mem_image.mp hx
  obtain ⟨e,he,hy0⟩:=Finset.mem_biUnion.mp hy
  have eh:e∈(CPacket k).held:=Finset.mem_union_left _ he
  have hh:y∈actualOldPhysicalLinkEndpoints432 (CPacket k).held:=
    Finset.mem_biUnion.mpr ⟨e,eh,hy0⟩
  unfold actualExplicitGlobalBranchDecoratedBaseJan02 actualRHSDecorateOwnerWithMargin
    actualOldRHSDecorateOwnerRead432 actualOldOrdinaryDecorateOwnerRead432
  have hx0:x∈((actualOldPhysicalLinkEndpoints432 (CPacket k).held∪
      (CPacket k).siteTags∪actualOldPhysicalLinkEndpoints432 (CPacket k).bondTags).image toNativeSite):=
    Finset.mem_image.mpr ⟨y,Finset.mem_union_left _ (Finset.mem_union_left _ hh),hyx⟩
  rcases h:k.val with o|⟨j|⟨p|v⟩⟩ <;> simp [h,hx0]

local notation "Table"=>ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) DP SP mult Bset Kset O

/-- Exact original whole-site tensor term, label and geometric
admissibility source. This is not implied by canonical basis
bs alone: true unaggregated original tensor/leg provenance is
required or a genuine invariance receipt. No numerical
coefficient equality supplies it. -/
variable (admitted:Finset Mark→List(Finset Mark×Finset Mark)→Fin Lw.count→
  ∀A C:Bs,ActualOldLaterInheritedWickAssignment432 W0 A C→List(Bs×Bs)→Prop)

/-- The complete global decorated table and literal per-key reads.
The list for any genuine recomputed component is obtained later by
filtering the original ordered keys, without recomputing decorators
or selecting numerical coefficients. -/
structure ActualExplicitGlobalBranchRecordJan02 where
  table:Table
  keyRead:Key→List Read
  keyRaw:Key→Finset (Link N.val)
  keyCoarse:Key→Finset (Link M.val)
  keyZ:Key→Finset I
  keyBase:Key→ActualOrdinaryDecoratedRead N.val M.val
  selectedIncidence:Key→List Read
  rawComparisonIncidence:Key→List Read
  complete:table.completeRead=keys.flatMap keyRead
  decoratedExact:table.admissible→∀k,table.decorated k=
    actualOldOrdinaryDecorateOwnerRead432 (keyBase k) (keyRead k) (keyRaw k) (keyCoarse k)
  selectedIncidenceRead:table.admissible→∀k v,v∈selectedIncidence k→v∈keyRead k
  rawComparisonIncidenceRead:table.admissible→∀k v,v∈rawComparisonIncidence k→v∈keyRead k
  ownerHullRead:table.admissible→∀k o,k.val=.inl o→
    actualOldGlobalFullOwnerHull432 sites r o⊆(table.decorated k).outputSupport

def actualExplicitCompleteGlobalBranchJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs)):
    ActualExplicitGlobalBranchRecordJan02 (I:=I) D SLog mult sites r Kset O keys:=by
  classical
  let word:=actualOldComparisonOwnedRosterAt432 z0 regions j
  by_cases hvalid:actualOldValidBasisProvenance432 A bs∧bs.length=Roles.length∧
      cs.length=Roles.length∧C⊆word.value.raw.toFinset
  · let own:=actualOldPregraphPhysicalSlotGasKey432 DP SP mult Bset Kset O keys
      regionKey A C bs hvalid.1 hvalid.2.1 word hvalid.2.2.2
    let rb0:=actualExplicitGlobalBranchBaseReadsJan02 D SLog rD rS mult sites r Kset O keys
      z0 regions regionKey globalReads priorRead comparisonRead mandatoryPacket optionalPacket priorPacket
      cs hvalid.2.2.1 j bs hvalid.2.1
    let inc:=actualExplicitInputOwnerSiteReadsJan02
      (actualOldLaterInheritedThreeListKey432 A C)
      (actualOldResolvedOpen432 N M W0).bank
      (actualOldResolvedPair432 N M W0).bank own d
    let rawInc:=actualExplicitGlobalComparisonRawReadsJan02 D SLog mult sites r Kset O z0 regions regionKey j
    let rb:=fun k=>rb0 k++inc k
    let base:=fun k=>actualExplicitGlobalBranchDecoratedBaseJan02 D SLog mult sites r Kset O L cutN read0
      mandatoryPacket optionalPacket priorPacket priorSupport w globalRaw globalCoarse RF RC forest xiF xiC cF cC k
      (actualOldProvenanceKeyCompleteRead432 W0 A C d own rb k)
    let keyRead:=actualOldProvenanceKeyCompleteRead432 W0 A C d own rb
    exact ⟨actualOldProvenanceRegisteredBranchFromReads432 DP SP mult W0 Bset Kset O A C d
      own base rb rr cr keys
      (admitted I0 cs j A C d bs∧actualOldProvenancePhysicalMatch432 W0 A C d),keyRead,
      (fun k=>rr k (keyRead k)),(fun k=>cr k (keyRead k)),(fun k=>(CPacket k).z),
      base,inc,rawInc,rfl,fun _ _=>rfl,?_,?_,?_⟩
    · intro _ k e he
      change e∈rb k++_
      exact List.mem_append_left _ (List.mem_append_right _ he)
    · intro _ k e he
      change e∈rb k++_
      apply List.mem_append_left
      apply List.mem_append_left
      unfold rb0 actualExplicitGlobalBranchBaseReadsJan02
      exact List.mem_append_right _ he
    · intro _ k own' hk
      change actualOldGlobalFullOwnerHull432 sites r own'⊆
        (actualOldOrdinaryDecorateOwnerRead432 (base k) (keyRead k)
          (rr k (keyRead k)) (cr k (keyRead k))).outputSupport
      have hb:actualOldGlobalFullOwnerHull432 sites r own'⊆(base k).outputSupport:=by
        unfold base actualExplicitGlobalBranchDecoratedBaseJan02
        rw [hk]
        exact Finset.subset_union_right
      exact hb.trans Finset.subset_union_left
  · exact ⟨{decorated:=read0,completeRead:=[],admissible:=False},fun _=>[],fun _=>∅,
      fun _=>∅,fun _=>∅,read0,fun _=>[],fun _=>[],by simp,
      fun h=>False.elim h,fun h=>False.elim h,fun h=>False.elim h,fun h=>False.elim h⟩

/-- Complete actual global branch preserves all selected optional
explicit coordinates through its prior/current packet union. -/
theorem actualExplicitCompleteGlobalOptionalZJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(q:O)
    (hk:k.val=.inr (.inr (.inl q.val)))
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    (optionalPacket q.val).z⊆(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyZ k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · change (optionalPacket q.val).z⊆(CPacket k).z
    unfold actualExplicitGlobalCurrentPacketJan02
    rw [hk]
    exact Finset.subset_union_right
  · exact False.elim h

theorem actualExplicitCompleteGlobalOptionalRawJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(q:O)
    (hk:k.val=.inr (.inr (.inl q.val)))
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    (optionalPacket q.val).raw⊆(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyRaw k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · intro e he
    have h0:e∈(CPacket k).raw:=by
      unfold actualExplicitGlobalCurrentPacketJan02
      rw [hk]
      exact Finset.mem_union_right _ he
    change e∈actualOldRHSCompleteFineRawRead432 RF forest _ (globalRaw k∪(CPacket k).raw)
    -- Literal original raw closure retains the supplied guard raw
    -- set as well as all raw/column/incoming/repair path reads.
    simp [actualOldRHSCompleteFineRawRead432,ActualOldPhysicalRead432.fullRawSet,
      actualOldCompleteRawReadUnion432,h0]
  · exact False.elim h

/-- A literal supplied intrinsic raw link (including the complete
original post hard-argument decoder) is retained before the
global graph, independently of any selected numeric zero. -/
/- Insert following corresponding optional read inclusions in ActualExplicitGlobalBranchRegistryJan02. Same original .inl owner packet, no changed graph/source. Source-only. -/
/-- Complete actual global branch preserves all selected mandatory owner
explicit coordinates through its prior/current packet union. -/
theorem actualExplicitCompleteGlobalMandatoryZJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(q:Owner)
    (hk:k.val=.inl q)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    (mandatoryPacket q).z⊆(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyZ k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · change (mandatoryPacket q).z⊆(CPacket k).z
    unfold actualExplicitGlobalCurrentPacketJan02
    rw [hk]
    exact Finset.subset_union_right
  · exact False.elim h

theorem actualExplicitCompleteGlobalMandatoryRawJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(q:Owner)
    (hk:k.val=.inl q)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    (mandatoryPacket q).raw⊆(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyRaw k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · intro e he
    have h0:e∈(CPacket k).raw:=by
      unfold actualExplicitGlobalCurrentPacketJan02
      rw [hk]
      exact Finset.mem_union_right _ he
    change e∈actualOldRHSCompleteFineRawRead432 RF forest _ (globalRaw k∪(CPacket k).raw)
    -- Literal original raw closure retains the supplied guard raw
    -- set as well as all raw/column/incoming/repair path reads.
    simp [actualOldRHSCompleteFineRawRead432,ActualOldPhysicalRead432.fullRawSet,
      actualOldCompleteRawReadUnion432,h0]
  · exact False.elim h


theorem actualExplicitCompleteGlobalSuppliedRawJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(e:Link N.val)(he:e∈globalRaw k)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    e∈(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyRaw k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · change e∈actualOldRHSCompleteFineRawRead432 RF forest _ (globalRaw k∪(CPacket k).raw)
    simp [actualOldRHSCompleteFineRawRead432,ActualOldPhysicalRead432.fullRawSet,
      actualOldCompleteRawReadUnion432,he]
  · exact False.elim h

/-- Entire original per-token fixed RHS owner/column raw closure
of a true source prefix. Keeps both successful and negative cell
tests, not merely the requested physical endpoint. -/
theorem actualExplicitCompleteGlobalTokenClosureJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(t:Read)(ht:t∈globalReads k)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    Step17Source.Occupied.OriginalFixedRHSReadJan02.fixedRoleRawReads RF forest t⊆
      (actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
        W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
        rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
        admitted I0 cs j A C d bs).keyRaw k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · change _⊆actualOldRHSCompleteFineRawRead432 RF forest _ (globalRaw k∪(CPacket k).raw)
    apply Step17Source.Occupied.OriginalFixedRHSReadJan02.fixedRoleRaw_subset_original
    simp [ht,List.mem_append]
  · exact False.elim h

/-- Every genuine raw token in the fixed original key read
prefix is an actual fine raw input of the complete branch
registry, BEFORE the original physical owner graph. -/
theorem actualExplicitCompleteGlobalRawTokenJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(e:Link N.val)
    (he:ActualOldPhysicalRead432.raw e∈globalReads k)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    e∈(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyRaw k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · unfold actualOldRHSCompleteFineRawRead432 ActualOldPhysicalRead432.fullRawSet actualOldCompleteRawReadUnion432
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    unfold ActualOldPhysicalRead432.rawSet
    apply List.mem_toFinset.mpr
    apply List.mem_filterMap.mpr
    refine ⟨.raw e,?_,rfl⟩
    change _∈_++_
    apply List.mem_append_left
    apply List.mem_append_left
    unfold actualExplicitGlobalBranchBaseReadsJan02
    simp [List.mem_append,he]
  · exact False.elim h

theorem actualExplicitCompleteGlobalWindowJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(i:I)(g:Link N.val×Fin 3)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    (hi:i∈actualOldComponentCoordinates432 w ((actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyRaw k) ((actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyZ k))
    (hg:g∈w.patch i):
    g.1.1∈((actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.decorated k).windowReads :=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h hi ⊢
  split at h hi ⊢
  · have hw:=Finset.mem_image.mpr ⟨g,Finset.mem_biUnion.mpr ⟨i,hi,hg⟩,rfl⟩
    -- The owner decorators alter tags, slots, coarse support and
    -- raw repair fields; their windowReads projection is unchanged.
    simp only [actualExplicitGlobalBranchDecoratedBaseJan02,
      actualRHSDecorateOwnerWithMargin,actualOldRHSDecorateOwnerRead432,
      actualOldOrdinaryDecorateOwnerRead432]
    split <;> exact Finset.mem_union_right _ hw
  · exact False.elim h

/-- Every literal complete ordered key token, not just the
fixed prefix, contributes its true raw/column/repair closure
to this same actual key's Raw. -/
theorem actualExplicitCompleteGlobalAnyTokenClosureJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(t:Read)
    (ht:t∈(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyRead k)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    Step17Source.Occupied.OriginalFixedRHSReadJan02.fixedRoleRawReads RF forest t⊆
      (actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
        W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
        rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
        admitted I0 cs j A C d bs).keyRaw k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ht ⊢
  split at h ht ⊢
  · change _⊆actualOldRHSCompleteFineRawRead432 RF forest _ (globalRaw k∪(CPacket k).raw)
    apply Step17Source.Occupied.OriginalFixedRHSReadJan02.fixedRoleRaw_subset_original
    exact ht
  · exact False.elim h

theorem actualExplicitCompleteGlobalPriorRawJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    (priorPacket k).raw⊆(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyRaw k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · intro e he
    have h0:e∈(CPacket k).raw:=Finset.mem_union_left _ he
    change e∈actualOldRHSCompleteFineRawRead432 RF forest _ (globalRaw k∪(CPacket k).raw)
    simp [actualOldRHSCompleteFineRawRead432,ActualOldPhysicalRead432.fullRawSet,
      actualOldCompleteRawReadUnion432,h0]
  · exact False.elim h

theorem actualExplicitCompleteGlobalPriorZJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    (priorPacket k).z⊆(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyZ k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · exact Finset.subset_union_left
  · exact False.elim h

/-- The actual admitted global constructor never hides a
malformed basis/marker list or a comparison coordinate absent
from the literal original picked raw word. -/
theorem actualExplicitCompleteGlobalBranchValidJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    actualOldValidBasisProvenance432 A bs∧bs.length=Roles.length∧cs.length=Roles.length∧
      C⊆(actualOldComparisonOwnedRosterAt432 z0 regions j).value.raw.toFinset:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h
  split at h
  · assumption
  · exact False.elim h

theorem actualExplicitCompleteGlobalIncidenceExactJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (hv:actualOldValidBasisProvenance432 A bs∧bs.length=Roles.length∧
      cs.length=Roles.length∧C⊆(actualOldComparisonOwnedRosterAt432 z0 regions j).value.raw.toFinset):
    (actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).selectedIncidence=
      actualExplicitInputOwnerSiteReadsJan02 (actualOldLaterInheritedThreeListKey432 A C)
      (actualOldResolvedOpen432 N M W0).bank (actualOldResolvedPair432 N M W0).bank
      (actualOldPregraphPhysicalSlotGasKey432 DP SP mult Bset Kset O keys regionKey A C bs
        hv.1 hv.2.1 (actualOldComparisonOwnedRosterAt432 z0 regions j) hv.2.2.2) d:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02
  rw [dif_pos hv]


end
end Step17Source.Occupied.Marked
