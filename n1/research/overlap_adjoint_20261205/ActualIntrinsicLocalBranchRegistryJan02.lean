import ActualOriginalFixedRHSReadJan02
import ActualOriginalRHSTagMarginJan02
import ActualOldProvenanceRegisteredBranchFromReads432
import ActualOldComparisonOwnedOriginalRoster432
import B7ActualOldOptionalCurrentPhysicalReadDispatcher432
import B7ActualOldRHSXiPhysicalReadAttachment432
import ActualOldSelectedComponentPostReadRegistry432
import ActualExplicitGlobalSlotIncidenceJan02
import ActualIntrinsicLocalPregraphOwnerJan02
import ActualEmittedWindowMaskQueriesJan02

/-! Direct local restriction of the original exact pregraph
read registry. The complete physical selected sites and owner
geometry remain the same; only the finite numerical Bset is
the intrinsic requested local owner subset. Every primitive
packet is computed on the genuine local physical source.
No global GB or outside numerical key is needed. Source
candidate; exact original global definitions are specialized
only by explicit Bset, not by changing any read formula. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.OriginalRHSTagMarginJan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualChosenSeedSector851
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
variable (Bset:Finset Owner)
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
/-- Locally registered actual current gauge key packet from the
existing original selected ticket dispatch and whole owner
product. For other physical keys use their original role
source, not a fabricated numerical gauge particle. --/
def actualIntrinsicLocalCurrentPacketJan02(k:Key):Packet:=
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
remains in true local original source. ComparisonRegionRead
must retain full local chosen numbered word path, including
deleted letters and original tests, not simply surviving C. -/
def actualIntrinsicLocalPriorKeyReadsJan02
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
def actualIntrinsicLocalComparisonRawReadsJan02(j:Fin Lw.count)(k:Key):List Read:=
  (((actualOldComparisonOwnedRosterAt432 z0 regions j).letters.filter
      (fun a=>regionKey a.1=k)).map
      (fun a=>ActualOldPhysicalRead432.fineSite
        (actualOldComparisonUnderlyingCoord432 a.2).1))

/-- Actual raw-coordinate support read, not an extra
numerical gauge evaluation or a new CAR slot. -/
def actualIntrinsicLocalBranchBaseReadsJan02
    (cs:List (Finset Mark×Finset Mark))(hcs:cs.length=Roles.length)
    (j:Fin Lw.count)(bs:List(Bs×Bs))(hbs:bs.length=Roles.length)(k:Key):List Read:=
  let P:=actualIntrinsicLocalCurrentPacketJan02 DP SP mult sites r Bset Kset O mandatoryPacket optionalPacket priorPacket k
  globalReads k++
  (P.raw.toList.map ActualOldPhysicalRead432.raw)++
  actualOldSelectedPostRoleReads432 D SLog rD rS
    (actualOldSelectedPostRoleOfKey432 D SLog mult Bset Kset O k)++
  actualIntrinsicLocalPriorKeyReadsJan02 D SLog mult sites r Bset Kset O keys
    priorRead cs hcs bs hbs k++
  ((regions.map Prod.fst).filter fun a=>regionKey a=k).flatMap (comparisonRead j)++
  actualIntrinsicLocalComparisonRawReadsJan02 D SLog mult sites r Bset Kset O z0 regions regionKey j k

variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (forest:ActualAuxiliaryForestPaths N.val)
variable (xiF:Link N.val→Finset (NativeSite N.val))
variable (xiC:Link M.val→Finset (NativeSite M.val))
variable (cF cC:ℕ)

local notation "CPacket"=>actualIntrinsicLocalCurrentPacketJan02 DP SP mult sites r Bset Kset O mandatoryPacket optionalPacket priorPacket
local notation "rr"=>fun k rs=>actualOldRHSCompleteFineRawRead432 RF forest rs (globalRaw k∪(CPacket k).raw)
local notation "cr"=>fun k rs=>actualOldRHSCompleteCoarseRawRead432 RC L rs (globalCoarse k∪(CPacket k).held)

/-- True base current gauge packet and actual exact RHS repair
reads are attached to complete d-dependent read list BEFORE
the original graph. Includes mandatory 500r full-owner hull
using precisely original owner's physical key. The same hull
may be unioned again by the consumer; set union is idempotent. -/
def actualIntrinsicLocalBranchDecoratedBaseJan02(k:Key)(rs:List Read):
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

/-- The actual direct local base preserves every typed prior
support point and every physical held endpoint in the prior
packet, including the assignment/region boundary query.
Original RHS decoration only adds reads; it cannot lose these
points. This is a set calculation on the real local constructor. -/
theorem actualIntrinsicLocalBranchPriorFootprintJan02(k:Key)(rs:List Read):
    priorSupport k∪(actualOldPhysicalLinkEndpoints432 (priorPacket k).held).image toNativeSite⊆
      (actualIntrinsicLocalBranchDecoratedBaseJan02 D SLog mult sites r Bset Kset O L cutN read0
        mandatoryPacket optionalPacket priorPacket priorSupport w globalRaw globalCoarse RF RC forest xiF xiC cF cC k rs).outputSupport:=by
  classical
  have hp:(priorPacket k).held⊆(CPacket k).held:=by
    unfold actualIntrinsicLocalCurrentPacketJan02 actualOldCurrentReadPacketUnion432
    exact Finset.subset_union_left
  have he0:actualOldPhysicalLinkEndpoints432 (priorPacket k).held⊆
      actualOldPhysicalLinkEndpoints432 (CPacket k).held:=by
    unfold actualOldPhysicalLinkEndpoints432
    exact Finset.biUnion_subset_biUnion_of_subset_left _ hp
  have he:=Finset.image_subset_image (f:=toNativeSite) he0
  intro x hx
  unfold actualIntrinsicLocalBranchDecoratedBaseJan02
  dsimp only
  split <;> simp only [actualRHSDecorateOwnerWithMargin,actualOldRHSDecorateOwnerRead432,
    actualOldOrdinaryDecorateOwnerRead432,Finset.mem_union]
  all_goals
    rcases Finset.mem_union.mp hx with hx|hx
    · aesop
    · have hh:=he hx
      have hx':x∈(actualOldPhysicalLinkEndpoints432 (CPacket k).held∪(CPacket k).siteTags∪
        actualOldPhysicalLinkEndpoints432 (CPacket k).bondTags).image toNativeSite:=by
        exact Finset.image_subset_image (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) hh
      aesop

local notation "Table"=>ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) DP SP mult Bset Kset O

/-- Exact original whole-site tensor term, label and geometric
admissibility source. This is not implied by canonical basis
bs alone: true unaggregated original tensor/leg provenance is
required or a genuine invariance receipt. No numerical
coefficient equality supplies it. -/
variable (admitted:Finset Mark→List(Finset Mark×Finset Mark)→Fin Lw.count→
  ∀A C:Bs,ActualOldLaterInheritedWickAssignment432 W0 A C→List(Bs×Bs)→Prop)

/-- The complete local decorated table and literal per-key reads.
The list for any genuine recomputed component is obtained later by
filtering the original local ordered keys, without recomputing decorators
or selecting numerical coefficients. -/
structure ActualIntrinsicLocalBranchRecordJan02 where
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

def actualIntrinsicCompleteLocalBranchJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs)):
    ActualIntrinsicLocalBranchRecordJan02 (I:=I) D SLog mult sites r Bset Kset O keys:=by
  classical
  let word:=actualOldComparisonOwnedRosterAt432 z0 regions j
  by_cases hvalid:actualOldValidBasisProvenance432 A bs∧bs.length=Roles.length∧
      cs.length=Roles.length∧C⊆word.value.raw.toFinset
  · let own:=actualOldPregraphPhysicalSlotGasKey432 DP SP mult Bset Kset O keys
      regionKey A C bs hvalid.1 hvalid.2.1 word hvalid.2.2.2
    let rb0:=actualIntrinsicLocalBranchBaseReadsJan02 D SLog rD rS mult sites r Bset Kset O keys
      z0 regions regionKey globalReads priorRead comparisonRead mandatoryPacket optionalPacket priorPacket
      cs hvalid.2.2.1 j bs hvalid.2.1
    let inc:=actualExplicitInputOwnerSiteReadsJan02
      (actualOldLaterInheritedThreeListKey432 A C)
      (actualOldResolvedOpen432 N M W0).bank
      (actualOldResolvedPair432 N M W0).bank own d
    let rawInc:=actualIntrinsicLocalComparisonRawReadsJan02 D SLog mult sites r Bset Kset O z0 regions regionKey j
    let rb:=fun k=>rb0 k++inc k
    let base:=fun k=>actualIntrinsicLocalBranchDecoratedBaseJan02 D SLog mult sites r Bset Kset O L cutN read0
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
      unfold rb0 actualIntrinsicLocalBranchBaseReadsJan02
      exact List.mem_append_right _ he
    · intro _ k own' hk
      change actualOldGlobalFullOwnerHull432 sites r own'⊆
        (actualOldOrdinaryDecorateOwnerRead432 (base k) (keyRead k)
          (rr k (keyRead k)) (cr k (keyRead k))).outputSupport
      have hb:actualOldGlobalFullOwnerHull432 sites r own'⊆(base k).outputSupport:=by
        unfold base actualIntrinsicLocalBranchDecoratedBaseJan02
        rw [hk]
        exact Finset.subset_union_right
      exact hb.trans Finset.subset_union_left
  · exact ⟨{decorated:=read0,completeRead:=[],admissible:=False},fun _=>[],fun _=>∅,
      fun _=>∅,fun _=>∅,read0,fun _=>[],fun _=>[],by simp,
      fun h=>False.elim h,fun h=>False.elim h,fun h=>False.elim h,fun h=>False.elim h⟩


/-- No original base physical read list is lost when the
actual local path assignments append their own reads. -/
theorem actualIntrinsicCompleteLocalGlobalReadIncludedJan02
    (I0:Finset Mark)(cs:List(Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)
    (ha:(actualIntrinsicCompleteLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w rD rS
      globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    ∀e∈globalReads k,e∈
      (actualIntrinsicCompleteLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
        W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w rD rS
        globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
        admitted I0 cs j A C d bs).keyRead k:=by
  classical
  intro e he
  unfold actualIntrinsicCompleteLocalBranchJan02 at ha ⊢
  split at ha
  · rename_i h
    rw [dif_pos h]
    dsimp only
    unfold actualOldProvenanceKeyCompleteRead432 actualIntrinsicLocalBranchBaseReadsJan02
    simp only [List.mem_append]
    aesop
  · exact False.elim ha

/-- The complete local skeleton and FINAL augmented graph use
the same original role roster, same actual selected owner
geometry and same physical table. The only operation between
them is the genuine own-window/mask closure already adopted
by the global compiler. No local graph is selected before
all true numerical and structural reads have been attached. -/
variable {J:Type}[Fintype J][Nonempty J][DecidableEq J]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=J) step hNM cutF V)
variable (cutC:Paper.Lattice M)(cut:ℕ)(tree:Link N.val→Bool)(tc rsel:ℝ)
variable (Xseed:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))

def actualIntrinsicFinalLocalBranchJan02
    (I0:Finset Mark)(cs:List(Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs)):
    ActualIntrinsicLocalBranchRecordJan02 (I:=I) D SLog mult sites r Bset Kset O keys:=
  let S0:=actualIntrinsicCompleteLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
    W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
    rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
    admitted I0 cs j A C d bs
  let closure:=fun k=>actualOldCurrentReadPacketUnion432
    (actualEmittedKeyWindowClosureJan02 T cutC cut sites r tree tc rsel w (S0.keyRaw k) (S0.keyZ k))
    (actualEmittedWindowMaskPacketJan02 T cut w r (S0.keyRaw k) (S0.keyZ k))
  let masks:=fun k=>actualEmittedWindowMaskSupportJan02 T cut w Xseed r (S0.keyRaw k) (S0.keyZ k)
  actualIntrinsicCompleteLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
    W0 z0 regions regionKey mandatoryPacket optionalPacket
    (fun k=>actualOldCurrentReadPacketUnion432 (priorPacket k) (closure k))
    (fun k=>priorSupport k∪masks k) w rD rS
    (fun k=>globalReads k++(masks k).toList.map
      (fun y=>ActualOldPhysicalRead432.coarseSite (fromNativeSite y)))
    globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
    admitted I0 cs j A C d bs


/-- Every literal original assigned input is read by its true local
owner in the final graph. Use the actual valid basis provenance and
complete picked raw comparison word to prove owner existence,
then the original selected incidence read. No global witness. -/
theorem actualIntrinsicFinalLocalAssignedInputReadJan02
    (I0:Finset Mark)(cs:List(Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (ha:(actualIntrinsicFinalLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w rD rS
      globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted T cutC cut tree tc rsel Xseed I0 cs j A C d bs).table.admissible)
    (i:Fin (actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A.sort (·≤·)) (C.sort (·≤·))).length):
    ∃k:Key,(.fineSite (actualExplicitInputPhysicalSiteJan02
      (actualOldLaterInheritedThreeListKey432 A C i)):Read)∈
      (actualIntrinsicFinalLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
        W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w rD rS
        globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
        admitted T cutC cut tree tc rsel Xseed I0 cs j A C d bs).keyRead k:=by
  classical
  let word:=actualOldComparisonOwnedRosterAt432 z0 regions j
  unfold actualIntrinsicFinalLocalBranchJan02 at ha ⊢
  dsimp only at ha ⊢
  unfold actualIntrinsicCompleteLocalBranchJan02 at ha ⊢
  split at ha
  next hvalid=>
    rw [dif_pos hvalid]
    dsimp only
    obtain ⟨k,_,hk⟩:=actualOldPregraphPhysicalSlotGasKey_cover432 DP SP mult Bset Kset O keys
      regionKey A C bs hvalid.1 hvalid.2.1 word hvalid.2.2.2
      (fun r=>hAll _) i (by
        have h:=(actualExplicitCanonicalOldKeyRangeJan02 A C
          (actualOldLaterInheritedThreeListKey432 A C i)).mp ⟨i,rfl⟩
        rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
        · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
        · exact Or.inr ⟨⟨x,hx⟩,rfl⟩)
    refine ⟨k,?_⟩
    unfold actualOldProvenanceKeyCompleteRead432
    apply List.mem_append_left
    apply List.mem_append_right
    exact actualExplicitInputOwnerSiteMemJan02 (actualOldLaterInheritedThreeListKey432 A C)
      (actualOldResolvedOpen432 N M W0).bank
      (actualOldResolvedPair432 N M W0).bank _ d i k hk
  next=>exact False.elim ha

/-- Both the old key list and the actual one-shot
window seed mask support tokens remain in the literal final
local pregraph read list. No guess from final numeric Raw. -/
theorem actualIntrinsicFinalLocalGlobalAndMaskReadsJan02
    (I0:Finset Mark)(cs:List(Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)
    (ha:(actualIntrinsicFinalLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w rD rS
      globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted T cutC cut tree tc rsel Xseed I0 cs j A C d bs).table.admissible):
    let S0:=actualIntrinsicCompleteLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w rD rS
      globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs
    let masks:=actualEmittedWindowMaskSupportJan02 T cut w Xseed r (S0.keyRaw k) (S0.keyZ k)
    ∀e∈globalReads k++masks.toList.map (fun y=>ActualOldPhysicalRead432.coarseSite (fromNativeSite y)),
      e∈(actualIntrinsicFinalLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
        W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w rD rS
        globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
        admitted T cutC cut tree tc rsel Xseed I0 cs j A C d bs).keyRead k:=by
  dsimp only
  unfold actualIntrinsicFinalLocalBranchJan02
  apply actualIntrinsicCompleteLocalGlobalReadIncludedJan02
  exact ha

/-- Exact prior footprint inclusion after the actual single
own-window closure. The final constructor only unions the
true extra packet/support, so the same original per-key
prior/region support survives the final decorated record. -/
theorem actualIntrinsicFinalLocalBranchPriorFootprintJan02
    (I0:Finset Mark)(cs:List(Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)
    (ha:(actualIntrinsicFinalLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w rD rS
      globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted T cutC cut tree tc rsel Xseed I0 cs j A C d bs).table.admissible):
    priorSupport k∪(actualOldPhysicalLinkEndpoints432 (priorPacket k).held).image toNativeSite⊆
      ((actualIntrinsicFinalLocalBranchJan02 D SLog mult sites r Bset Kset O L cutN read0 keys
        W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w rD rS
        globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
        admitted T cutC cut tree tc rsel Xseed I0 cs j A C d bs).keyBase k).outputSupport:=by
  classical
  unfold actualIntrinsicFinalLocalBranchJan02 at ha ⊢
  dsimp only at ha ⊢
  unfold actualIntrinsicCompleteLocalBranchJan02 at ha ⊢
  split at ha
  · rename_i h
    rw [dif_pos h]
    dsimp only
    apply Finset.Subset.trans _ (actualIntrinsicLocalBranchPriorFootprintJan02
      D SLog mult sites r Bset Kset O L cutN read0 mandatoryPacket optionalPacket
      _ _ w globalRaw globalCoarse RF RC forest xiF xiC cF cC k _)
    apply Finset.union_subset_union Finset.subset_union_left
    apply Finset.image_subset_image
    unfold actualOldCurrentReadPacketUnion432 actualOldPhysicalLinkEndpoints432
    exact Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left
  · exact False.elim ha

end
end Step17Source.Occupied.Marked
