import ActualOldLaterProvenanceFullComponentMask432
import ActualOldProvenanceOwnerGasKey432
import ActualOldOrdinaryPerOwnerDecoratedGraphReads432
import ActualOldLaterSelectedProvenanceDirectRead432
import ActualOldOrdinaryProjectedGraphAdapter432

/-! Direct construction of actual provenance branch graph read
from original selected gas keys and actual chosen d owner reads.
Other original role/base, scalar, region, repair metadata and
true complete physical closure supplied by their actual sources.
No arbitrary precomputed decorated table or postgraph support. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851 XuGap.ActualWickOrderedRecords851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (roles:List Role)(T:Chart→Prior)
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
local instance (A C:Basis):
    Fintype (ActualOldLaterInheritedWickAssignment432 W0 A C):=by
  let key:=actualOldLaterInheritedThreeListKey432 A C
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI : ∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:K0):Fintype (CP.Path (key i) j):=CP.finite (key i) j
  unfold ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment
  infer_instance

variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))


open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
variable {Seed:Type}[DecidableEq Seed]
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (L:ℕ)(cutN:Paper.Lattice N)


local notation "Table"=>ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult Bset Kset O

variable (keys:List Key)
local notation "Roles0"=>keys.filterMap (actualOldComponentInheritedRole432 D SLog mult Bset Kset O)
variable {Region:Type}[DecidableEq Region]
variable (regionKey:Region→Key)

/-- The true physical key owning any later old/comparison slot.
A valid chosen A provenance supplies its actual numbered old
role; comparison survivor supplies its original region, mapped
to its actual chosen physical gas key. No new graph vertices. -/
def actualOldPregraphPhysicalSlotGasKey432
    (A C:Basis)(bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (hlen:bs.length=Roles0.length)
    (word:ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region)
    (hC:C⊆word.value.raw.toFinset)(k:K0):Option Key:=
  (actualOldLaterPhysicalKeyOwner432 A C bs hv word hC k).map fun x=>
    actualOldPregraphProvenanceOwnerGasKey432 D SLog mult Bset Kset O keys regionKey
      (x.map (Fin.cast hlen) id)

/-- The actual two list key image has only old/comparison
slots. A genuine selected region owner and prior role decoder
therefore imply owner coverage of every selected input
slot, not a new independent completeness assumption. -/
theorem actualOldPregraphPhysicalSlotGasKey_cover432
    (A C:Basis)(bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (hlen:bs.length=Roles0.length)
    (word:ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region)
    (hC:C⊆word.value.raw.toFinset)
    (hRegion:∀r,regionKey r∈keys)
    (i:Fin _)
    (hSlot:
      (∃a:↥A,actualOldLaterInheritedThreeListKey432 A C i=.inr (.inl a.val)) ∨
      (∃a:↥C,actualOldLaterInheritedThreeListKey432 A C i=.inr (.inr a.val))):
    ∃k∈keys,actualOldPregraphPhysicalSlotGasKey432 D SLog mult Bset Kset O keys regionKey A C bs hv
      hlen word hC (actualOldLaterInheritedThreeListKey432 A C i)=some k:=by
  rcases hSlot with ⟨a,ha⟩|⟨c,hc⟩
  · let o:Fin Roles0.length⊕Region:=.inl (Fin.cast hlen (actualOldProvenanceOwner432 A bs hv a))
    refine ⟨actualOldPregraphProvenanceOwnerGasKey432 D SLog mult Bset Kset O keys regionKey o,
      actualOldPregraphProvenanceOwnerGasKey_mem432 D SLog mult Bset Kset O keys regionKey hRegion o,?_⟩
    simp [actualOldPregraphPhysicalSlotGasKey432,ha,actualOldLaterPhysicalKeyOwner_old432,o]
  · let o:Fin Roles0.length⊕Region:=.inr (actualOldComparisonCanonicalRegionOwner432 word C hC c)
    refine ⟨actualOldPregraphProvenanceOwnerGasKey432 D SLog mult Bset Kset O keys regionKey o,
      actualOldPregraphProvenanceOwnerGasKey_mem432 D SLog mult Bset Kset O keys regionKey hRegion o,?_⟩
    simp [actualOldPregraphPhysicalSlotGasKey432,hc,actualOldLaterPhysicalKeyOwner_comparison432,o]

variable (A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
local notation "key"=>actualOldLaterInheritedThreeListKey432 A C
local notation "oR"=>(actualOldResolvedOpen432 N M W0).reads
local notation "pR"=>(actualOldResolvedPair432 N M W0).reads

variable (own:K0→Option Key)
variable (base:Key→ActualOrdinaryDecoratedRead N.val M.val)
variable (baseReads:Key→List Read)
variable (rawClosure:Key→List Read→Finset (Link N.val))
variable (coarseClosure:Key→List Read→Finset (Link M.val))
variable (targetKeys:List Key)
variable (admitted:Prop)

/-- Original per-key complete d-dependent physical queries:
base contains true old/guard/comp-deleted/scalar/priority/repair
source; each selected O/C read with sender target attached to
its actual physical supplying key. Complete global reads in
other chosen components must be in their original base source. -/
def actualOldProvenanceKeyCompleteRead432(k:Key):List Read:=
  baseReads k++actualOldOwnedDecorationReads432 key OP CP oR pR
    actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432 own d k

def actualOldProvenanceKeyDecorated432(k:Key):ActualOrdinaryDecoratedRead N.val M.val:=
  let r:=actualOldProvenanceKeyCompleteRead432 W0 A C d own baseReads k
  actualOldOrdinaryDecorateOwnerRead432 (base k) r (rawClosure k r) (coarseClosure k r)

/-- Actual native graph branch source, before mask. The target
read list is the actual selected key roster's ordered complete
queries. It is not inferred from numeric nonzero. The subsequent
original mask recomputes graph and checks target component
support/key set. Any true additional physical source reads must
already be in baseReads and actual closure by source receipt. -/
def actualOldProvenanceRegisteredBranchFromReads432:Table where
  decorated:=actualOldProvenanceKeyDecorated432 W0 A C d own base baseReads rawClosure coarseClosure
  completeRead:=targetKeys.flatMap (actualOldProvenanceKeyCompleteRead432 W0 A C d own baseReads)
  admissible:=admitted

theorem actualOldProvenanceRegisteredBranchContains432(k:Key)(hk:k∈targetKeys)
    (v:Read)(hv:v∈actualOldProvenanceKeyCompleteRead432 W0 A C d own baseReads k):
    v∈(actualOldProvenanceRegisteredBranchFromReads432 D SLog mult W0 Bset Kset O A C d own base
      baseReads rawClosure coarseClosure targetKeys admitted).completeRead:=by
  exact List.mem_flatMap.mpr ⟨k,hk,hv⟩

/-- A true old key slot read and every selected sender target
becomes an ACTUAL per-key graph dependency; no dropping zero
kernel/negative records. -/
theorem actualOldProvenanceRegisteredBranchSlotRead432(i:Fin _)(k:Key)
    (hk:k∈targetKeys)(hOwn:own (key i)=some k)(v:Read)
    (hv:v∈actualAssignedSlotReadList432 key OP CP oR pR actualOldPhysicalInputSiteRead432
      actualOldPhysicalOutputSiteRead432 i (d i)):
    v∈(actualOldProvenanceRegisteredBranchFromReads432 D SLog mult W0 Bset Kset O A C d own base
      baseReads rawClosure coarseClosure targetKeys admitted).completeRead:=by
  apply actualOldProvenanceRegisteredBranchContains432 D SLog mult W0 Bset Kset O A C d own base
    baseReads rawClosure coarseClosure targetKeys admitted k hk
  exact List.mem_append_right _ (actualOldOwnedDecorationRead_mem432 key OP CP oR pR
    actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432 own d i k hOwn v hv)

/-- Membership, not artificial equality of lists, is the physical
handoff: graph-local sender target tokens may occur twice,
but every actual numerical query is among declared complete
reads. The true original base-list allocation is a source
receipt, not inferred from coefficient support. -/
theorem actualOldProvenanceRegisteredBranchReadsSubset432
    (baseList:List Read)
    (hBase:∀v∈baseList,∃k∈targetKeys,v∈baseReads k)
    (hOwner:∀i:Fin _,∃k∈targetKeys,own (key i)=some k):
    ∀v∈baseList++actualPhysicalAssignmentReads432 key OP CP oR pR
      actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432 d,
      v∈(actualOldProvenanceRegisteredBranchFromReads432 D SLog mult W0 Bset Kset O A C d own
        base baseReads rawClosure coarseClosure targetKeys admitted).completeRead:=by
  intro v hv
  rcases List.mem_append.mp hv with hv|hv
  · obtain ⟨k,hk,hv⟩:=hBase v hv
    exact actualOldProvenanceRegisteredBranchContains432 D SLog mult W0 Bset Kset O A C d own base
      baseReads rawClosure coarseClosure targetKeys admitted k hk v
      (List.mem_append_left _ hv)
  · unfold actualPhysicalAssignmentReads432 at hv
    obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
    obtain ⟨k,hk,hOwn⟩:=hOwner i
    exact actualOldProvenanceRegisteredBranchSlotRead432 D SLog mult W0 Bset Kset O A C d own base
      baseReads rawClosure coarseClosure targetKeys admitted i k hk hOwn v hv

/-- Direct complete physical matching gate on the original
numbered Wick record, without reading a numerical coefficient.
Other genuine whole-site eligibility and variant rules still
belong to original selected physical source. -/
def actualOldProvenancePhysicalMatch432:Prop:=
  ∃t∈actualOrderedRecordRoster (actualOldThreeListWord ([]:List (OldRawIndex N.val))
    (A.sort (·≤·)) (C.sort (·≤·))).length,generatedMatch t d

def actualOldProvenanceRegisteredBranchPhysicalOwner432
    (bs:List(Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (hlen:bs.length=Roles0.length)
    (word:ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region)
    (hC:C⊆word.value.raw.toFinset):Table:=
  actualOldProvenanceRegisteredBranchFromReads432 D SLog mult W0 Bset Kset O A C d
    (actualOldPregraphPhysicalSlotGasKey432 D SLog mult Bset Kset O keys regionKey A C bs hv hlen word hC)
    base baseReads rawClosure coarseClosure targetKeys
    (admitted∧actualOldProvenancePhysicalMatch432 W0 A C d)

end
end Step17Source.Occupied.Marked
