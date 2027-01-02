import ActualIntrinsicLocalGasKeyDecodeJan02
import ActualIntrinsicAssignedTraceDecodeJan02
import ActualOldProvenanceRegisteredBranchFromReads432
import ActualOldComparisonOwnedOriginalRoster432
import ActualExplicitDecodedWholeSitePacketJan02
import ActualExplicitPriorFullRawFromGeometryJan02
import ActualIntrinsicLocalBranchRegistryJan02
import ActualExplicitCanonicalLocalFiberJan02

/-! Re-enter the ORIGINAL physical slot-owner and whole-site
registered branch on a locally decoded numbered gas roster.
Bset is the requested canonical physical owner-component subset;
the actual geometry used by the local physical chart retains
all actual Bad sites, even when a numerical owner key is absent.
No global admitted witness or outside key ordinal is needed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualRecordPathAssignments851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851 XuGap.ActualWickOrderedRecords851
open XuGap.ActualOrdinaryProjectedComponentWindow851 XuGap.ActualRepairReferenceCell851
noncomputable section
variable {N M:ℕ+}{E Owner K Ticket Mark Chart:Type}
 [Fintype E][DecidableEq E][DecidableEq Owner][DecidableEq K][DecidableEq Ticket]
 [Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "FS"=>Slot N.val
local notation "NS"=>Slot M.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
local notation "Basis"=>Finset (SignedSlot FS)
variable [LinearOrder FS][LinearOrder (SignedSlot FS)]
 [LinearOrder NS][LinearOrder (SignedSlot NS)][DecidableEq NS]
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
local notation "Exp"=>ActualStageExponentKey DP SP E
variable (mult:Exp→ℕ)(Bset:Finset Owner)(Kset:Finset K)(O:Finset Ticket)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable (keys:List Key)
local notation "Roles"=>keys.filterMap (actualOldComponentInheritedRole432 DP SP mult Bset Kset O)
variable (W0:ActualOldResolvedWick432 N M Read)
variable (q:ActualIntrinsicLocalAssignedTraceJan02 (K:=K)(Optional:=Ticket)(Mark:=Mark) D SLog mult W0)
local notation "A"=>ActualExplicitProvenanceChainFiberJan02.basisUnion q.firstBasis
local notation "C"=>q.comparison
local notation "bs"=>ActualExplicitProvenanceChainFiberJan02.fromFirst q.firstBasis
variable (hv:actualOldValidBasisProvenance432 A bs)
variable (hlen:bs.length=Roles.length)
local notation "Region"=>↥Bset
variable (regions:List (Region×ActualOldPricedNumberedWord432 FS Read Chart))
variable (z0:Chart)
local notation "rowsW"=>regions.map (fun r=>(r.1,[r.2]))
local notation "lw"=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0 (rowsW.map Prod.snd)

local notation "regionKey"=>actualIntrinsicLocalRegionKeyJan02 mult Bset Kset O
variable (hC:C⊆(actualIntrinsicLocalOwnedRegionWordJan02 regions z0).value.raw.toFinset)


variable (w:ActualOldResolvedWickExternal432 W0)
variable (hAll:∀k:Key,k∈keys)
variable (guardReads:Key→List Read)
/-- Stage legality is fixed original schedule/source data, not
an unrelated held-field-dependent whole global admission. The
per-key immutable source test uses true local original physical
arguments. It must be supplied by the original local producer. -/
variable (stageLegal:Prop)(sourceLegal:Key→Unit→List Read→Prop)
local notation "key"=>actualOldLaterInheritedThreeListKey432 A C
local notation "OP"=>(actualOldResolvedOpen432 N M W0).bank
local notation "CP"=>(actualOldResolvedPair432 N M W0).bank

/-- Exact original coordinate resolution for one intrinsic
local actual assignment (no chosen outside GB). The genuine
generated matching record and original owner/slot coverage
determine every leg. Original first basis and region ownership
already supplied by the local decoder. -/
def actualIntrinsicLocalDecodedGeometryJan02:
    Option (ActualExplicitWholeSiteAdmissionPacketJan02 (Owner:=Key)
      key OP CP (actualOldResolvedOpen432 N M W0).reads
      (actualOldResolvedPair432 N M W0).reads q.assignment):=by
  classical
  if hm:actualOldProvenancePhysicalMatch432 W0 A C q.assignment then
    let own:=actualIntrinsicLocalPregraphOwnerJan02 D SLog mult Bset Kset O keys W0 q hv hlen regions z0 hC
    let n:ℕ:=(actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A.sort (·≤·)) (C.sort (·≤·))).length
    have cover:∀i:Fin n,∃k:Key,own (key i)=some k:=by
      intro i
      obtain ⟨k,_,hk⟩:=
        actualOldPregraphPhysicalSlotGasKey_cover432 DP SP mult Bset Kset O keys regionKey
          A C bs hv hlen (actualIntrinsicLocalOwnedRegionWordJan02 regions z0) hC
          (fun r=>hAll _) i (by
            have h:=(actualExplicitCanonicalOldKeyRangeJan02 A C (key i)).mp ⟨i,rfl⟩
            rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
            · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
            · exact Or.inr ⟨⟨x,hx⟩,rfl⟩)
      exact ⟨k,hk⟩
    let owner:Fin n→Key:=fun i=>Classical.choose (cover i)
    have hOwner:∀i,own (key i)=some (owner i):=fun i=>Classical.choose_spec (cover i)
    let ownReads:=fun i:Fin n=>actualAssignedSlotReadList432 key OP CP
      (actualOldResolvedOpen432 N M W0).reads (actualOldResolvedPair432 N M W0).reads
      (fun _=>[]) (fun _=>[]) i (q.assignment i)
    let t:=Classical.choose hm
    have ht:=(Classical.choose_spec hm).1
    have hMatch:=(Classical.choose_spec hm).2
    let other:=stageLegal ∧ ∀k:Key,sourceLegal k ()
      (guardReads k++((List.finRange n).filter (fun i=>owner i=k)).flatMap ownReads)
    exact some (actualExplicitDecodedWholeSitePacketJan02 W0 w key
      (Equiv.refl (Fin n)) q.assignment t ht hMatch owner ownReads guardReads
      (fun _=>False) own hOwner (by intro i v hv;exact Or.inl hv) other)
  else exact none

/-- Final true local eligibility must be computed AFTER the
whole-site original geometric/guard read closure, using the
same original geometry. This receiver preserves every chosen
leg and original source read, and checks the original exact
whole-site admission. -/
def actualIntrinsicLocalWholeSiteAdmittedJan02
    (P:ActualExplicitWholeSiteAdmissionPacketJan02 (Owner:=Key) key OP CP
      (actualOldResolvedOpen432 N M W0).reads (actualOldResolvedPair432 N M W0).reads q.assignment)
    (eligible:Key→Prop)(other:Prop):Prop:=
  actualExplicitWholeSiteAdmissionJan02 key OP CP
    (actualOldResolvedOpen432 N M W0).reads (actualOldResolvedPair432 N M W0).reads q.assignment
    DP SP mult Bset Kset O keys
    (actualExplicitRebindGeometryEligibilityJan02 key OP CP
      (actualOldResolvedOpen432 N M W0).reads (actualOldResolvedPair432 N M W0).reads q.assignment
      P eligible (P.other∧other))

variable (P:ActualExplicitWholeSiteAdmissionPacketJan02 (Owner:=Key) key OP CP
  (actualOldResolvedOpen432 N M W0).reads (actualOldResolvedPair432 N M W0).reads q.assignment)

/-- True original local ordered owner argument reads; colour
orbit saturation is separate structural dependency coverage. -/
def actualIntrinsicLocalGeometryReadsJan02(k:Key):List Read:=
  actualExplicitGeometryOnlyOwnerArgumentReadsJan02 key OP CP
    (actualOldResolvedOpen432 N M W0).reads (actualOldResolvedPair432 N M W0).reads q.assignment P k

def actualIntrinsicLocalOrbitReadsJan02(k:Key):List Read:=
  (actualExplicitGeometryOrbitArgumentReadsJan02 key OP CP
    (actualOldResolvedOpen432 N M W0).reads (actualOldResolvedPair432 N M W0).reads q.assignment P k).toList

variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (forest:ActualAuxiliaryForestPaths N.val)
variable (priorFineSupport:Key→Finset (Site N.val))
variable (intrinsicRaw:Key→Finset (Link N.val))
/-- The true prior emitter registry and actual selected leg
geometry determine the physical prior U argument set.
The orbit-augmented version is for structural graph coverage
only, and must not change the original numerical E branch. -/
def actualIntrinsicLocalPriorFullRawJan02(k:Key):Finset (Link N.val):=
  actualExplicitPriorOwnerFullRawJan02 RF forest P.tensor.guardReads
    (actualIntrinsicLocalGeometryReadsJan02 D SLog mult Bset Kset O W0 q P)
    priorFineSupport intrinsicRaw k

def actualIntrinsicLocalPriorOrbitFullRawJan02(k:Key):Finset (Link N.val):=
  actualExplicitPriorOwnerFullRawJan02 RF forest P.tensor.guardReads
    (fun k=>actualIntrinsicLocalGeometryReadsJan02 D SLog mult Bset Kset O W0 q P k++
      actualIntrinsicLocalOrbitReadsJan02 D SLog mult Bset Kset O W0 q P k)
    priorFineSupport intrinsicRaw k

end
end Step17Source.Occupied.Marked
