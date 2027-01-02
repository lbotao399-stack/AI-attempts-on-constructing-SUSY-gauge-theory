import ActualIntrinsicLocalGasKeyDecodeJan02
import ActualIntrinsicAssignedTraceDecodeJan02
import ActualOldProvenanceRegisteredBranchFromReads432
import ActualOldComparisonOwnedOriginalRoster432

/-! Re-enter the ORIGINAL physical slot-owner and pregraph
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
open XuGap.ActualOrdinaryProjectedComponentWindow851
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

/-- Each chosen original local region contributes its one
actual original priced word in chronological order. The
original receiver reverses exactly once in its Duhamel
expansion and retains the actual physical owner of each
surviving signed comparison letter. -/
theorem actualIntrinsicLocalOwnedRegionCountJan02:lw.count=1:=by
  have h:(rowsW.map Prod.snd)=((regions.map Prod.snd).map fun w=>[w]):=by simp [List.map_map]
  rw [h]
  exact actualIntrinsicLocalWordsCountJan02 (N:=N)(M:=M) (regions.map Prod.snd) z0

def actualIntrinsicLocalOwnedRegionWordJan02:ActualOldOwnedPricedWord432 FS Read Chart Region:=
  actualOldComparisonOwnedRosterAt432 z0 rowsW
    ⟨0,by rw [actualIntrinsicLocalOwnedRegionCountJan02 regions z0]; decide⟩

def actualIntrinsicLocalRegionKeyJan02 (r:Region):Key:=
  ⟨.inl r.val,by
    simp [actualGasSelectedBank,actualOccupiedSelectedBank,r.property]⟩
local notation "regionKey"=>actualIntrinsicLocalRegionKeyJan02 mult Bset Kset O
variable (hC:C⊆(actualIntrinsicLocalOwnedRegionWordJan02 regions z0).value.raw.toFinset)

/-- Original exact physical owner map from the same local
first basis list and chosen region word, not a guessed
owner based on numerical support. -/
def actualIntrinsicLocalPregraphOwnerJan02:ActualSlots FS→Option Key:=
  actualOldPregraphPhysicalSlotGasKey432 DP SP mult Bset Kset O keys regionKey
    A C bs hv hlen (actualIntrinsicLocalOwnedRegionWordJan02 regions z0) hC

variable (base:Key→ActualOrdinaryDecoratedRead N.val M.val)
variable (baseReads:Key→List Read)
variable (rawClosure:Key→List Read→Finset (Link N.val))
variable (coarseClosure:Key→List Read→Finset (Link M.val))
variable (localLegal:Prop)

/-- Original registered branch with complete local target
key list. The only still-external source parameters are
literal per-key base/reads and true closures, and the
computed local structural physical eligibility. This is
not a free arbitrary numerical score or global witness. -/
def actualIntrinsicLocalRegisteredBranchJan02:
    ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) DP SP mult Bset Kset O:=
  actualOldProvenanceRegisteredBranchFromReads432 DP SP mult W0 Bset Kset O A C q.assignment
    (actualIntrinsicLocalPregraphOwnerJan02 D SLog mult Bset Kset O keys W0 q hv hlen regions z0 hC)
    base baseReads rawClosure coarseClosure keys
    (localLegal∧actualOldProvenancePhysicalMatch432 W0 A C q.assignment)


/-- Exact original mask on the finite reconstructed local
bank, selecting the whole local bank as one actual connected
component. Empty bank has no connected coefficient. The
supplied target physical support and complete declared read
set are checked by the original graph mask, not by a numeric
nonzero condition. Boundary compatibility with a different
local component is a separate global product criterion. -/
def actualIntrinsicLocalRegisteredPresentJan02
    (L:ℕ)(cutN:Paper.Lattice N)(targetSupport:Finset (NativeSite M.val))
    (targetReads:Finset Read):Prop:=
  ∃anchor∈keys,
    actualOldLaterBranchAdmissible432 DP SP mult Bset Kset O L cutN anchor
      Finset.univ targetSupport targetReads
      (actualIntrinsicLocalRegisteredBranchJan02 D SLog mult Bset Kset O keys W0 q hv hlen
        regions z0 hC base baseReads rawClosure coarseClosure localLegal)

end
end Step17Source.Occupied.Marked
