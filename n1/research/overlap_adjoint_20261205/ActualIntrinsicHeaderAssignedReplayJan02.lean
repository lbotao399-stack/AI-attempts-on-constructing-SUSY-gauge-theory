import ActualIntrinsicStaticLocalBankHeaderJan02
import ActualIntrinsicAssignedTraceDecodeJan02
import ActualIntrinsicLocalWholeSiteGeometryJan02

/-! Consume the direct actual local native header and
immutable physical absolute O/C slot records. All raw,
send closure, input uniqueness, original first-chain and
generated matching conditions are computed locally, not
passed from an outside global assignment. Actual original
comparison word coverage is checked on the same selected
local region source. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRecordPathAssignments851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open ActualExplicitProvenanceChainFiberJan02
noncomputable section
variable {N M:ℕ+}{E K RawSeed Owner Ticket Mark Chart:Type}
 [Fintype E][DecidableEq E][DecidableEq K][DecidableEq RawSeed]
 [DecidableEq Owner][DecidableEq Ticket][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
local notation "FS"=>Slot N.val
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
local notation "Code"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
variable (rows:List (Code×List (Option (Code×Basis×Finset Mark))))
local notation "mult"=>actualIntrinsicLocalMultiplicityJan02 D SLog (rows.map Prod.fst)
variable (actualOwners:Finset Owner)(rawOwner:Owner→Finset RawSeed)
local notation "BK"=>actualIntrinsicDecodedBsetJan02 D SLog rows actualOwners rawOwner
local notation "KK"=>actualIntrinsicDecodedKsetJan02 D SLog rows
local notation "OO"=>actualIntrinsicDecodedOsetJan02 D SLog rows
variable (header:ActualIntrinsicStaticLocalHeaderJan02 D SLog rows actualOwners rawOwner)
variable (W0:ActualOldResolvedWick432 N M Read)
local notation "OP"=>(actualOldResolvedOpen432 N M W0).bank
local notation "CP"=>(actualOldResolvedPair432 N M W0).bank
local notation "Label"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP
variable (labels:List Label)
local notation "A0"=>actualExplicitAbsoluteIncomingSetJan02 OP CP labels
local notation "C0"=>actualExplicitAbsoluteComparisonSetJan02 OP CP labels
local notation "Q"=>ActualIntrinsicLocalAssignedTraceJan02 (K:=K)(Optional:=Ticket)(Mark:=Mark) D SLog mult W0
local notation "Roles"=>header.keys.filterMap (actualOldComponentInheritedRole432 DP SP mult BK KK OO)

/-- The true actual source assignment and precise structural
proofs needed by original local whole-site geometry. -/
structure ActualIntrinsicHeaderAssignedDataJan02 where
  value:Q
  rolesExact:value.roles=Roles
  basisExact:value.firstBasis=header.first.firstBasis
  marksExact:value.firstMarks=header.first.firstMarks
  postExact:value.post=header.first.post
  basisValid:actualOldValidBasisProvenance432 (basisUnion value.firstBasis) (fromFirst value.firstBasis)
  markValid:valid (basisUnion value.firstMarks) (fromFirst value.firstMarks)
  matchExact:actualOldProvenancePhysicalMatch432 W0 (basisUnion value.firstBasis) value.comparison value.assignment

/-- Run all actual direct local input gates. No external
hRaw/hSend witness from a globally selected assignment,
and no duplicate first-decode of an incompatible role set. -/
def actualIntrinsicHeaderAssignedBuildJan02:
    Option (ActualIntrinsicHeaderAssignedDataJan02 D SLog rows actualOwners rawOwner header W0 labels):=by
  classical
  if hRaw:∀p∈labels,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s) then
    if hSend:∀p∈labels,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labels,v.1=j then
      if hA:A0=basisUnion header.first.firstBasis then
        if hInput:actualIntrinsicAbsoluteInputLegalJan02 W0 labels then
          let q:=actualIntrinsicAssignedTraceFromDataJan02 D SLog rows W0 labels hRaw hSend header.first hA
          if h:actualOldValidBasisProvenance432 (basisUnion q.firstBasis) (fromFirst q.firstBasis)∧
            actualOldProvenancePhysicalMatch432 W0 (basisUnion q.firstBasis) q.comparison q.assignment then
            some ⟨q,header.firstRolesExact.symm,rfl,rfl,rfl,h.1,
              fromFirst_valid _ header.marksDisjoint,h.2⟩
          else none
        else none
      else none
    else none
  else none

/-- Actual same dependent incoming basis cast changes no original
generated-match fact. -/
theorem actualIntrinsicAssignedBasisCastMatchJan02
    (A A' C:Finset (SignedSlot FS))(he:A=A')
    (d:ActualOldLaterInheritedWickAssignment432 W0 A C):
    actualOldProvenancePhysicalMatch432 W0 A' C (he ▸ d)↔
      actualOldProvenancePhysicalMatch432 W0 A C d:=by
  subst A'
  rfl

/-- A successful actual assigned header supplies the original
literal raw/send closure, unique input and generated-match gate
on its canonical two-list absolute assignment. This is the local
source required by direct family global assignment assembly. -/
theorem actualIntrinsicHeaderAssignedSourceFactsJan02
    (data:ActualIntrinsicHeaderAssignedDataJan02 D SLog rows actualOwners rawOwner header W0 labels)
    (h:actualIntrinsicHeaderAssignedBuildJan02 D SLog rows actualOwners rawOwner header W0 labels=some data):
    ∃hRaw:∀p∈labels,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s),
      ∃hSend:∀p∈labels,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labels,v.1=j,
      (labels.map Sigma.fst).Nodup∧
      actualOldProvenancePhysicalMatch432 W0 A0 C0
        (actualIntrinsicAbsoluteAssignmentJan02 W0 labels hRaw hSend):=by
  classical
  unfold actualIntrinsicHeaderAssignedBuildJan02 at h
  split at h
  next hRaw=>
    split at h
    next hSend=>
      split at h
      next hA=>
        split at h
        next hInput=>
          split at h
          next hLegal=>
            refine ⟨hRaw,hSend,hInput,?_⟩
            have hm:=hLegal.2
            change actualOldProvenancePhysicalMatch432 W0 (basisUnion header.first.firstBasis) C0
              (hA ▸ actualIntrinsicAbsoluteAssignmentJan02 W0 labels hRaw hSend) at hm
            exact (actualIntrinsicAssignedBasisCastMatchJan02 W0 A0 _ C0 hA _).mp hm
          next=>contradiction
        next=>contradiction
      next=>contradiction
    next=>contradiction
  next=>contradiction


theorem actualIntrinsicHeaderAssignedBasisSetsExactJan02
    (data:ActualIntrinsicHeaderAssignedDataJan02 D SLog rows actualOwners rawOwner header W0 labels)
    (h:actualIntrinsicHeaderAssignedBuildJan02 D SLog rows actualOwners rawOwner header W0 labels=some data):
    A0=basisUnion data.value.firstBasis∧C0=data.value.comparison:=by
  classical
  unfold actualIntrinsicHeaderAssignedBuildJan02 at h
  split at h
  next hRaw=>
    split at h
    next hSend=>
      split at h
      next hA=>
        split at h
        next hInput=>
          split at h
          next hLegal=>
            have he:=Option.some.inj h
            cases he
            exact ⟨hA,rfl⟩
          next=>contradiction
        next=>contradiction
      next=>contradiction
    next=>contradiction
  next=>contradiction


variable (data:ActualIntrinsicHeaderAssignedDataJan02 D SLog rows actualOwners rawOwner header W0 labels)

theorem actualIntrinsicHeaderBasisChainLengthJan02:
    (fromFirst data.value.firstBasis).length=Roles.length:=by
  have h:=congrArg List.length (fromFirst_projection data.value.firstBasis)
  simpa [data.rolesExact] using h.trans data.value.basisLength

theorem actualIntrinsicHeaderMarkChainLengthJan02:
    (fromFirst data.value.firstMarks).length=Roles.length:=by
  have h:=congrArg List.length (fromFirst_projection data.value.firstMarks)
  simpa [data.rolesExact] using h.trans data.value.marksLength

-- Original actual region decoder supplies precisely the
-- selected local original picked words at their own owners.
local notation "Region"=>↥BK
variable (regions:List (Region×ActualOldPricedNumberedWord432 FS Read Chart))(z0:Chart)

/-- Exact final comparison-word presence; no outside region
word can fill an absent input slot. The actual region words
are in their original chronological local order, and the
original common-chart reader performs its own reversal. -/
def actualIntrinsicHeaderComparisonPresentJan02:Prop:=
  data.value.comparison⊆(actualIntrinsicLocalOwnedRegionWordJan02 regions z0).value.raw.toFinset

section Geometry
variable (w:ActualOldResolvedWickExternal432 W0)
variable (guardReads:(ActualSelectedGasKey (actualOccupiedSelectedBank mult BK KK OO))→List Read)
variable (stageLegal:Prop)
variable (sourceLegal:(ActualSelectedGasKey (actualOccupiedSelectedBank mult BK KK OO))→Unit→List Read→Prop)
variable (hC:actualIntrinsicHeaderComparisonPresentJan02 D SLog rows actualOwners rawOwner header W0 labels data regions z0)

/-- Direct native original whole-site coordinate recompiler
consuming the actual local decoded bank and assignment.
Only original physical per-key source legality/guard
reads remain; they are not a global GB predicate. -/
def actualIntrinsicHeaderWholeSiteGeometryJan02:=
  actualIntrinsicLocalDecodedGeometryJan02 D SLog mult BK KK OO header.keys W0 data.value
    data.basisValid
    (actualIntrinsicHeaderBasisChainLengthJan02 D SLog rows actualOwners rawOwner header W0 labels data)
    regions z0 hC w
    (actualIntrinsicStaticLocalHeaderAllJan02 D SLog rows actualOwners rawOwner header)
    guardReads stageLegal sourceLegal

end Geometry
end
end Step17Source.Occupied.Marked
