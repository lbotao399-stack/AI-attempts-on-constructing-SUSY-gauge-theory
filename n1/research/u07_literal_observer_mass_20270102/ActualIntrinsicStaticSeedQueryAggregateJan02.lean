import ActualIntrinsicRegionStoredQueryRosterJan02
import ActualIntrinsicLocalPriorCompleteQueryJan02
import ActualEmittedWindowMaskQueriesJan02
import ActualIntrinsicLocalOwnerPresenceReplayJan02
import ActualIntrinsicOptionalNearQueryJan02
import ActualIntrinsicCorrectedAssignmentQueryJan02

/-! Exact deterministic typed seed-query UNION for a distinct
intrinsic local source. Take one-layer original queries BEFORE
their physical site support is expanded. In particular it is
not inverse incidence of the final complete graph support.
All fields below are the original physical role decoders:
mandatory owner boundary, C complete/class queries, post
complete/class/long queries, prior full mask query, skeleton
own-window query, and the original actual regional hybrid
stored query operands (comparison and regional scalar).
No typed choice is an independent fluctuating coefficient. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitRawC234Jan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualCorrectedOwnerBoundaryReplayJan02
noncomputable section
variable {N M:ℕ+}{I J Key:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype J][DecidableEq J][DecidableEq Key]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
local notation "Stored"=>ActualMidStoredLink432 N
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(w:Windows J (Link N.val×Fin 3))
variable (Xseed:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (r:ℝ)(regionCutF:Paper.Lattice N)(bRegion:ℕ)
local notation "possible"=>actualCorrectedPossibleSeedSitesJan02 Xseed step.L (id:Y→Y)
local notation "adj"=>actualPotentialFullOwnerAdjJan02 possible r

/-- Per-key original role query operands, not final physical
read/support images. Each is reconstructed from the exact
same actual local source role and fixed stage roster. Empty
option represents no mandatory/region owner source. -/
structure ActualIntrinsicSeedQueryOperandsJan02 where
  owner:Option (Finset RawSeed)
  Csites:Finset Y
  optionalNearSites:Finset Y
  postSites:Finset Y
  priorSites:Finset Y
  skeletonRaw:Finset (Link N.val)
  skeletonZ:Finset J
  regionStored:List Stored
  assignmentOperands:List (Link N.val)
  regionOwner:Option (Finset RawSeed)

variable (op:ActualIntrinsicSeedQueryOperandsJan02 (N:=N)(M:=M)(J:=J))
def actualIntrinsicOwnerBoundaryOptionJan02(o:Option (Finset RawSeed)):Finset RawSeed:=
  (o.map (actualOwnerBoundaryQueryJan02 adj)).getD ∅

/-- The exact finite typed membership list for this occurrence.
The original own-window helper is applied to the skeleton,
not to the expanded final key's raw/explicit-Z fields.
Not a new Used support or a fictitious extra density. -/
def actualIntrinsicRoleSeedQueryJan02:Finset RawSeed:=
  actualIntrinsicOwnerBoundaryOptionJan02 Xseed r op.owner∪
  actualCReverseSeedLabels Xseed step.L (id:Y→Y) op.Csites∪
  actualCReverseSeedLabels Xseed step.L (id:Y→Y) op.optionalNearSites∪
  actualCReverseSeedLabels Xseed step.L (id:Y→Y) op.postSites∪
  actualIntrinsicPriorQuerySeedLabelsJan02 step Xseed op.priorSites∪
  actualEmittedWindowMaskSeedsJan02 T R w Xseed r op.skeletonRaw op.skeletonZ∪
  actualIntrinsicRegionStoredSeedQueriesJan02 regionCutF Xseed step.L bRegion op.regionStored∪
  actualIntrinsicAssignmentOperandsSeedQueriesJan02 Xseed step.L regionCutF bRegion op.assignmentOperands∪
  actualIntrinsicOwnerBoundaryOptionJan02 Xseed r op.regionOwner

variable (ops:Key→ActualIntrinsicSeedQueryOperandsJan02 (N:=N)(M:=M)(J:=J))
variable (keys:Finset Key)
/-- A deterministic registry computed once from the actual
complete local trace. Duplicate membership queries are
deduplicated only at the discrete bit support; chronological
numerical occurrences/weights remain the original list. -/
def actualIntrinsicStaticSeedQueryAggregateJan02:Finset RawSeed:=
  keys.biUnion (fun k=>actualIntrinsicRoleSeedQueryJan02 T R w Xseed r regionCutF bRegion (ops k))

theorem actualIntrinsicStaticSeedQueryAggregateMemJan02(s:RawSeed):
    s∈actualIntrinsicStaticSeedQueryAggregateJan02 T R w Xseed r regionCutF bRegion ops keys↔
    ∃k∈keys,s∈actualIntrinsicRoleSeedQueryJan02 T R w Xseed r regionCutF bRegion (ops k):=by
  classical
  exact Finset.mem_biUnion

/-- Recover the original positive and negative query answers
from the actual local owner union only after the genuine
per-role physical graph incidence shows every selected
queried label is in that same component. This is not a
generic assertion that any larger query set stays local. -/
theorem actualIntrinsicStaticQueriedBitsExactJan02
    (selected localOwners:Finset RawSeed)
    (hSub:localOwners⊆selected)
    (hHit:∀s∈actualIntrinsicStaticSeedQueryAggregateJan02 T R w Xseed r regionCutF bRegion ops keys,
      s∈selected→s∈localOwners):
    selected∩actualIntrinsicStaticSeedQueryAggregateJan02 T R w Xseed r regionCutF bRegion ops keys=
      localOwners∩actualIntrinsicStaticSeedQueryAggregateJan02 T R w Xseed r regionCutF bRegion ops keys:=by
  classical
  ext s
  simp only [Finset.mem_inter]
  exact ⟨fun h=>⟨hHit s h.2 h.1,h.2⟩,fun h=>⟨hSub h.1,h.2⟩⟩

end
end Step17Source.Occupied.Marked
