import B7ActualOldRHSLocalFFromCompleteRaw432
import ActualOldReverseFrozenHaarPadding432
import ActualOldReverseLocalFrozenVariablePadding432
import ActualCompleteRawRosterReindex

/-! Exact reentry from the full original fine-link Haar padding
used by the literal direct RHS terminal into a fixed genuine
retained frozen-link query set and its complement plus existing
Pad. Coordinate equivalence only, same original outer law.
The actual tag-varying frozen subset remains a projection,
not a new independent gauge or an added physical Used slot.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualCompleteRepairTreeLiftSeamSource ActualCompleteRawRosterReindex
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {A B T Pad:Type} [Fintype Pad]
variable (F:Finset (Link n))
local notation "I"=>{e:Link n//e∈F}
local notation "J"=>{e:Link n//e∉F}⊕Pad
def actualOldRHSPhysicalFrozenReindex432:
    (I⊕J)≃(Link n⊕Pad):=
  (Equiv.sumAssoc I {e:Link n//e∉F} Pad).symm.trans
    (Equiv.sumCongr (queryComplementEquiv (fun e:Link n=>e∈F)) (Equiv.refl Pad))

theorem actualOldRHSPhysicalFrozenReindex_retained432(i:I):
    actualOldRHSPhysicalFrozenReindex432 F (Sum.inl i)=Sum.inl i.val:=rfl

def actualOldRHSPhysicalFullSampleReindex432:
    ActualOldReverseWholeRawSample432 m A B T I J→
      ActualOldReverseWholeRawSample432 m A B T (Link n) Pad:=
  fun ω=>(ω.1,rosterEquiv (actualOldRHSPhysicalFrozenReindex432 F) ω.2)

theorem actualOldRHSPhysicalFullSampleReindex_retained432
    (ω:ActualOldReverseWholeRawSample432 m A B T I J)(i:I):
    (actualOldRHSPhysicalFullSampleReindex432 F ω).2 (Sum.inl i.val)=ω.2 (Sum.inl i):=by
  change rosterEquiv (actualOldRHSPhysicalFrozenReindex432 F) ω.2 (Sum.inl i.val)=_
  rw [rosterEquiv_read,←actualOldRHSPhysicalFrozenReindex_retained432 F i,
    Equiv.symm_apply_apply]

theorem actualOldRHSPhysicalFullHaarReindexPreserving432:
    MeasurePreserving (rosterEquiv (actualOldRHSPhysicalFrozenReindex432 (Pad:=Pad) F))
      (Measure.pi fun _ :I⊕J=>gaugeHaar)
      (Measure.pi fun _ :Link n⊕Pad=>gaugeHaar):=
  rosterEquiv_preserving _

variable (rF rC:ℕ)
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local notation "Len"=>actualOldRHSCycleLenPair432 n m rF rC
local notation "Aux"=>ActualOldRHSAuxPair432 n m
local notation "X"=>ActualOldRHSFramePair432 n m
local notation "Observer"=>AuxObserver (Aux:=Aux)(G:=PhysicalSignedTagGroup)(X:=X) Len
variable {Out:Type}
variable (raw:Out→ActualOldReverseWholeRawSample432 m A B T (Link n) Pad→Observer)

/-- One true direct physical terminal, precomposed with
the exact Haar coordinate isomorphism. Its original ξ
and same raw reference chart are untouched. -/
def actualOldRHSPhysicalRawOnRetainedRoster432(out:Out)
    (ω:ActualOldReverseWholeRawSample432 m A B T I J):Observer:=
  raw out (actualOldRHSPhysicalFullSampleReindex432 F ω)

end
end Step17Source.Occupied.Marked
