import ActualSamePredictorPatchGeometryJan02
import ActualSamePredictorPatchMeanJan02
import ActualOldRawSharedLiftRectangularPatch432

/-! Exact receipt tying the raw physical table to the SAME fixed
stationary geometry. A caller must choose its radius from the
actual kernel, not a different admissible stationary radius.
Source candidate pending native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators

variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
variable (p:ActualFixedPredictorPatchChoice step.L step.J)
local notation "r" => p.radius
local notation "Lift" => (T.sites actualFirstIdentityChannel432).lift

/-- Actual raw table must use the complete full fixed rectangle,
and its seen label roots and J-fold members must have the same
lift on EVERY signed channel. This is an actual source
registration, not a consequence of arbitrary finite table data. -/
structure ActualSameRawStationaryPatchReceipt where
  inside:∀i j,-(r:ℤ)≤Lift i j ∧ Lift i j≤(r:ℤ)
  injective:Function.Injective Lift
  complete:∀x:ActualFixedPatchSlot r,∃i:It,Lift i=actualFixedPatchLift r x
  signedLift:∀h:ActualFirstSignedChannel432,∀i,(T.sites h).lift i=Lift i

variable (H:ActualSameRawStationaryPatchReceipt T p)

def actualSameRawStationaryPatchEquiv : It≃ActualFixedPatchSlot r :=
  actualOldRawSharedRectEquiv432 T (2*r+1) (by omega)
    (fun i j=>by have h:=H.inside i j;omega)
    H.injective
    (fun x=>by
      obtain ⟨i,hi⟩:=H.complete x
      refine ⟨i,?_⟩
      rw [hi]
      funext j
      simp [actualFixedPatchLift,actualOldFramePatchOffset432])

theorem actualSameRawStationaryPatchLift (i:It):
    actualFixedPatchLift r (actualSameRawStationaryPatchEquiv T p H i)=Lift i := by
  have he:=actualOldRawSharedRectOffset432 T (2*r+1) (by omega)
    (fun i j=>by have h:=H.inside i j;omega) i
  funext j
  have hj:=congrFun he j
  simpa [actualSameRawStationaryPatchEquiv,actualOldRawSharedRectEquiv432,
     actualFixedPatchLift,actualOldFramePatchOffset432] using hj

theorem actualSameRawStationaryRoot (i:It)(hi:Lift i=0):
    actualSameRawStationaryPatchEquiv T p H i=actualFixedPatchRoot r := by
  apply actualFixedPatchLiftInjective
  rw [actualSameRawStationaryPatchLift,hi,actualFixedPatchRootLift]

theorem actualSameRawStationaryMember
    (d:ActualFirstVariableOffsetChoice step.L step.J)(i:It)
    (h:Lift i=actualFirstVariableOffset step.L step.J d):
    actualSameRawStationaryPatchEquiv T p H i=p.member d := by
  apply actualFixedPatchLiftInjective
  rw [actualSameRawStationaryPatchLift,h,ActualFixedPredictorPatchChoice.memberLift]

/-- Reindex the actual full pair mean at the same fixed radius.
The equality of actual ordered path coefficient is a literal
stored-link source equality for this matched geometry; it is
not a hypothetical equality of distinct radii. -/
theorem actualSameRawStationaryPairMean {R:Type}[Field R]
    {O:Type}[Fintype O]
    (f:It→It→O→R)(g:ActualFixedPatchSlot r→ActualFixedPatchSlot r→O→R)
    (h:∀i j o,f i j o=g (actualSameRawStationaryPatchEquiv T p H i)
      (actualSameRawStationaryPatchEquiv T p H j) o):
    actualSamePatchNormalizedPair f=actualSamePatchNormalizedPair g :=
  actualSamePatchNormalizedPair_eq (actualSameRawStationaryPatchEquiv T p H) f g h

end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualSameRawStationaryPatchLift
#print axioms Step17Source.Occupied.Marked.actualSameRawStationaryRoot
#print axioms Step17Source.Occupied.Marked.actualSameRawStationaryMember
#print axioms Step17Source.Occupied.Marked.actualSameRawStationaryPairMean
