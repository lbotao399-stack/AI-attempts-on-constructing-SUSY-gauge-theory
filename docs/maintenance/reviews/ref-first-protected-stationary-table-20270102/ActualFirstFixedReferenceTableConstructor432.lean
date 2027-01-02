import ActualFirstFixedReferenceGraphReentry432
import ActualCanonicalFullPredictorPatchJan02
import Step05ActualFirstSharedMeasuredReferenceTable432

/-! Source-level literal deterministic first table constructor.
The canonical patch functions are the companion construction lane's
actual finite geometry.  hFlatCopy is the exact identity-field
signed pullback of the existing physical ReferenceUcopy; it is
not a measured-table/gap hypothesis.  The latter definition's
implementation is not available in this local source snapshot.
Full native re-elaboration not asserted. -/
noncomputable section
namespace Step17Source.Occupied.Marked.FixedReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851

variable {N M:ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩

variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutN:Paper.Lattice N)

def actualFixedReferenceSharedSite432 :
    ActualFirstSharedProtectedSiteTable432 N M step.L step.J
      (I:=FixedRefIndex432 step) where
  periodFit := hNM
  lift := canonicalPatchLift step.L step.J
  r0 := canonicalPatchRoot step.L step.J
  member := canonicalPatchMember step.L step.J
  rootLift := canonicalPatchRoot_lift step.L step.J
  memberLift := canonicalPatchMember_lift step.L step.J
  order := fun _=> Equiv.refl _
  z := fun _=>0

/-- All true physical sites and all channels, no selected active
mask, no per-bond fallback.  All copied flat gauge links are
identity under the exact signed positive/reversed link pullback;
hFlatCopy names only that literal source identity.  Zero flat
frame Y uses the actual objective minimum theorem. -/
def actualFixedReferenceTableFromCanonical432
    (hFlatCopy:∀h:ActualFirstSignedChannel432,
      actualFirstReferenceUcopy432 N (cutN+1) (Paper.trivialField (N*2)) h =
        Paper.trivialField (N*2)) :
    ActualFixedStationaryReferenceTable432 (N:=N)(M:=M) step hNM cutN where
  table :=
    actualFirstSharedMeasuredReferenceTable432 step hNM cutN (cutN+1)
      (Paper.trivialField (N*2))
      (fun _=>actualFixedReferenceSharedSite432 (N:=N)(M:=M) step hNM)
      (by
        intro h y
        rw [hFlatCopy h,actualFirstFlatMIDCopy432]
        apply actualFirstFlatFrameYZero432
        intro o
        norm_num [actualOrderedFrameTable])
  lift_eq := by intro h b; rfl
  root_eq := by intro h b; rfl
  flatL := by intro h b; rfl
  flatR := by intro h b; rfl

end Step17Source.Occupied.Marked.FixedReferenceFirst
