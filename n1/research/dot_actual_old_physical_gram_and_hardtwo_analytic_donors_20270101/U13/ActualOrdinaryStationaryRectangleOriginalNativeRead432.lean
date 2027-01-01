import ActualOrdinaryA0NativeStationaryRectanglePathRead432
import ActualOrdinaryNativeStationaryRectangleOccurrenceCount432
import ActualOldRegisteredMfNativeCompleteReads432
import ActualOrdinaryPhysicalPairOccurrence432
import ActualOrderedStationaryFrameTable432

/-! Exact original stationary rectangle / all-order frame source
re-entry. Source-only: the old original Paper predictor modules
and full grouped physical row dependencies are not in the strict
replay DAG. Native rectangle/path/occurrence geometry is proven
separately. No moving raw sampled-chart replacement. Immutable
original rectangle blob35468ac961ea78b5ad4eabfc19f319f138100110,
ordered frame blob27001cc70fc4d4f6d074a3fa3147b59f3ce4d1d0,
original pure pair geometry blobs3718ff17aac4bf36fd0dea5c813d5a6c4e00efae
and caeefde0b504be0fe3d3c5c9412ae8afdd32c661. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section

variable (step:ActualOrdinaryHistoryStep)
local notation "Rect"=>ActualOrdinaryStationaryRectangle432 step
local notation "nativeRect"=>ActualA0NativeStationaryRectangle432 step

theorem actualOldStationaryOriginalRadiusNative432:
    actualOrdinaryStationaryPatchRadius432 step=actualA0NativeStationaryPatchRadius432 step:=rfl

theorem actualOldStationaryOriginalRectangleLiftNative432(x:Rect):
    actualOrdinaryStationaryRectangleLift432 step x=
      actualA0NativeStationaryRectangleLift432 step x:=rfl

theorem actualOldStationaryOriginalRectangleRootNative432:
    actualOrdinaryStationaryRectangleRoot432 step=actualA0NativeStationaryRectangleRoot432 step:=rfl

theorem actualOldStationaryOriginalDrawNative432(d:ActualFirstVariableOffsetChoice step.L step.J):
    actualFirstVariableOffset step.L step.J d=actualA0NativeStationaryDrawOffset432 step d:=rfl

theorem actualOldStationaryOriginalOrderedRouteNative432(σ:FrameOrder)(z:LiftVector):
    actualOrderedLiftRoute σ z=actualA0NativeStationaryOrderedRoute432 σ z:=rfl

variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (root:Site N.val)

local notation "T" σ=>actualOrderedFrameTable root (actualOrdinaryStationaryRectangleLift432 step) σ

/-- Actual original frame site really is the native point of
this same lifted stationary rectangle, no shortest displacement. -/
theorem actualOldStationaryOriginalFrameSiteNative432(σ:FrameOrder)(x:Rect):
    (T σ).site x=
      actualA0OriginalNativeSiteOfCoord432
        (actualA0NativeStationaryRectanglePoint432 step (actualA0OriginalNativeSiteCoord432 root) x):=by
  change endSigned root (canonicalRoute (actualOrdinaryStationaryRectangleLift432 step x))=_
  rw [←actualA0OriginalNativeSiteCoordInv432 (endSigned root _)]
  congr 1
  funext k
  rw [actualA0OriginalNativeSignedEndCoord432,canonicalRoute_net]
  rfl

/-- Actual all-order pair read is the exact actual native
stored-read list in its original order, not merely a set cap. -/
theorem actualOldStationaryOriginalFramePairReadsNative432
    (σ π:FrameOrder)(x u:Rect):
    actualRouteReads ((T σ).site x) ((T σ).pair x u π)=
      actualA0NativeStationaryRectanglePairReads432 step (actualA0OriginalNativeSiteCoord432 root) π x u:=by
  rw [actualOldStationaryOriginalFrameSiteNative432 step root σ x]
  rw [actualOldRegisteredA0OriginalPathReadsEq432]
  rfl

theorem actualOldStationaryOriginalFramePairReadsLength432
    (σ π:FrameOrder)(x u:Rect):
    (actualRouteReads ((T σ).site x) ((T σ).pair x u π)).length≤
      8*actualOrdinaryStationaryPatchRadius432 step:=by
  rw [actualOldStationaryOriginalFramePairReadsNative432]
  exact actualA0NativeStationaryRectanglePairReadLength432 step _ π x u

theorem actualOldStationaryOriginalFramePreliminaryReadsLength432
    (σ:FrameOrder)(x:Rect):
    (actualRouteReads root ((T σ).preliminary x)).length≤
      4*actualOrdinaryStationaryPatchRadius432 step:=by
  rw [actualOldRegisteredA0OriginalPathReadsEq432,actualA0OriginalNativeRouteReadLength432]
  exact actualA0NativeStationaryRectangleRootRouteLength432 step σ x

/-- Strict physical period delay prevents two distinct actual
lifted rectangle points from giving the same native physical
frame site. It is not assumed at arbitrary physical N. -/
theorem actualOldStationaryOriginalFrameSiteInj432(σ:FrameOrder)
    (hPeriod:2*actualOrdinaryStationaryPatchRadius432 step<N.val):
    Function.Injective (T σ).site:=by
  intro x y h
  rw [actualOldStationaryOriginalFrameSiteNative432,actualOldStationaryOriginalFrameSiteNative432] at h
  have he:=congrArg actualA0OriginalNativeSiteCoord432 h
  simp only [actualA0OriginalNativeCoordSite432] at he
  exact actualA0NativeStationaryRectanglePointInj432 step _ hPeriod he

/-- Pure lifted occurrence type of the original exact pair
segment is definitionally the native rechecked occurrence type.
Fintype cardinal is independent of its chosen finite instance. -/
theorem actualOldStationaryOriginalLiftedOccurrenceCountNative432
    (n:ℕ)(π:FrameOrder)(i:Fin 4)(e:ActualStationaryRectPoint432 n):
    Fintype.card (ActualRectStoredEdgeHit432 n π i e)≤n^5:=by
  let u:ActualRectStoredEdgeHit432 n π i e≃
    NativeRectOccurrence.ActualRectStoredEdgeHit432 n π i e:=Equiv.refl _
  rw [Fintype.card_congr u]
  exact NativeRectOccurrence.actualRectStoredEdgeHitCount432 n π i e

end
end Step17Source.Occupied.Marked
