import ActualOldNativeSignedAffineCoordinates432
import ActualOldNativeWeakPhysicalGeometry432
import ActualOldNativeInnerOwnerExactCore432
import OriginalActualRepairPathCompatibility851
/-! Exact original stored physical signed coarse noise link; reverse
orientation conjugates the inverse of the same relative link, hence
no branch/covariance or raw predictor reindex is required. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
set_option maxHeartbeats 1200000
variable {m:ℕ}[NeZero m]
local instance b1SignedNoiseMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
theorem actualOldNativeSignedNoiseStoredTailNear432(h:ActualOldNativeAffineChannel432)(e:Link m):
    dist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))
      (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)≤1:=by
  by_cases hs:h.2 e.2=true
  · simp [actualOldNativeAffineSignedStored432,hs]
  · have h0:=actualOldNativeWeakEndpointRadius432 (actualOldNativeAffineSignedSite432 h e.1)
      [(.inr (h.1 e.2):Step)]
    change ((nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))
      (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)):ℝ)≤1
    exact_mod_cast (show nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))
      (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)≤1 by
        simpa [actualOldNativeAffineSignedStored432,hs,endSigned,stepEnd] using h0)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedNoiseStoredTailNear432
