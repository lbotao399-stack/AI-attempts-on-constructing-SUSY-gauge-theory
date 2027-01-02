import ActualOldNativeAffineSignedWeakGauge432
import ActualOldNativeSignedParentMetric432
import ActualOldNativeWeakPhysicalGeometry432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualReplicaPlaquette851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem actualOldNativeSignedStoredPredecessorRadius432(h:ActualOldNativeAffineChannel432)
    (e:Link M.val):
    nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))
      (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)≤1:=by
  by_cases hh:h.2 e.2=true
  · simp [actualOldNativeAffineSignedStored432,hh,nativeSupSelf]
  · have hf:h.2 e.2=false:=Bool.eq_false_iff.mpr hh
    simpa [actualOldNativeAffineSignedStored432,hf,endSigned,stepEnd] using
      actualOldNativeWeakEndpointRadius432 (actualOldNativeAffineSignedSite432 h e.1) [.inr (h.1 e.2)]

end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedStoredPredecessorRadius432
