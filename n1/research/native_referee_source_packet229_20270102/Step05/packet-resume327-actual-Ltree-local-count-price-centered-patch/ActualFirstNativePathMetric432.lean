import ActualFirstNativeSignedRawReach432
import Step05ActualNativeRectangularWeightedAdd432

/-! Actual centered periodic physical sup metric on the same raw
native coordinate lattice. A literal ordered route of length n gives
that distance bound by its integer signed net. No shorter path or
volume-dependent estimate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance actualFirstNativeRawMetricInst432:PseudoMetricSpace (NativeSite n):=nativeCoarseMetric n

theorem actualFirstNativePathMetric432(x:Site n)(p:List Step):
    dist (toNativeSite x) (toNativeSite (endSigned x p))≤(p.length:ℝ):=by
  classical
  change (XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite x) (toNativeSite (endSigned x p)):ℝ)≤_
  exact_mod_cast (show XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite x) (toNativeSite (endSigned x p))≤p.length from by
    apply Nat.find_min' (XuGap.ActualNativeFaceSelectorBall851.existsRadius (toNativeSite x) _)
    refine ⟨signedNet p,?_,fun j=>actualFirstSignedNetLength432 p j⟩
    funext j
    have hh:=actualA0OriginalNativeSignedEndCoord432 x p j
    change (toNativeSite x j+(signedNet p j:ZMod n))=toNativeSite (endSigned x p) j
    have he(y:Site n):toNativeSite y j=actualA0OriginalNativeSiteCoord432 y j:=by
      unfold toNativeSite actualA0OriginalNativeSiteCoord432
      exact (finEquiv_cast _).symm
    rw [he,he]
    exact hh.symm)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativePathMetric432
