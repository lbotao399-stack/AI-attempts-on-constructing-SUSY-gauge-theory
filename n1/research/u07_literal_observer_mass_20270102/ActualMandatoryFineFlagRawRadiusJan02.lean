import ActualOldNativeParentPathLipschitz432
import ActualOldIncomingRawFlagBadMeasurable432
import ActualOldReverseRawPredictorCompleteRead432
import OriginalActualGeneratedSeedGeometry851
import ActualOldOwnerProfileFactors432

/-! Physical fine-face and q incidence bound for the ACTUAL
required H300 profile raw tests. Both mask-negative and
positive face arguments retained. Parent metric is native
centered; a face contributes only one original chart owner.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualChosenSeedSector851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (L:ℕ)(hn:n=L*m)
local notation "p" x=>nativeCenteredParent (m:=m) L x

private theorem actualFineFaceCornerParentRadiusJan02(x u:Site n)(i j:Fin 4)
    (hu:u∈({x,advance x i,advance x j,advance (advance x i) j}:Finset (Site n))):
    dist (p x) (p u)≤2:=by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with h|h|h|h
  · rw [h,dist_self];norm_num
  · rw [h]
    exact (actualOldNativeParentAdvanceDist432 L hn x i).trans (by norm_num)
  · rw [h]
    exact (actualOldNativeParentAdvanceDist432 L hn x j).trans (by norm_num)
  · rw [h]
    exact (dist_triangle (p x) (p (advance x i)) _).trans (by
      linarith [actualOldNativeParentAdvanceDist432 L hn x i,
        actualOldNativeParentAdvanceDist432 L hn (advance x i) j])

private theorem actualFineFaceRawBaseParentRadiusJan02(x:Site n)(i j:Fin 4)(e:Link n)
    (he:e∈rawFacePhysicalReads432 (x,i,j)):
    dist (p x) (p e.1)≤1:=by
  simp only [rawFacePhysicalReads432,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with h|h|h|h
  · rw [h,dist_self];norm_num
  · rw [h];exact actualOldNativeParentAdvanceDist432 L hn x i
  · rw [h];exact actualOldNativeParentAdvanceDist432 L hn x j
  · rw [h,dist_self];norm_num

/-- Raw complete face base to ANY actual physical corner
anchor (including the corner causing mandatory selection)
is within 3 native parent-distance units. -/
theorem actualFineFaceRawToCornerParentRadiusJan02(x u:Site n)(i j:Fin 4)(e:Link n)
    (hu:u∈({x,advance x i,advance x j,advance (advance x i) j}:Finset (Site n)))
    (he:e∈rawFacePhysicalReads432 (x,i,j)):
    dist (p u) (p e.1)≤3:=by
  exact (dist_triangle (p u) (p x) _).trans (by
    have h:=actualFineFaceCornerParentRadiusJan02 L hn x u i j hu
    rw [dist_comm] at h
    linarith [actualFineFaceRawBaseParentRadiusJan02 L hn x i j e he])

/-- True q flag reads every incident physical plaquette.
Their actual stored base parent lies within 3 of q's own
only physical anchor. No independent all-torus read. -/
theorem actualIncomingFlagRawParentRadiusJan02(x:Site n)(e:Link n)
    (he:e∈actualOldIncomingFlagCompleteReads432 x):
    dist (p x) (p e.1)≤3:=by
  classical
  unfold actualOldIncomingFlagCompleteReads432 at he
  obtain ⟨f,hf,he⟩:=Finset.mem_biUnion.mp he
  exact actualFineFaceRawToCornerParentRadiusJan02 L hn f.1 x
    (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) e
    (by simpa [actualOldIncomingFaceVertices432] using (Finset.mem_filter.mp hf).2)
    (by simpa [actualOldIncomingFaceLinks432,rawFacePhysicalReads432] using he)

end
end Step17Source.Occupied.Marked
