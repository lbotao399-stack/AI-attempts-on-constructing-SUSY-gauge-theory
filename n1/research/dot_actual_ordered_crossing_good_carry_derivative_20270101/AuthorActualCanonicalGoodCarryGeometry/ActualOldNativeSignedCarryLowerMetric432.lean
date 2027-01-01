import ActualOldNativeAffineSignedPlaquetteChord432
import ActualOldNativeSignedParentMetric432
import ActualOldNativeWeakPhysicalGeometry432
/-! Actual signed face positive-lower corner is at most two physical
coarse steps from the signed input origin. Together with exact signed
periodic sup-distance transfer this supplies the original no-Bad
ball for every fixed geometric carry/relaxed-selector face. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
variable {m:ℕ}[NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeSignedCarryLowerRadius432(h:H)(x:XuGap.ActualFiniteSU2OverlapU01.Site m)(i j:Fin 4):
    nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (actualOldNativeAffineSignedLower432 h x i j))≤2:=by
  let y:=actualOldNativeAffineSignedSite432 h x
  let p:List Step:=(if h.2 i then [] else [.inr (h.1 i)])++
    (if h.2 j then [] else [.inr (h.1 j)])
  have he:endSigned y p=actualOldNativeAffineSignedLower432 h x i j:=by
    by_cases hi:h.2 i=true <;> by_cases hj:h.2 j=true <;>
      simp [p,y,actualOldNativeAffineSignedLower432,hi,hj,endSigned,stepEnd]
  have hl:p.length≤2:=by
    by_cases hi:h.2 i=true <;> by_cases hj:h.2 j=true <;> simp [p,hi,hj]
  rw [←he]
  exact (actualOldNativeWeakEndpointRadius432 y p).trans hl

theorem actualOldNativeSignedCarryLowerMetric432(h:H)(x y:XuGap.ActualFiniteSU2OverlapU01.Site m)(i j:Fin 4):
    dist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (actualOldNativeAffineSignedLower432 h y i j))≤
      dist (toNativeSite x) (toNativeSite y)+2:=by
  let z:=toNativeSite (actualOldNativeAffineSignedSite432 h y)
  calc
    _≤dist (toNativeSite (actualOldNativeAffineSignedSite432 h x)) z+
        dist z (toNativeSite (actualOldNativeAffineSignedLower432 h y i j)):=dist_triangle _ _ _
    _≤dist (toNativeSite x) (toNativeSite y)+2:=by
      apply add_le_add
      · change (nativeSupDist _ _:ℝ)≤(nativeSupDist _ _:ℝ)
        exact_mod_cast actualOldNativeAffineSignedSupDistLe432 h x y
      · change (nativeSupDist _ _:ℝ)≤2
        exact_mod_cast actualOldNativeSignedCarryLowerRadius432 h y i j
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCarryLowerRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCarryLowerMetric432
