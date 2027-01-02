import ActualOldNativeCommonWeakParentReadRadius432
import ActualOldNativeBareCutHullLocalRecovered432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeBareBlockDistLeDistance432(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):
    actualOldNativeBareBlockDist432 x y≤actualOldNativeBareDistance432 x y:=by
  classical
  let d:LiftVector:=fun i=>-((toNativeSite x i-toNativeSite y i).valMinAbs)
  apply Nat.find_min' (existsRadius (toNativeSite x) (toNativeSite y))
  refine ⟨d,?_,?_⟩
  · funext i
    unfold d torusShift
    rw [Int.cast_neg,ZMod.coe_valMinAbs]
    abel
  · intro i
    have h:((toNativeSite x i-toNativeSite y i).valMinAbs).natAbs≤actualOldNativeBareDistance432 x y:=
      Finset.le_sup (f:=fun j:Fin 4=>((toNativeSite x j-toNativeSite y j).valMinAbs).natAbs) (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs]
    dsimp [d]
    rw [Int.natAbs_neg]
    exact_mod_cast h
theorem actualOldNativeBareDistanceEqBlockDist432(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):
    actualOldNativeBareDistance432 x y=actualOldNativeBareBlockDist432 x y:=
  le_antisymm (actualOldNativeBareDistanceLeBlockDist432 x y) (actualOldNativeBareBlockDistLeDistance432 x y)
theorem actualOldNativeLocalPhysicalParentSupReach432(L:ℕ)(hL:0<L)(hn:n=L*m)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):
    nativeSupDist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L y)≤
      actualOldNativeBareBlockDist432 x y/L+1:=by
  classical
  obtain ⟨d,hd,hR⟩:=nativeSupSpec (toNativeSite x) (toNativeSite y)
  obtain ⟨v,hv,hV⟩:=actualOldNativeCommonWeakParentDisplacement432 L hL hn
    (actualOldNativeBareBlockDist432 x y) x y d (fun i=>congrFun hd i) hR
  apply Nat.find_min' (existsRadius _ _)
  exact ⟨v,funext hv,hV⟩
theorem actualOldNativeLocalPhysicalParentReadReach432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p:List Step)(e:Link n)(he:e∈actualRouteReads x p):
    nativeSupDist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L e.1)≤p.length/L+1:=by
  classical
  obtain ⟨d,hd,hD⟩:=actualOldNativeCommonWeakParentReadRadius432 L hL hn x p e he
  apply Nat.find_min' (existsRadius _ _)
  exact ⟨d,funext hd,hD⟩
theorem actualOldNativeLocalPhysicalParentCenter432(L:ℕ)(hL:0<L)(hn:n=L*m)(y:XuGap.ActualFiniteSU2OverlapU01.Site m):
    nativeCenteredParent (m:=m) L (fineCenter L hL hn y)=toNativeSite y:=by
  funext j
  have h:=congrArg (fun z=>toNativeSite z j) (fineCenterParent L hL hn y)
  change toNativeSite (fromNativeSite (nativeCenteredParent L (fineCenter L hL hn y))) j=toNativeSite y j at h
  change ((coord (fromNativeSite (nativeCenteredParent L (fineCenter L hL hn y))) j).val:ZMod m)=toNativeSite y j at h
  rw [fromNativeSiteCoord] at h
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareDistanceEqBlockDist432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalPhysicalParentSupReach432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalPhysicalParentReadReach432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalPhysicalParentCenter432
