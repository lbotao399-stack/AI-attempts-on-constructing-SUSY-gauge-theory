import ActualOldNativeRegisteredCarryValueLocal432
import ActualOldNativeSignedValueReadRadius432
/-! Literal actual primary/secondary/carry read radii on native site
geometry, not numerical coefficient supports. Every true path with
physical cutoff, reached face and retained local selector face read. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable {n:ℕ}[NeZero n]
local instance b1ValueReadRadiusMetric:PseudoMetricSpace (NativeSite n):=nativeCoarseMetric n

theorem actualOldNativeRegisteredFaceValueReadRadius432(f:RegisteredFace n)(l:Link n)
    (hl:l∈actualOldNativeRegisteredFaceValueReads432 f):nativeSupDist (toNativeSite f.1) (toNativeSite l.1)≤1:=by
  let x:=f.1
  let i:=orderedFaceAxis f.2 0
  let j:=orderedFaceAxis f.2 1
  change l∈actualOldNativeRawFaceStoredReads432 x i j at hl
  unfold actualOldNativeRawFaceStoredReads432 at hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl
  · rw [nativeSupSelf];omega
  · simpa [x,endSigned,stepEnd] using actualOldNativeWeakEndpointRadius432 x [(.inl i:Step)]
  · simpa [x,endSigned,stepEnd] using actualOldNativeWeakEndpointRadius432 x [(.inl j:Step)]
  · rw [nativeSupSelf];omega

theorem actualOldNativeCutCanonicalPathReadRadius432(R:ℕ)(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(l:Link n)
    (hl:l∈actualOldNativeCutCanonicalPathReads432 R x):nativeSupDist (toNativeSite x) (toNativeSite l.1)≤R:=by
  classical
  obtain ⟨u,_,hu⟩:=Finset.mem_biUnion.mp hl
  dsimp only at hu
  split at hu
  · rename_i hp
    exact (actualOldNativeWeakReadRadius432 x _ l (List.mem_toFinset.mp hu)).trans hp
  · simp at hu

theorem actualOldNativeCutMixedPathReadRadius432(step:ActualOrdinaryHistoryStep)(R:ℕ)(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(l:Link n)
    (hl:l∈actualOldNativeCutMixedPathReads432 step R x):nativeSupDist (toNativeSite x) (toNativeSite l.1)≤R:=by
  classical
  obtain ⟨u,_,hu⟩:=Finset.mem_biUnion.mp hl
  dsimp only at hu
  split at hu
  · rename_i hp
    exact (actualOldNativeWeakReadRadius432 x _ l (List.mem_toFinset.mp hu)).trans hp
  · simp at hu

theorem actualOldNativeCutReachedSiteRadius432(R:ℕ)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n)(hy:y∈actualOldNativeCutReachedSites432 R x):
    nativeSupDist (toNativeSite x) (toNativeSite y)≤R:=by
  classical
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hy
  exact (actualOldNativeWeakEndpointRadius432 x _).trans (Finset.mem_filter.mp hu).2

theorem actualOldNativeRegisteredSecondaryReadRadius432(R:ℕ)(f:RegisteredFace n)(l:Link n)
    (hl:l∈actualOldNativeRegisteredSecondaryReadSet432 R f):nativeSupDist (toNativeSite f.1) (toNativeSite l.1)≤R+1:=by
  classical
  rcases Finset.mem_union.mp hl with hl|hl
  · rcases Finset.mem_union.mp hl with hl|hl
    · exact (actualOldNativeRegisteredFaceValueReadRadius432 f l hl).trans (by omega)
    · exact (actualOldNativeCutCanonicalPathReadRadius432 R f.1 l hl).trans (by omega)
  · obtain ⟨q,hq,hl⟩:=Finset.mem_biUnion.mp hl
    have ht:=dist_triangle (toNativeSite f.1) (toNativeSite q.1) (toNativeSite l.1)
    change (nativeSupDist _ _:ℝ)≤(nativeSupDist _ _:ℝ)+(nativeSupDist _ _:ℝ) at ht
    have htN:nativeSupDist (toNativeSite f.1) (toNativeSite l.1)≤nativeSupDist (toNativeSite f.1) (toNativeSite q.1)+nativeSupDist (toNativeSite q.1) (toNativeSite l.1):=by exact_mod_cast ht
    exact htN.trans (Nat.add_le_add
      (actualOldNativeCutReachedSiteRadius432 R f.1 q.1 (Finset.mem_filter.mp hq).2)
      (actualOldNativeRegisteredFaceValueReadRadius432 q l hl))

theorem actualOldNativeRegisteredSelectorReadRadius432(Ds:ℝ)(f:RegisteredFace n)(l:Link n)
    (hl:l∈actualOldNativeRegisteredSelectorReadSet432 Ds f):dist (toNativeSite f.1) (toNativeSite l.1)≤Ds+1:=by
  classical
  obtain ⟨q,hq,hl⟩:=Finset.mem_biUnion.mp hl
  have hq':dist (toNativeSite q.1) (toNativeSite f.1)≤Ds:=by
    change (nativeSupDist _ _:ℝ)≤Ds
    exact (Finset.mem_filter.mp hq).2
  have he:dist (toNativeSite q.1) (toNativeSite l.1)≤1:=by
    change (nativeSupDist _ _:ℝ)≤1
    exact_mod_cast actualOldNativeRegisteredFaceValueReadRadius432 q l hl
  exact (dist_triangle _ (toNativeSite q.1) _).trans (add_le_add (by simpa [dist_comm] using hq') he)

theorem actualOldNativeRegisteredCarryReadRadius432(step:ActualOrdinaryHistoryStep)(R:ℕ)(Ds:ℝ)(f:RegisteredFace n)(l:Link n)
    (hl:l∈actualOldNativeRegisteredCarryReadSet432 step R Ds f):dist (toNativeSite f.1) (toNativeSite l.1)≤max ((R/step.L:ℕ):ℝ) Ds+1:=by
  rcases Finset.mem_union.mp hl with hl|hl
  · have h:=actualOldNativeRegisteredSecondaryReadRadius432 (R/step.L) f l hl
    change (nativeSupDist _ _:ℝ)≤_
    exact (by exact_mod_cast h : (nativeSupDist _ _:ℝ)≤((R/step.L:ℕ):ℝ)+1).trans (by linarith [le_max_left (((R/step.L:ℕ):ℝ)) Ds])
  · exact (actualOldNativeRegisteredSelectorReadRadius432 Ds f l hl).trans (by linarith [le_max_right (((R/step.L:ℕ):ℝ)) Ds])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFaceValueReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCutCanonicalPathReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCutMixedPathReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCutReachedSiteRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredSecondaryReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredSelectorReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredCarryReadRadius432
