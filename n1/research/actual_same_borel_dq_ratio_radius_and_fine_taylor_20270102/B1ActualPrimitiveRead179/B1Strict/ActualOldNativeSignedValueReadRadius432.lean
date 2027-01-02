import ActualOldNativeCopiedSignedValueRead432
import ActualOldNativeSignedParentMetric432
import ActualOldNativeSignedNoiseStoredTail432
import ActualOldNativeAffineSignedCenteredParent432
import ActualOldNativeWeakCutSupport432
/-! Actual signed copied and coarse stored-read parent-radius price.
Every original stored predecessor is charged once, in its native
signed physical coordinate, not an unsigned wrapped coordinate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
noncomputable section
variable {N M:ℕ+}
local instance b1SignedValueRadiusN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1SignedValueRadiusM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1SignedValueRadiusMetricN:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
local instance b1SignedValueRadiusMetricM:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeSignedStoredReadRadius432 {n:ℕ}[NeZero n](h:H)(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(e:Link n)(R:ℕ)
    (hR:nativeSupDist (toNativeSite x) (toNativeSite e.1)≤R):
    nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)≤R+1:=by
  letI:PseudoMetricSpace (NativeSite n):=nativeCoarseMetric n
  have h1:=actualOldNativeAffineSignedSupDistLe432 h x e.1
  have h2:=actualOldNativeSignedNoiseStoredTailNear432 (m:=n) h e
  have h2':nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))
      (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)≤1:=by
    change (nativeSupDist _ _:ℝ)≤1 at h2
    exact_mod_cast h2
  have htri:=dist_triangle (toNativeSite (actualOldNativeAffineSignedSite432 h x))
    (toNativeSite (actualOldNativeAffineSignedSite432 h e.1)) (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)
  change (nativeSupDist _ _:ℝ)≤(nativeSupDist _ _:ℝ)+(nativeSupDist _ _:ℝ) at htri
  have htriN:nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h x)) (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)≤
    nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h x)) (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))+
    nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1)) (toNativeSite (actualOldNativeAffineSignedStored432 h e).1):=by exact_mod_cast htri
  exact htriN.trans (Nat.add_le_add (h1.trans hR) h2')

theorem actualOldNativeSignedCopiedStoredReadRadius432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (h:H)(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(e:Link N.val)(R:ℕ)(hR:nativeSupDist (toNativeSite x) (toNativeSite e.1)≤R):
    dist (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h e).1))≤(R+1:ℝ)/step.L+1:=by
  have h0:=actualOldNativeSignedStoredReadRadius432 h x e R hR
  have h1:=actualOldNativeParentSupDist432 (m:=M.val) step.L step.hL hNM
    (actualOldNativeAffineSignedSite432 h x) (actualOldNativeAffineSignedStored432 h e).1
  have hpar:toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h e).1)=
      nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h e).1:=by
    funext j;exact fromNativeSiteCoord _ j
  rw [hpar]
  change (nativeSupDist _ _:ℝ)≤_
  have hu:nativeSupDist (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
      (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h e).1)≤(R+1)/step.L+1:=
    h1.trans (Nat.add_le_add_right (Nat.div_le_div_right h0) 1)
  have hd:(((R+1)/step.L:ℕ):ℝ)≤((R+1:ℕ):ℝ)/(step.L:ℝ):=by
    apply (le_div_iff₀ (by exact_mod_cast step.hL : 0<(step.L:ℝ))).2
    exact_mod_cast Nat.div_mul_le_self (R+1) step.L
  exact (by exact_mod_cast hu : (nativeSupDist _ _:ℝ)≤(((R+1)/step.L:ℕ):ℝ)+1).trans (by push_cast at hd;linarith)

theorem actualOldNativeSignedCopiedPathReadRadius432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (h:H)(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(p:List Step)(R:ℕ)(hp:p.length≤R)(e:Link N.val)(he:e∈actualRouteReads x p):
    dist (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h e).1))≤(R+1:ℝ)/step.L+1:=
  actualOldNativeSignedCopiedStoredReadRadius432 step hNM h x e R ((actualOldNativeWeakReadRadius432 x p e he).trans hp)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedStoredReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCopiedStoredReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCopiedPathReadRadius432
