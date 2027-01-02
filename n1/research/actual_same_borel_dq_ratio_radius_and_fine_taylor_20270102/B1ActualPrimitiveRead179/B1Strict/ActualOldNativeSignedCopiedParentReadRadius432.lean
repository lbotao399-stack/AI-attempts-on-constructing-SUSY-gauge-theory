import ActualOldNativeSignedValueReadRadius432
import ActualOldNativeSharedRawFullReadRadius432
/-! True signed copied field read radius when the original raw
all-branch register already has a centered parent radius. Exact odd-L
centered quotient equivariance, original signed stored predecessor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {N M:ℕ+}
local instance b1SignedParentReadN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1SignedParentReadM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1SignedParentReadMetricN:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
local instance b1SignedParentReadMetricM:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeSignedCopiedParentReadRadius432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)
    (h:H)(x:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(e:Link N.val)(D:ℕ)
    (hD:nativeSupDist (toNativeSite x) (nativeCenteredParent (m:=M.val) step.L e.1)≤D):
    dist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h e).1))≤(D:ℝ)+2:=by
  have hpa(z:XuGap.ActualFiniteSU2OverlapU01.Site N.val):toNativeSite (physicalParent (m:=M.val) step.L z)=nativeCenteredParent step.L z:=by
    funext i;exact fromNativeSiteCoord _ i
  have hh:nativeSupDist (toNativeSite x) (toNativeSite (physicalParent (m:=M.val) step.L e.1))≤D:=by rw [hpa];exact hD
  have h1:dist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h e.1)))≤(D:ℝ):=by
    rw [actualOldNativeAffineSignedCenteredParent432 step.L hOdd step.hL hNM]
    change (nativeSupDist _ _:ℝ)≤_
    exact_mod_cast (actualOldNativeAffineSignedSupDistLe432 h x (physicalParent (m:=M.val) step.L e.1)).trans hh
  have htail:=actualOldNativeSignedNoiseStoredTailNear432 (m:=N.val) h e
  have ht:nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1)) (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)≤1:=by
    change (nativeSupDist _ _:ℝ)≤1 at htail
    exact_mod_cast htail
  have hp:=actualOldNativeParentSupDist432 (m:=M.val) step.L step.hL hNM
    (actualOldNativeAffineSignedSite432 h e.1) (actualOldNativeAffineSignedStored432 h e).1
  have h2:dist (toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h e.1)))
      (toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h e).1))≤2:=by
    rw [hpa,hpa]
    change (nativeSupDist _ _:ℝ)≤2
    exact_mod_cast (hp.trans ((Nat.add_le_add_right (Nat.div_le_div_right ht) 1).trans (by
      have hd:=Nat.div_le_self 1 step.L;omega)))
  exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCopiedParentReadRadius432
