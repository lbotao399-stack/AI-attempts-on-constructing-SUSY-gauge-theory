import ActualOldNativeRawWeakSiteParent432

/-! Actual parent projection of a fine rectangular comparison ball
centered at the true coarse root x; the bound charges the genuine
native parent quotient, not a periodically shortened patch route.
The last displayed radius includes the two plaquette margin sites. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site

theorem actualOldNativeFineComparisonBallParent432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q x:RawSite M.val)(D R:ℕ)
    (hx:nativeSupDist (toNativeSite q) (toNativeSite x)≤D)
    (z:RawSite N.val)(hz:nativeSupDist
      (toNativeSite (fineCenter step.L step.hL hNM x)) (toNativeSite z)≤R):
    nativeSupDist (toNativeSite q) (nativeCenteredParent (m:=M.val) step.L z)≤D+R/step.L+1:=by
  have h:=actualOldNativeWeakCenteredParentDist432 step hNM R
    (fineCenter step.L step.hL hNM x) z hz
  rw [actualOldNativeFineCenterParentRead432 step hNM x] at h
  exact (actualOldNativeWeakSupTriangle432 (toNativeSite q) (toNativeSite x)
    (nativeCenteredParent (m:=M.val) step.L z)).trans
    ((add_le_add hx h).trans (by omega))

theorem actualOldNativeFinePlaquetteComparisonParentBall432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q x:RawSite M.val)(D K:ℕ)
    (hx:nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2)
    (z:RawSite N.val)(hz:nativeSupDist
      (toNativeSite (fineCenter step.L step.hL hNM x)) (toNativeSite z)≤2*step.L+2*K+4):
    nativeSupDist (toNativeSite q) (nativeCenteredParent (m:=M.val) step.L z)≤
      D+3+(2*step.L+2*K+4)/step.L:=by
  exact (actualOldNativeFineComparisonBallParent432 step hNM q x (D+2)
    (2*step.L+2*K+4) hx z hz).trans (by omega)

theorem actualOldNativeFinePlaquetteComparisonPhysicalParentBall432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q x:RawSite M.val)(D K:ℕ)
    (hx:nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2)
    (z:RawSite N.val)(hz:nativeSupDist
      (toNativeSite (fineCenter step.L step.hL hNM x)) (toNativeSite z)≤2*step.L+2*K+4):
    nativeSupDist (toNativeSite q) (toNativeSite (physicalParent (m:=M.val) step.L z))≤
      D+3+(2*step.L+2*K+4)/step.L:=by
  have hp:toNativeSite (physicalParent (m:=M.val) step.L z)=nativeCenteredParent step.L z:=by
    funext i
    exact fromNativeSiteCoord _ i
  rw [hp]
  exact actualOldNativeFinePlaquetteComparisonParentBall432 step hNM q x D K hx z hz

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFinePlaquetteComparisonParentBall432

#print axioms Step17Source.Occupied.Marked.actualOldNativeFinePlaquetteComparisonPhysicalParentBall432
