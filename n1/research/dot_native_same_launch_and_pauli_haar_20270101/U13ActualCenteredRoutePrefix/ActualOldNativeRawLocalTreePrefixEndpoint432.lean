import ActualOldNativeRawLocalTreeReplicaOne432
import ActualOldNativeOrderedTreePrefixExact432

/-! Exact prefix endpoints in the original centered forest. The prefix
retains the same cell's root and native order, not merely the same
torus endpoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualReplicaParent851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldRawLocalPrefixRoot432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(x:Site N.val)(p q:List Step)
    (h:actualOldNativeRawLocalTreeRoute432 step.L tag x=p++q):
    actualOldNativeCenteredRoot432 step.L step.hL hn (endSigned (actualOldNativeCenteredRoot432 step.L step.hL hn x) p)
      =actualOldNativeCenteredRoot432 step.L step.hL hn x:=by
  exact congrArg (fineCenter step.L step.hL hn) (actualOldRawLocalCenteredTreePrefixParent432 step hn tag x p q h)

theorem actualOldRawLocalPrefixOffset432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(x:Site N.val)(p q:List Step)
    (h:actualOldNativeRawLocalTreeRoute432 step.L tag x=p++q):
    actualOldNativeCenteredOffset432 step.L (endSigned (actualOldNativeCenteredRoot432 step.L step.hL hn x) p)
      =signedNet p:=by
  funext j
  let y:=endSigned (actualOldNativeCenteredRoot432 step.L step.hL hn x) p
  have h1:=actualOldNativeRootOffset432 step.L step.hL hn y j
  have hr:=actualOldRawLocalPrefixRoot432 step hn tag x p q h
  change actualOldNativeCenteredRoot432 step.L step.hL hn y=_ at hr
  rw [hr] at h1
  have h2:=actualOldNativeCoordEndSigned432 (actualOldNativeCenteredRoot432 step.L step.hL hn x) p j
  change actualOldNativeCoord432 y j=_ at h2
  rw [h2] at h1
  have hm:(actualOldNativeCenteredOffset432 step.L y j:ZMod N.val)=(signedNet p j:ZMod N.val):=add_left_cancel h1
  have hd:((N.val:ℤ))∣signedNet p j-actualOldNativeCenteredOffset432 step.L y j:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hm
  have hp:=actualOldRawLocalOrderedRoutePrefixNet432 (tag (physicalParent step.L x))
    (actualOldNativeCenteredOffset432 step.L x) p q h j
  have hx:=actualOldRawLocalOffsetCenteredBounds432 step.L step.hL x j
  have hy:=actualOldRawLocalOffsetCenteredBounds432 step.L step.hL y j
  have hc:((step.L-1)/2:ℕ)<step.L:=by have hh:=step.hL;omega
  have hlN:step.L≤N.val:=by
    rw [hn]
    exact Nat.le_mul_of_pos_right _ M.pos
  have hpb:0≤signedNet p j+(((step.L-1)/2:ℕ):ℤ) ∧
      signedNet p j+(((step.L-1)/2:ℕ):ℤ)<(step.L:ℤ):=by
    by_cases hz:0≤actualOldNativeCenteredOffset432 step.L x j
    · rw [min_eq_left hz,max_eq_right hz] at hp
      omega
    · have hz':actualOldNativeCenteredOffset432 step.L x j≤0:=le_of_not_ge hz
      rw [min_eq_right hz',max_eq_left hz'] at hp
      omega
  have hab:(signedNet p j-actualOldNativeCenteredOffset432 step.L y j).natAbs<(N.val:ℤ).natAbs:=by
    have ha:-(N.val:ℤ)<signedNet p j-actualOldNativeCenteredOffset432 step.L y j:=by omega
    have hb:signedNet p j-actualOldNativeCenteredOffset432 step.L y j<(N.val:ℤ):=by omega
    by_cases h0:0≤signedNet p j-actualOldNativeCenteredOffset432 step.L y j
    · exact Int.natAbs_lt_natAbs_of_nonneg_of_lt h0 hb
    · have hneg:0≤-(signedNet p j-actualOldNativeCenteredOffset432 step.L y j):=by omega
      have hlt:-(signedNet p j-actualOldNativeCenteredOffset432 step.L y j)<(N.val:ℤ):=by omega
      simpa only [Int.natAbs_neg] using Int.natAbs_lt_natAbs_of_nonneg_of_lt hneg hlt
  have hzero:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hab
  change actualOldNativeCenteredOffset432 step.L y j=signedNet p j
  exact (sub_eq_zero.mp hzero).symm

theorem actualOldRawLocalPrefixCanonicalRoute432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(x:Site N.val)(p q:List Step)
    (h:actualOldNativeRawLocalTreeRoute432 step.L tag x=p++q):
    actualOldNativeRawLocalTreeRoute432 step.L tag
      (endSigned (actualOldNativeCenteredRoot432 step.L step.hL hn x) p)=p:=by
  unfold actualOldNativeRawLocalTreeRoute432
  rw [actualOldRawLocalCenteredTreePrefixParent432 step hn tag x p q h,
    actualOldRawLocalPrefixOffset432 step hn tag x p q h]
  exact actualOldRawLocalOrderedRoutePrefixExact432 _ _ p q h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalPrefixRoot432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalPrefixOffset432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalPrefixCanonicalRoute432
