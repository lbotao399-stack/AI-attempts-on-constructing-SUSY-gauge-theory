import ActualOldNativePositiveLocalFaceBankRebound432

/-! Actual old physical local patch reaches every true tree and
protected reference read, from the same left root. Radius is the
literal finite D site-lift/pair max plus centered-tree length; no
arbitrary local lift or face-read witness remains. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaPlaquette851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeTreeSiteReach432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)(x:Site N.val):
    actualOldNativeReach432 (actualOldNativeCenteredRoot432 L hL hNM x) x (4*(L-1)):=
  ⟨actualOldNativeTreeRoute432 L tag x,actualOldNativeTreeRouteLen432 L hL tag x,
    actualOldNativeTreeRouteEnd432 L hL hNM tag x⟩

theorem actualOldNativeTreeReadReach432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)(x:Site N.val)(f:Link N.val)
    (hf:f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM x) (actualOldNativeTreeRoute432 L tag x)):
    actualOldNativeReach432 (actualOldNativeCenteredRoot432 L hL hNM x) f.1 (4*(L-1))∧
    actualOldNativeReach432 (actualOldNativeCenteredRoot432 L hL hNM x) (advance f.1 f.2) (4*(L-1)):=by
  have h:=actualOldNativeReadEndpointsReach432 _ _ _ hf
  have hp:=actualOldNativeTreeRouteLen432 L hL tag x
  exact ⟨actualOldNativeReachMonotone432 _ _ _ _ h.1 hp,actualOldNativeReachMonotone432 _ _ _ _ h.2 hp⟩

theorem actualOldNativeInternalPatchReach432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)(e f:Link N.val)
    (hParent:physicalParent (m:=M.val) L e.1=physicalParent L (advance e.1 e.2))
    (hf:f=e∨f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1) (actualOldNativeTreeRoute432 L tag e.1)∨
      f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)) (actualOldNativeTreeRoute432 L tag (advance e.1 e.2))):
    actualOldNativeReach432 (actualOldNativeCenteredRoot432 L hL hNM e.1) f.1 (4*(L-1))∧
    actualOldNativeReach432 (actualOldNativeCenteredRoot432 L hL hNM e.1) (advance f.1 f.2) (4*(L-1)):=by
  have hr:actualOldNativeCenteredRoot432 L hL hNM e.1=
    actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2):=by
    unfold actualOldNativeCenteredRoot432
    rw [hParent]
  rcases hf with h|h|h
  · subst f
    exact ⟨actualOldNativeTreeSiteReach432 L hL hNM tag e.1,
      hr.symm ▸ actualOldNativeTreeSiteReach432 L hL hNM tag (advance e.1 e.2)⟩
  · exact actualOldNativeTreeReadReach432 L hL hNM tag e.1 f h
  · rw [hr]
    exact actualOldNativeTreeReadReach432 L hL hNM tag (advance e.1 e.2) f h

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
def actualOldRecordTreePatchRadius432 {L:ℕ}(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):ℕ:=
  L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D+4*(L-1)

theorem actualOldNativeRecordCrossingPatchReach432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(e f:Link N.val)
    (hRootL:D.rootL=actualOldNativeCenteredRoot432 L hL hNM e.1)
    (hRootR:D.rootR=actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
    (hf:f=e∨f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1) (actualOldNativeTreeRoute432 L tag e.1)∨
      f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)) (actualOldNativeTreeRoute432 L tag (advance e.1 e.2))∨
      f∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis):
    actualOldNativeReach432 D.rootL f.1 (actualOldRecordTreePatchRadius432 D)∧
    actualOldNativeReach432 D.rootL (advance f.1 f.2) (actualOldRecordTreePatchRadius432 D):=by
  let B:=actualOldRecordTreePatchRadius432 D
  have h1:4*(L-1)≤B:=by dsimp [B,actualOldRecordTreePatchRadius432]; omega
  have h2:L+4*(L-1)≤B:=by dsimp [B,actualOldRecordTreePatchRadius432]; omega
  have h3:L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D≤B:=by dsimp [B,actualOldRecordTreePatchRadius432]; omega
  have hRoot:actualOldNativeReach432 D.rootL D.rootR L:=⟨List.replicate L (.inl D.axis),by simp,D.rootSpacing⟩
  rcases hf with h|h|h|h
  · subst f
    have ha:=actualOldNativeTreeSiteReach432 L hL hNM tag e.1
    have hb:=actualOldNativeTreeSiteReach432 L hL hNM tag (advance e.1 e.2)
    rw [←hRootL] at ha
    rw [←hRootR] at hb
    exact ⟨actualOldNativeReachMonotone432 _ _ _ _ ha h1,
      actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeReachTrans432 _ _ _ _ _ hRoot hb) h2⟩
  · have ha:=actualOldNativeTreeReadReach432 L hL hNM tag e.1 f h
    rw [←hRootL] at ha
    exact ⟨actualOldNativeReachMonotone432 _ _ _ _ ha.1 h1,actualOldNativeReachMonotone432 _ _ _ _ ha.2 h1⟩
  · have hb:=actualOldNativeTreeReadReach432 L hL hNM tag (advance e.1 e.2) f h
    rw [←hRootR] at hb
    exact ⟨actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeReachTrans432 _ _ _ _ _ hRoot hb.1) h2,
      actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeReachTrans432 _ _ _ _ _ hRoot hb.2) h2⟩
  · have ha:=actualOldNativeProtectedRecordReadReach432 D f h
    exact ⟨actualOldNativeReachMonotone432 _ _ _ _ ha.1 h3,actualOldNativeReachMonotone432 _ _ _ _ ha.2 h3⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInternalPatchReach432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRecordCrossingPatchReach432
