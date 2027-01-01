import ActualOldNativeLocalPatchParentAnchorsRebound432

/-! Exact typed original local row roster, actual registered
positive fine anchors and one true coarse noise parent. Both the
cardinality and parent-distance overlap receipts are constructed;
no detached overlap constant. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {H:Type}[DecidableEq H]
local notation "RType"=>ActualOldIdentityInputRow432 N M H
local instance : DecidableEq RType:=Classical.decEq _

theorem actualOldNativeLocalFinePatchCard432(h0:H)(c:Fin 3)(x:Site N.val)(R:ℕ):
    (actualOldIdentityFinePatchRows432 (M:=M) h0 c (actualOldNativeLocalRegisteredFaceBank432 x R)).card≤
      6*(2*(R+2)+1)^4:=by
  unfold actualOldIdentityFinePatchRows432
  rw [Finset.card_map]
  exact actualOldNativeLocalRegisteredFaceCard432 x R

theorem actualOldNativeLocalCrossingPatchCard432(h0:H)(c:Fin 3)(x:Site N.val)(R:ℕ)(b:Link M.val):
    (actualOldIdentityCrossingPatchRows432 h0 c (actualOldNativeLocalRegisteredFaceBank432 x R) b).card≤
      6*(2*(R+2)+1)^4+1:=by
  unfold actualOldIdentityCrossingPatchRows432
  rw [Finset.card_insert_of_notMem (actualOldIdentityNoiseNotFinePatch432 _ _ _ _)]
  exact Nat.add_le_add_right (actualOldNativeLocalFinePatchCard432 (M:=M) h0 c x R) 1

theorem actualOldNativeLocalInternalRowOverlapAnchor432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (tag:Site M.val→FrameOrder)(e:Link N.val)(h0:H)(c:Fin 3)(R:ℕ)(a:RType)
    (ha:a∈actualOldIdentityFinePatchRows432 h0 c
      (actualOldNativeLocalRegisteredFaceBank432 (actualOldNativeCenteredRoot432 L hL hNM e.1) R)):
    dist (nativeCenteredParent (m:=M.val) L e.1) (actualOldIdentityInputRowAnchor432 L a)≤
      ((4*(L-1):ℕ)+(4*(R+2):ℕ):ℕ):=by
  have h0':=actualOldNativeLocalRootToEdgeParent432 L hL hNM tag e
  have h1:=actualOldNativeLocalFineRowAnchor432 L hNM h0 c _ R a ha
  rw [Nat.cast_add]
  exact (dist_triangle _ (nativeCenteredParent (m:=M.val) L (actualOldNativeCenteredRoot432 L hL hNM e.1)) _).trans
    (add_le_add h0' h1)

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
theorem actualOldNativeLocalCrossingRowOverlapAnchor432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (tag:Site M.val→FrameOrder)(e:Link N.val)(h0:H)(c:Fin 3)(R:ℕ)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRoot:D.rootL=actualOldNativeCenteredRoot432 L hL hNM e.1)
    (a:RType)
    (ha:a∈actualOldIdentityCrossingPatchRows432 h0 c
      (actualOldNativeLocalRegisteredFaceBank432 D.rootL R)
      (physicalParent (m:=M.val) L e.1,e.2)):
    dist (nativeCenteredParent (m:=M.val) L e.1) (actualOldIdentityInputRowAnchor432 L a)≤
      ((4*(L-1):ℕ)+(4*(R+2):ℕ):ℕ):=by
  unfold actualOldIdentityCrossingPatchRows432 at ha
  rcases Finset.mem_insert.mp ha with ha|ha
  · rw [ha]
    change dist (nativeCenteredParent (m:=M.val) L e.1)
      (toNativeSite (physicalParent (m:=M.val) L e.1))≤_
    rw [actualOldNativePhysicalParentToNative432,dist_self]
    positivity
  · have h0':=actualOldNativeLocalRootToEdgeParent432 L hL hNM tag e
    rw [←hRoot] at h0'
    have h1:=actualOldNativeLocalFineRowAnchor432 L hNM h0 c D.rootL R a ha
    rw [Nat.cast_add]
    exact (dist_triangle _ (nativeCenteredParent (m:=M.val) L D.rootL) _).trans (add_le_add h0' h1)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalCrossingPatchCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalInternalRowOverlapAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalCrossingRowOverlapAnchor432
