import ActualOldNativeLocalColumnBankRebound432

/-! Original actual local row and column anchor metric. All
direct and rooted predictor column reads have bounded true parent
distance from same evaluated local root. This is independent of
volume and does not assume abstract overlap/cardinal witnesses. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualSixPhysicalRows851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {H:Type}[DecidableEq H]
def actualOldIdentityInputRowAnchor432(L:ℕ)(a:ActualOldIdentityInputRow432 N M H):NativeSite M.val:=
  match a.2 with
  | .inl (f,i,c)=>nativeCenteredParent L f.1
  | .inr (b,c)=>toNativeSite b.1

theorem actualOldNativeLocalDirectColAnchor432(L:ℕ)(hNM:N.val=L*M.val)
    (x:Site N.val)(R:ℕ)(q:Link N.val×Fin 3)(hq:q∈actualOldNativeLocalDirectColBank432 x R):
    dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L q.1.1)≤(4*(R+2)+4:ℕ):=
  actualOldNativeParentReachDist432 L hNM x q.1.1 _
    (actualOldNativeLocalDirectLinkReach432 x R q.1 (Finset.mem_product.mp hq).1).1

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
theorem actualOldNativeLocalCrossingColAnchor432(L:ℕ)(hNM:N.val=L*M.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(R:ℕ)(q:Link N.val×Fin 3)
    (hq:q∈actualOldNativeLocalCrossingColBank432 D R):
    dist (nativeCenteredParent (m:=M.val) L D.rootL) (nativeCenteredParent (m:=M.val) L q.1.1)≤
      (max (4*(R+2)+4) (L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D):ℕ):=
  actualOldNativeParentReachDist432 L hNM D.rootL q.1.1 _
    (actualOldNativeLocalCrossingLinkReach432 D R q.1 (Finset.mem_product.mp hq).1).1

theorem actualOldNativeLocalFineRowAnchor432(L:ℕ)(hNM:N.val=L*M.val)
    (h0:H)(c:Fin 3)(x:Site N.val)(R:ℕ)
    (a:ActualOldIdentityInputRow432 N M H)
    (ha:a∈actualOldIdentityFinePatchRows432 h0 c (actualOldNativeLocalRegisteredFaceBank432 x R)):
    dist (nativeCenteredParent (m:=M.val) L x) (actualOldIdentityInputRowAnchor432 L a)≤(4*(R+2):ℕ):=by
  obtain ⟨f,hf,he⟩:=Finset.mem_map.mp ha
  rw [←he]
  exact actualOldNativeRegisteredFaceParentAnchor432 L hNM x R f hf

/-- Actual active coordinate e and its literal tree root. A true
rooted route fixes the parent-anchor difference (we keep its
conservative physical length rather than assume it zero). -/
theorem actualOldNativeLocalRootToEdgeParent432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (tag:Site M.val→FrameOrder)(e:Link N.val):
    dist (nativeCenteredParent (m:=M.val) L e.1)
      (nativeCenteredParent (m:=M.val) L (actualOldNativeCenteredRoot432 L hL hNM e.1))≤(4*(L-1):ℕ):=by
  rw [dist_comm]
  exact actualOldNativeParentReachDist432 L hNM _ _ _ (actualOldNativeTreeSiteReach432 L hL hNM tag e.1)

theorem actualOldNativeInternalColOverlapAnchor432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (tag:Site M.val→FrameOrder)(e:Link N.val)(R:ℕ)(q:Link N.val×Fin 3)
    (hq:q∈actualOldNativeLocalDirectColBank432 (actualOldNativeCenteredRoot432 L hL hNM e.1) R):
    dist (nativeCenteredParent (m:=M.val) L e.1) (nativeCenteredParent (m:=M.val) L q.1.1)≤
      ((4*(L-1):ℕ)+(4*(R+2)+4:ℕ):ℕ):=by
  have h0:=actualOldNativeLocalRootToEdgeParent432 L hL hNM tag e
  have h1:=actualOldNativeLocalDirectColAnchor432 L hNM (actualOldNativeCenteredRoot432 L hL hNM e.1) R q hq
  rw [Nat.cast_add]
  exact (dist_triangle _ (nativeCenteredParent (m:=M.val) L (actualOldNativeCenteredRoot432 L hL hNM e.1)) _).trans
    (add_le_add h0 h1)

theorem actualOldNativeCrossingColOverlapAnchor432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (tag:Site M.val→FrameOrder)(e:Link N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRoot:D.rootL=actualOldNativeCenteredRoot432 L hL hNM e.1)
    (R:ℕ)(q:Link N.val×Fin 3)(hq:q∈actualOldNativeLocalCrossingColBank432 D R):
    dist (nativeCenteredParent (m:=M.val) L e.1) (nativeCenteredParent (m:=M.val) L q.1.1)≤
      ((4*(L-1):ℕ)+(max (4*(R+2)+4) (L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D)):ℕ):=by
  have h0:=actualOldNativeLocalRootToEdgeParent432 L hL hNM tag e
  rw [←hRoot] at h0
  rw [Nat.cast_add]
  exact (dist_triangle _ (nativeCenteredParent (m:=M.val) L D.rootL) _).trans
    (add_le_add h0 (actualOldNativeLocalCrossingColAnchor432 L hNM D R q hq))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInternalColOverlapAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCrossingColOverlapAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalFineRowAnchor432
