import ActualOldNativeSignedParentMetric432
import ActualOldNativeSignedAffineCoordinateInverse432
import ActualOldNativeParentPathLipschitzRebound432
import ActualOldNativeProtectedRecordReadReachRebound432

/-! The true physical stored support of direct curvature and protected
noise under the actual signed channel pullback. Negative reads use the
physical stored predecessor, costing at most one parent cell. The
original complete protected mid-read path-length bound is retained,
giving stage-local support B/L+2 in the actual common row anchor metric. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem actualOldNativePhysicalReachSup432(x y:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(B:ℕ)
    (hr:actualOldNativeReach432 x y B):
    nativeSupDist (toNativeSite x) (toNativeSite y)≤B:=by
  obtain ⟨p,hp,he⟩:=hr
  rw [←he]
  exact (actualOldNativeWeakEndpointRadius432 x p).trans hp

theorem actualOldNativeSignedStoredParentDist432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(h:ActualOldNativeAffineChannel432)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(e:Link N.val)(B:ℕ)(hr:actualOldNativeReach432 x e.1 B):
    dist (nativeCenteredParent (m:=M.val) L (actualOldNativeAffineSignedSite432 h x))
      (nativeCenteredParent (m:=M.val) L (actualOldNativeAffineSignedStored432 h e).1)≤
      (B:ℝ)/(L:ℝ)+2:=by
  let x':=actualOldNativeAffineSignedSite432 h x
  let y':=actualOldNativeAffineSignedSite432 h e.1
  have hs:=actualOldNativeSignedParentMetric432 L hL hNM h x e.1
  have hreach:((nativeSupDist (toNativeSite x) (toNativeSite e.1)):ℝ)≤B:=by
    exact_mod_cast actualOldNativePhysicalReachSup432 x e.1 B hr
  have hmain:dist (nativeCenteredParent (m:=M.val) L x')
      (nativeCenteredParent (m:=M.val) L y')≤(B:ℝ)/(L:ℝ)+1:=
    hs.trans (by gcongr)
  have hmove:dist (nativeCenteredParent (m:=M.val) L y')
      (nativeCenteredParent (m:=M.val) L (actualOldNativeAffineSignedStored432 h e).1)≤1:=by
    by_cases he:h.2 e.2=true
    · simp [actualOldNativeAffineSignedStored432,y',he]
    · have hn:h.2 e.2=false:=Bool.eq_false_iff.mpr he
      have hh:=actualOldNativeParentStepDist432 L hNM y' (.inr (h.1 e.2))
      simpa [actualOldNativeAffineSignedStored432,y',hn,stepEnd] using hh
  exact (dist_triangle _ _ _).trans (by linarith)

theorem actualOldNativeAllChannelDFSupportRadius432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(h:ActualOldNativeAffineChannel432)
    (f:RegisteredFace N.val)(i:Fin 2)(c:Fin 3)(q:ActualOldOrdinaryNativeCol432 N)
    (hr:(actualOldNativeAffineSignedStoredInv432 h q.1)∈actualOldOrdinaryFacePotential432 f):
    dist (actualOldNativeAllChannelRowAnchor432 N M L (h,.inl (f,i,c)))
      (actualOldNativePhysicalColumnAnchor432 N M L q)≤(4:ℝ)/(L:ℝ)+2:=by
  let e:=actualOldNativeAffineSignedStoredInv432 h q.1
  have hreach:= (actualOldDirectFaceReadReach432 f e hr).1
  have h:=actualOldNativeSignedStoredParentDist432 L hL hNM h f.1 e 4 hreach
  unfold e at h
  rw [actualOldNativeAffineSignedStoredInvRight432] at h
  exact h

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
theorem actualOldNativeAllChannelDQSupportRadiusFromSignedRoot432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(h:ActualOldNativeAffineChannel432)
    (b:Link M.val)(c:Fin 3)(q:ActualOldOrdinaryNativeCol432 N)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hroot:nativeCenteredParent (m:=M.val) L (actualOldNativeAffineSignedSite432 h D.rootL)=
      toNativeSite (actualOldNativeAffineSignedSite432 h b.1))
    (B:ℕ)(hB:L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D≤B)
    (hr:(actualOldNativeAffineSignedStoredInv432 h q.1)∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis):
    dist (actualOldNativeAllChannelRowAnchor432 N M L (h,.inr (b,c)))
      (actualOldNativePhysicalColumnAnchor432 N M L q)≤(B:ℝ)/(L:ℝ)+2:=by
  let e:=actualOldNativeAffineSignedStoredInv432 h q.1
  have hreach:=actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeProtectedRecordReadReach432 D e hr).1 hB
  have hh:=actualOldNativeSignedStoredParentDist432 L hL hNM h D.rootL e B hreach
  unfold e at hh
  rw [actualOldNativeAffineSignedStoredInvRight432,hroot] at hh
  exact hh
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelDFSupportRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelDQSupportRadiusFromSignedRoot432
