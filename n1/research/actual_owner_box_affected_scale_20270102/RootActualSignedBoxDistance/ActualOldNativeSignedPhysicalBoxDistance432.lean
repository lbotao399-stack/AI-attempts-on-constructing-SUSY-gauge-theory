import ActualOldNativeSignedPhysicalBoxCore432
import ActualOldNativeSignedFlagIncidenceOwn432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeMandatoryProfileAnchorDiameter432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootBoxDistN : NeZero N.val:=⟨N.ne_zero⟩
local instance rootBoxDistM : NeZero M.val:=⟨M.ne_zero⟩
local instance rootBoxDistMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
local notation "B"=>RegisteredBond M.val
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeSignedCoarseCornerDist432(h:H)(q:C):
    dist (actualOldNativeOwnerCoarseAnchor432 h q) (toNativeSite (actualOldNativeAffineRegisteredFaceEquiv432 h q).1)≤2:=by
  classical
  let f:C:=actualOldNativeAffineRegisteredFaceEquiv432 h q
  let s:=actualOldNativeAffineSignedSite432 h q.1
  have hc:=actualOldNativeAffineRegisteredFaceCorner432 h q
  change s∈({f.1,advance f.1 (orderedFaceAxis f.2 0),advance f.1 (orderedFaceAxis f.2 1),advance (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1)}:Finset (XuGap.ActualFiniteSU2OverlapU01.Site M.val)) at hc
  have hi:toNativeSite s∈actualOldNativeCoarseFaceIncident432 f:=by
    simp only [actualOldNativeCoarseFaceIncident432,Finset.mem_insert,Finset.mem_singleton] at hc ⊢
    rcases hc with he|he|he|he
    · exact Or.inl (congrArg toNativeSite he)
    · exact Or.inr (Or.inl (congrArg toNativeSite he))
    · exact Or.inr (Or.inr (Or.inl (congrArg toNativeSite he)))
    · exact Or.inr (Or.inr (Or.inr (congrArg toNativeSite he)))
  change dist (toNativeSite s) (toNativeSite f.1)≤2
  rw [dist_comm]
  exact actualOldNativeCoarseFaceIncidentDist432 f (toNativeSite s) hi

theorem actualOldNativeSignedFineCornerDist432(L:ℕ)(hNM:N.val=L*M.val)(h:H)(p:F):
    dist (nativeCenteredParent (m:=M.val) L (actualOldNativeAffineRegisteredFaceEquiv432 h p).1) (actualOldNativeOwnerFineAnchor432 (M:=M) L h p)≤2:=by
  classical
  let f:F:=actualOldNativeAffineRegisteredFaceEquiv432 h p
  let s:=actualOldNativeAffineSignedSite432 h p.1
  have hc:=actualOldNativeAffineRegisteredFaceCorner432 h p
  change s∈({f.1,advance f.1 (orderedFaceAxis f.2 0),advance f.1 (orderedFaceAxis f.2 1),advance (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1)}:Finset (XuGap.ActualFiniteSU2OverlapU01.Site N.val)) at hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  change dist (nativeCenteredParent (m:=M.val) L f.1) (nativeCenteredParent (m:=M.val) L s)≤2
  rcases hc with he|he|he|he
  · rw [he,dist_self];norm_num
  · rw [he]; exact (actualOldNativeParentAdvanceDist432 L hNM f.1 (orderedFaceAxis f.2 0)).trans (by norm_num)
  · rw [he]; exact (actualOldNativeParentAdvanceDist432 L hNM f.1 (orderedFaceAxis f.2 1)).trans (by norm_num)
  · rw [he]
    have h1:=actualOldNativeParentAdvanceDist432 L hNM f.1 (orderedFaceAxis f.2 0)
    have h2:=actualOldNativeParentAdvanceDist432 L hNM (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1)
    linarith [dist_triangle (nativeCenteredParent (m:=M.val) L f.1) (nativeCenteredParent (m:=M.val) L (advance f.1 (orderedFaceAxis f.2 0))) (nativeCenteredParent (m:=M.val) L (advance (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1)))]

theorem actualOldNativeSignedNoiseEndpointDist432(h:H)(b:B):
    dist (toNativeSite (actualOldNativeAffineSignedStoredEquiv432 h b).1) (actualOldNativeOwnerNoiseAnchor432 h b)≤1:=by
  classical
  let f:B:=actualOldNativeAffineSignedStoredEquiv432 h b
  let s:=actualOldNativeAffineSignedSite432 h b.1
  have hc:=actualOldNativeAffineSignedStoredEndpoint432 h b
  change s∈({f.1,advance f.1 f.2}:Finset (XuGap.ActualFiniteSU2OverlapU01.Site M.val)) at hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  change dist (toNativeSite f.1) (toNativeSite s)≤1
  rcases hc with he|he
  · rw [he,dist_self];norm_num
  · rw [he]; exact actualOldNativeMandatoryCoarseAdvanceDist432 f.1 f.2

theorem actualOldNativeSignedFineBoxDistance432(L R:ℕ)(hNM:N.val=L*M.val)(h:H)(q:C)(p:F)(hp:p∈actualOldNativeSignedFineBox432 L R h q):
    dist (actualOldNativeOwnerCoarseAnchor432 h q) (actualOldNativeOwnerFineAnchor432 (M:=M) L h p)≤(R:ℝ)+4:=by
  let q0:C:=actualOldNativeAffineRegisteredFaceEquiv432 h q
  let p0:F:=actualOldNativeAffineRegisteredFaceEquiv432 h p
  let x:=actualOldNativeOwnerCoarseAnchor432 h q
  let v0:=toNativeSite q0.1
  let v1:=nativeCenteredParent (m:=M.val) L p0.1
  let y:=actualOldNativeOwnerFineAnchor432 (M:=M) L h p
  have hxv:dist x v0≤2:=actualOldNativeSignedCoarseCornerDist432 h q
  have hv:dist v1 y≤2:=actualOldNativeSignedFineCornerDist432 L hNM h p
  have hm:p0∈actualOldNativeRegisteredFineBox432 L R q0:=(actualOwnerPullbackMem432 (actualOldNativeAffineRegisteredFaceEquiv432 h) (actualOldNativeRegisteredFineBox432 L R q0) p).mp hp
  have hd:dist v0 v1≤(R:ℝ):=by
    rw [dist_comm]
    change (nativeSupDist v1 v0:ℝ)≤R
    exact_mod_cast (Finset.mem_filter.mp hm).2
  change dist x y≤_
  linarith [dist_triangle x v0 y,dist_triangle v0 v1 y]

theorem actualOldNativeSignedNoiseBoxDistance432(h:H)(q:C)(b:B)(hb:b∈actualOldNativeSignedNoiseBox432 h q):
    dist (actualOldNativeOwnerCoarseAnchor432 h q) (actualOldNativeOwnerNoiseAnchor432 h b)≤4:=by
  let q0:C:=actualOldNativeAffineRegisteredFaceEquiv432 h q
  let b0:B:=actualOldNativeAffineSignedStoredEquiv432 h b
  let x:=actualOldNativeOwnerCoarseAnchor432 h q
  let v0:=toNativeSite q0.1
  let v1:=toNativeSite b0.1
  let y:=actualOldNativeOwnerNoiseAnchor432 h b
  have hxv:dist x v0≤2:=actualOldNativeSignedCoarseCornerDist432 h q
  have hv:dist v1 y≤1:=actualOldNativeSignedNoiseEndpointDist432 h b
  have hm:b0∈actualOldNativeCoarseBoundarySet432 q0:=(actualOwnerPullbackMem432 (actualOldNativeAffineSignedStoredEquiv432 h) (actualOldNativeCoarseBoundarySet432 q0) b).mp hb
  have hd:dist v0 v1≤1:=by
    change (nativeSupDist v0 v1:ℝ)≤1
    exact_mod_cast actualOldNativeBoundaryAnchorNear432 q0 b0 hm
  change dist x y≤4
  linarith [dist_triangle x v0 y,dist_triangle v0 v1 y]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCoarseCornerDist432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedFineCornerDist432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedNoiseEndpointDist432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedFineBoxDistance432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedNoiseBoxDistance432
