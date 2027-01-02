import ActualOldNativeSignedDQCoarseReadLocality432
import ActualOldNativeAllChannelSignedTaggedReadBall432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaParent851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open XuGap.ActualNativeGroupedPathPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section
attribute [local instance] Classical.propDecidable
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "H"=>ActualOldNativeAffineChannel432
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" h => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn



variable (V:Config M.val)(h:H)(e:Link M.val)(q:ActualOldDirectCol432 N)
local notation "D" => actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e
local notation "R" => actualFirstProtectedCompleteMidReads432 (D).rootL (D).rootR (D).lift step.L step.J (D).axis

/-- All literal original selected raw successful pair/root/all TagB
line reads lie in the signed physical parent ball already proved for
the original T table. D is O(P/L+1), not fine length O(P). -/
theorem actualOldNativeSignedRawGoodBondReadBall432(P0 D0:ℕ)
    (hLift:∀x k,|(T h).lift x k|≤(P0:ℤ))
    (hD:((5*step.L+12*P0:ℕ):ℝ)/(step.L:ℝ)+2≤(D0:ℝ))
    (f:Link N.val)(hf:f∈actualOldNativeRawGoodBondReads432 (G h) e):
    actualOldNativeAffineSignedStored432 h f∈actualOldFineParentWeakSet432 (N:=N) step.L
      (toNativeSite (actualOldNativeAffineSignedSite432 h e.1)) D0:=by
  obtain ⟨hp,hr,hl⟩:=actualOldNativeAllChannelSignedTaggedReadBall432 (hNM:=hNM) (T h) h e P0 D0 hLift hD member
  have hsite(y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(hy:y=e.1∨y=advance e.1 e.2)
      (hs:f∈actualOldNativeRawGoodSiteReads432 (G h) y):
      actualOldNativeAffineSignedStored432 h f∈actualOldFineParentWeakSet432 (N:=N) step.L
        (toNativeSite (actualOldNativeAffineSignedSite432 h e.1)) D0:=by
    unfold actualOldNativeRawGoodSiteReads432 at hs
    rcases Finset.mem_union.mp hs with hs|hs
    · obtain ⟨p,_,hp'⟩:=Finset.mem_biUnion.mp hs
      exact hp y hy p.1 p.2.1 p.2.2 f (List.mem_toFinset.mp hp')
    · obtain ⟨p,_,hr'⟩:=Finset.mem_biUnion.mp hs
      have hx:f∈actualRouteReads (fineCenter step.L step.hL hNM y)
        (actualOrderedLiftRoute p.2 ((T h).lift p.1)):=by
        simpa [actualOldNativeRawSharedSiteGeometry432,(T h).rootLift,canonicalRoute,axisRoute,endSigned] using
          (List.mem_toFinset.mp hr')
      exact hr y hy p.1 p.2 f hx
  unfold actualOldNativeRawGoodBondReads432 at hf
  rcases Finset.mem_union.mp hf with hs|hs
  · rcases Finset.mem_union.mp hs with hs|hs
    · exact hsite _ (Or.inl rfl) hs
    · exact hsite _ (Or.inr rfl) hs
  · obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hs
    exact hl j f (List.mem_toFinset.mp hj)

/-- Every actual original DQ column read (complete protected d roster)
is a member of the physical successful raw external read roster; use
the same original decode/member identity to reenter the sampled line. -/
theorem actualOldNativeCompleteProtectedDQInGoodRawReads432
    (hm:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (f:Link N.val)(hf:f∈R):f∈actualOldNativeRawGoodBondReads432 (G h) e:=by
  have hsite(y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(hs:f∈actualFrameAllOrderTestReads (fineCenter step.L step.hL hNM y) (T h).lift):
      f∈actualOldNativeRawGoodSiteReads432 (G h) y:=by
    unfold actualFrameAllOrderTestReads at hs
    rcases Finset.mem_union.mp hs with hs|hs
    · unfold actualAllOrderPreliminaryReads at hs
      obtain ⟨x,_,hx⟩:=Finset.mem_biUnion.mp hs
      obtain ⟨o,_,ho⟩:=Finset.mem_biUnion.mp hx
      apply actualOldNativeRawRootReadMem432 (G h) y x o f
      simpa [actualOldNativeRawSharedSiteGeometry432,(T h).rootLift,canonicalRoute,axisRoute,endSigned] using
        (List.mem_toFinset.mp ho)
    · unfold actualAllOrderPairReads at hs
      obtain ⟨x,_,hx⟩:=Finset.mem_biUnion.mp hs
      obtain ⟨z,_,hz⟩:=Finset.mem_biUnion.mp hx
      obtain ⟨o,_,ho⟩:=Finset.mem_biUnion.mp hz
      exact actualOldNativeRawPairReadMem432 (G h) y x z o f (List.mem_toFinset.mp ho)
  change f∈actualFirstProtectedCompleteMidReads432 (fineCenter step.L step.hL hNM e.1)
    (fineCenter step.L step.hL hNM (advance e.1 e.2)) (T h).lift step.L step.J e.2 at hf
  unfold actualFirstProtectedCompleteMidReads432 at hf
  rcases Finset.mem_union.mp hf with hs|hs
  · rcases Finset.mem_union.mp hs with hs|hs
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hsite _ hs))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hsite _ hs))
  · obtain ⟨d,_,hd⟩:=Finset.mem_biUnion.mp hs
    apply actualOldNativeRawGoodBondLineReads432 (G h) e (decode e d) f
    simpa [actualOldNativeRawSharedSiteGeometry432,hm d,(T h).memberLift d] using (List.mem_toFinset.mp hd)

theorem actualOldNativeSignedDQCoarseReadBall432(P0 D0:ℕ)
    (hLift:∀x k,|(T h).lift x k|≤(P0:ℤ))
    (hD:((5*step.L+12*P0:ℕ):ℝ)/(step.L:ℝ)+2≤(D0:ℝ))
    (hm:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (hq:actualOldNativeAffineSignedStoredInv432 h q.1∈R)
    (l:Link M.val)(hl:l∈actualOldNativeSignedDQCoarseReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn h e q):
    nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1)) (toNativeSite l.1)≤D0:=by
  have hparent(f:Link N.val)(hf:f∈actualOldNativeRawGoodBondReads432 (G h) e):
      nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))
        (toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h f).1))≤D0:=by
    have hx:=actualOldNativeSignedRawGoodBondReadBall432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn h e P0 D0 hLift hD f hf
    have hy:toNativeSite (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h f).1)=
      nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h f).1:=by
      funext j;exact fromNativeSiteCoord _ j
    rw [hy]
    simpa [actualOldFineParentWeakSet432] using hx
  unfold actualOldNativeSignedDQCoarseReads432 at hl
  rcases Finset.mem_insert.mp hl with rfl|hl
  · have hx:=actualOldNativeCompleteProtectedDQInGoodRawReads432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn V h e hm _ hq
    simpa only [actualOldNativeAffineSignedStoredInvRight432] using hparent _ hx
  · obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hl
    exact hparent f hf
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedRawGoodBondReadBall432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompleteProtectedDQInGoodRawReads432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedDQCoarseReadBall432
