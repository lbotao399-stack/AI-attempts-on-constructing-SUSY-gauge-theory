import ActualOldNativeRawGoodBondReadRoster432
import ActualOldNativeSameBorelSelectedDQReentry432
import ActualProtectedRecordCompleteReadCoreRebound432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}[NeZero N.val][NeZero M.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
theorem actualOldNativeAnnularProtectedSiteReadsInRaw432(y:Site M.val):
    actualFrameAllOrderTestReads (fineCenter step.L step.hL hNM y) T.lift⊆
      actualOldNativeRawGoodSiteReads432 G y:=by
  intro f hf
  rcases Finset.mem_union.mp hf with hpre|hpair
  · unfold actualAllOrderPreliminaryReads at hpre
    obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hpre
    obtain ⟨o,_,ho⟩:=Finset.mem_biUnion.mp hi
    apply actualOldNativeRawRootReadMem432 G y i o f
    change f∈actualRouteReads (endSigned (fineCenter step.L step.hL hNM y)
      (canonicalRoute (T.lift T.r0))) (actualOrderedLiftRoute o (T.lift i))
    rw [T.rootLift]
    simpa [canonicalRoute,axisRoute,endSigned] using List.mem_toFinset.mp ho
  · unfold actualAllOrderPairReads at hpair
    obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hpair
    obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hi
    obtain ⟨o,_,ho⟩:=Finset.mem_biUnion.mp hj
    exact actualOldNativeRawPairReadMem432 G y i j o f (List.mem_toFinset.mp ho)

theorem actualOldNativeAnnularProtectedReadsInRaw432(U:Config N.val)(e:Link M.val)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J
      (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U) step.hL hNM e
    actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis⊆
      actualOldNativeRawGoodBondReads432 G e:=by
  intro D f hf
  rcases Finset.mem_union.mp hf with hsite|hline
  · apply Finset.mem_union_left
    rcases Finset.mem_union.mp hsite with hL|hR
    · exact Finset.mem_union_left _ (actualOldNativeAnnularProtectedSiteReadsInRaw432
        (hNM:=hNM) T axialDecode member decode δF δQ Cn e.1 hL)
    · exact Finset.mem_union_right _ (actualOldNativeAnnularProtectedSiteReadsInRaw432
        (hNM:=hNM) T axialDecode member decode δF δQ Cn (advance e.1 e.2) hR)
  · obtain ⟨d,_,hd⟩:=Finset.mem_biUnion.mp hline
    apply actualOldNativeRawGoodBondLineReads432 G e (decode e d) f
    change f∈actualRouteReads (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (T.lift (member e (decode e d))))) (List.replicate step.L (.inl e.2))
    rw [hmember d,T.memberLift]
    exact List.mem_toFinset.mp hd
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularProtectedSiteReadsInRaw432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularProtectedReadsInRaw432
