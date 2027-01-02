import ActualOldNativeSameBorelSelectedDQReadLocal432
import ActualOldNativeSignedAffineCoordinateInverse432
import ActualOldProtectedDQCompleteReadZeroRebound432
import ActualOldNativeSignedCopiedInputCLM432
import ActualOldNativeAllChannelCopiedAffineRows432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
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
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" h => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn


variable (V W:Config M.val)(h:H)(e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
local notation "old"=>actualOldNativeAffineSignedStoredInv432 h q.1
local notation "Us" W=>actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h
local notation "D" W=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T W h e
local notation "R"=>actualFirstProtectedCompleteMidReads432 (D V).rootL (D V).rootR (D V).lift step.L step.J (D V).axis
variable (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)

def actualOldNativeSignedDQCoarseReads432(h:H)(e:Link M.val)(q:ActualOldDirectCol432 N):Finset (Link M.val):=
  insert (physicalParent (m:=M.val) step.L q.1.1,q.1.2)
    ((actualOldNativeRawGoodBondReads432 (G h) e).image (fun l=>
      let p:=actualOldNativeAffineSignedStored432 h l
      (physicalParent step.L p.1,p.2)))

theorem actualOldNativeSignedDQPhysicalColumnOutside432(V:Config M.val)(h:H)(e:Link M.val)(c:Fin 3)
    (q:ActualOldDirectCol432 N)
    (hq:actualOldNativeAffineSignedStoredInv432 h q.1∉
      actualFirstProtectedCompleteMidReads432
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e).rootL
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e).rootR
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e).lift step.L step.J
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e).axis):
    actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q=0:=by
  unfold actualOldNativeAllChannelPhysicalDQ432 actualOldNativeAffinePhysicalColumn432
  dsimp only
  apply Finset.sum_eq_zero
  intro d _
  rw [actualOldDirectDQCompleteReadOutside432 N _ _ (actualOldNativeAffineSignedStoredInv432 h q.1,d) c hq,mul_zero]

include β hδQ in
theorem actualOldNativeSignedDQCoarseReadLocal432
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hm:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (hGood:∀d:Fin 3,∀ᶠ t:ℝ in 𝓝 0,
      let U:=actualOldPhysicalInsertedField432 (Us V) (t•actualOldDirectFrameInput432 N (old,d))
      rawSiteOK432 (G h) U e.1∧rawSiteOK432 (G h) U (advance e.1 e.2)∧rawBondOK432 (G h) U a e)
    (hr:∀l∈actualOldNativeSignedDQCoarseReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn h e q,V l=W l):
    actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q=
      actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T W h e c q:=by
  have hraw:∀l∈actualOldNativeRawGoodBondReads432 (G h) e,(Us V) l=(Us W) l:=by
    intro l hl
    let p:=actualOldNativeAffineSignedStored432 h l
    have hp:(physicalParent (m:=M.val) step.L p.1,p.2)∈
      actualOldNativeSignedDQCoarseReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn h e q:=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l,hl,rfl⟩)
    have he:centeredReplica step.L V p=centeredReplica step.L W p:=by
      unfold centeredReplica
      rw [hr _ hp]
    unfold actualOldNativeAffineSignedField432
    rw [he]
  have hq:centeredReplica step.L V q.1=centeredReplica step.L W q.1:=by
    unfold centeredReplica
    rw [hr _ (Finset.mem_insert_self _ _)]
  unfold actualOldNativeAllChannelPhysicalDQ432 actualOldNativeAffinePhysicalColumn432
  dsimp only
  apply Finset.sum_congr rfl
  intro d _
  have he:=actualOldNativeSameBorelSelectedDQCompleteReadLocal432 (hNM:=hNM) (T h) axialDecode member decode
    δF δQ Cn (Us V) (Us W) (old,d) a β hδQ e c hδ hsmall hm (hGood d) hraw
  rw [hq]
  simp only [actualOldNativeAffineChosenBond432,actualOldNativeAffineChosenTable432]
  rw [he]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedDQPhysicalColumnOutside432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedDQCoarseReadLocal432
