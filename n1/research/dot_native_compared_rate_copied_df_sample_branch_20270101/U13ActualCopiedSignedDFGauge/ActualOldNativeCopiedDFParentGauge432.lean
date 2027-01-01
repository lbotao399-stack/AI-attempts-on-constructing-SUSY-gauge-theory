import ActualOldNativeSignedColumnGaugeIntertwiner432
import ActualOldNativePhysicalCurvatureGaugeAllColors432
import ActualOldNativeAllChannelCopiedAffineRows432
/-! Actual all-channel copied fine physical DF under arbitrary parent
cell gauge, signed stored inverse and true copied replica. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851 XuGap.ActualReplicaParent851
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "H" => ActualOldNativeAffineChannel432
include hNM in
theorem actualOldNativeCopiedDFParentGauge432(g:Site M.val→SU2)(V:Config M.val)(h:H)
    (f:RegisteredFace N.val)(c:Fin 3)(q:ActualOldDirectCol432 N):
    (∑k:Fin 3,adjColor (g (physicalParent (m:=M.val) step.L q.1.1)) k q.2*
      actualOldNativeAllChannelPhysicalDF432 (step:=step) (N:=N) (actualOldLocalGaugeField432 g V) h f c (q.1,k))=
      ∑k:Fin 3,adjColor (g (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1))) c k*
        actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f k q:=by
  let U:=centeredReplica (n:=N.val) step.L V
  let gf:=fun x:Site N.val=>g (physicalParent (m:=M.val) step.L x)
  let gs:=fun x:Site N.val=>gf (actualOldNativeAffineSignedSite432 h x)
  let Us:=actualOldNativeAffineSignedField432 U h
  let D:=fun d:Fin 3=>fun e:ActualOldDirectCol432 N=>
    actualNativeCurvatureJet Us f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) e.1 e.2 d
  let D':=fun e:ActualOldDirectCol432 N=>actualNativeCurvatureJet (actualOldLocalGaugeField432 gs Us)
    f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) e.1 e.2 c
  let E:=fun e:ActualOldDirectCol432 N=>∑d:Fin 3,adjColor (gs f.1) c d*D d e
  have hc:∀e:Link N.val,∀d:Fin 3,(∑k:Fin 3,adjColor (gs e.1) k d*D' (e,k))=E (e,d):=by
    intro e d
    exact actualOldNativeCurvatureGaugeAllColors432 gs Us f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) e d c
  have hv:=actualOldNativeSignedPhysicalColumnGauge432 gf U h D' E hc q.1 q.2
  unfold actualOldNativeAllChannelPhysicalDF432
  dsimp only
  rw [actualOldNativeSignedReplicaParentGauge432 step.L hNM V g,actualOldNativeReplicaParentGauge432 step.L hNM V g]
  change (∑k:Fin 3,adjColor (gf q.1.1) k q.2*
    actualOldNativeAffinePhysicalColumn432 (actualOldLocalGaugeField432 gf U) h D' (q.1,k))=
    ∑k:Fin 3,adjColor (gs f.1) c k*actualOldNativeAffinePhysicalColumn432 U h (D k) q
  rw [hv]
  unfold actualOldNativeAffinePhysicalColumn432 E
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro d _;ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopiedDFParentGauge432
