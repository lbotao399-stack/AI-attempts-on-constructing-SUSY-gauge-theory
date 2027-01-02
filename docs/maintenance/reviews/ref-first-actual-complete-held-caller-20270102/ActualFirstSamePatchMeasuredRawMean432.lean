import Step05ActualFirstRawMIDTaggedPredictor432
import Step05ActualFirstSharedMeasuredReferenceTable432
import ActualOldCompactGlobalStationaryAllSites432
import Step05ActualOriginalProtectedConnectorGroupMean432
import ActualOldNativeRawSharedSiteGeometry432

/-! Native source candidate: same shared physical patch as raw source,
not an independently chosen measured table. The actual genuine strict
rooted-minimum and connector-normalization receipt remains the local
analytic input. -/
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualPredictorTrueMean851
open scoped BigOperators
variable {D B:Type*}[Fintype D][Fintype B]

/-- Original decoder push-forward mean, not uniform on distinct
physical samples. All ordered J-fold draw multiplicities retained. -/
theorem actualFirstBoxPushMean432 (decode:D→B)(X:B→SU2):
    actualAvg X (actualOldBoxPushWeight432 decode)=
    actualAvg (fun d:D=>X (decode d)) (actualOldUniformReference432 D) := by
  classical
  unfold actualAvg actualOldBoxPushWeight432
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp [ite_smul,eq_comm]

end XuGap

namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPredictorTrueMean851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutN centerMID:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
local notation "V" h => sourceConfig N cutN
  (Paper.fermionLinks (actualFirstReferenceUcopy432 N centerMID Ucopy h))

/-- Same T patch/root/member/order on every signed field. Recompute
only the compact minimizing log witnesses on each actual signed copy.
The raw predictor never uses the supplied numerical z to select tags. -/
def actualFirstSamePatchCompactSignedTable432 (h:H):
    ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I) :=
  actualOldCompactAllSiteTable432 N M step.L step.J T step.hL hNM (V h)

def actualFirstSamePatchMeasuredReference432 :
    ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN centerMID Ucopy :=
  actualFirstSharedMeasuredReferenceTable432 step hNM cutN centerMID Ucopy
    (actualFirstSamePatchCompactSignedTable432 step hNM cutN centerMID Ucopy T)
    (fun h y=>actualOldCompactAllSiteStationary432 N M step.L step.J T step.hL hNM (V h) y)

theorem actualFirstSamePatchMeasuredData432 (h:H)(b:Link M.val):
    let D:=(actualFirstSamePatchMeasuredReference432 step hNM cutN centerMID Ucopy T).data h b
    D.lift=T.lift ∧ D.r0=T.r0 ∧ D.member=T.member ∧
      D.rootL=fineCenter step.L step.hL hNM b.1 ∧
      D.rootR=fineCenter step.L step.hL hNM (advance b.1 b.2) ∧
      D.axis=b.2 ∧ D.σL=T.order b.1 ∧ D.σR=T.order (advance b.1 b.2) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM
  axialDecode member decode δF δQ Cn

/-- The old generic strict-minimum theorem can be applied at MID
without replacing its physical patch or decoder. This definally
identical geometry does not identify any old numerical field. -/
theorem actualFirstRawMIDGeometryOldShared432 :
    G=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn := rfl

end Step17Source.Occupied.HardTwo
