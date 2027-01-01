import ActualOldNativeRawLocalTreeGauge432
import ActualOldNativeRawUniformGaugeSupport432
import ActualOldNativeRawUniformThresholdSpec432
/-! The original coarse predictor is unchanged by the genuine local
tree gauge since all actual coarse centers have gauge one. Same site
and bond tags, same literal old predictor and before-L threshold. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

theorem actualOldNativeRawLocalTreeGaugeFineCenterOne432(tag:Site M.val→FrameOrder)(U:Config N.val)
    (y:Site M.val):
    actualOldNativeRawLocalTreeGauge432 step hNM tag U (fineCenter step.L step.hL hNM y)=1:=by
  have h:=actualOldNativeRawLocalTreeGaugeCenteredRootOne432 step hNM tag U (fineCenter step.L step.hL hNM y)
  unfold actualOldNativeCenteredRoot432 at h
  rwa [fineCenterParent] at h

theorem actualOldNativeRawLocalTreePredictorInvariant432(tag:Site M.val→FrameOrder)(U:Config N.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδF:0≤δF)
    (hF:δF≤actualOldNativeUniformDeltaF432):
    rawPredictor432 G (actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U) a b hδQ=
      rawPredictor432 G U a b hδQ:=by
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδF hF
  funext e
  have h:=actualOldNativeSharedRawUniformBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    actualOldNativeUniformRho432 hδF hερ hsmall hBρ hBπ (hs.2.2.2 I)
      (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U a b hδQ e
  rw [actualOldNativeRawLocalTreeGaugeFineCenterOne432,
    actualOldNativeRawLocalTreeGaugeFineCenterOne432,one_mul,inv_one,mul_one] at h
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreeGaugeFineCenterOne432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreePredictorInvariant432
