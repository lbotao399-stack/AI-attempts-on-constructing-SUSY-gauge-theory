import ActualOldNativeChosenLogDerivative432
/-! Actual successful compact selected log branch is smooth in the
whole literal inserted physical fine-link input. Uniform stationarity
uniqueness identifies it with the actual original multivariate IFT
branch; no smooth selector premise. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
noncomputable section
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
variable (U:Config N.val)(b:ActualFrameInput N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ua" => actualOldPhysicalInsertedField432 U

theorem actualOldNativeChosenLogMultivariateSmooth432
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hOK:rawSiteOK432 G U y)
    (h:A→I→SU2)(c:A→SU2)
    (hm:∀a q,totalCost (actualOldOrderedCompactBasedPair432 (Ua a) Wt) (fun _=>1/24) (h a)≤
      totalCost (actualOldOrderedCompactBasedPair432 (Ua a) Wt) (fun _=>1/24) q)
    (hc:∀a q,actualOldCompactMeanAngleCost432 (h a) (c a)≤actualOldCompactMeanAngleCost432 (h a) q):
    let z:=fun a:A=>fun p:FrameSlot I=>actualOldCompactLogVector432 (c a*h a p.1) p.2
    ContDiffAt ℝ ⊤ z (0:A):=by
  let z:=fun a:A=>fun p:FrameSlot I=>actualOldCompactLogVector432 (c a*h a p.1) p.2
  have hs:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsm,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδ hsmall
  let ρ:=actualOldNativeRawBorelUniformRadius432
  have hUa0:Ua 0=U:=actualOldPhysicalInsertedFieldZero432 U
  have hm0:=hm 0
  rw [hUa0] at hm0
  have h0:=actualOldNativeChosenLogUniformH432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y
    hδ hsmall hOK (h 0) (c 0) hm0 (hc 0)
  have hY0:actualFrameY U Wt 0 (z 0)=0:=h0.2.1
  have hH0:IsUnit (actualFrameJacobian U Wt 0 (z 0)).det:=h0.2.2.1
  have hb0:0≤actualOldNativeUniformLogBound432 δF:=actualOldNativeUniformLogBoundNonneg432 δF hδ
  have hz0norm:‖z 0‖<ρ:=((pi_norm_le_iff_of_nonneg hb0).2 h0.1).trans_lt hBρ
  obtain ⟨Ψ,hΨ0,hΨcd,hΨstat,_⟩:=rawTopActualOriginalMultivariateFrameIFT432 N U Wt (z 0) hY0 hH0
  let s:Set (FrameVec I):=Metric.ball 0 ρ
  have hΨmem:Ψ 0∈s:=by simpa [s,hΨ0,Metric.mem_ball,dist_zero_right] using hz0norm
  have hΨevent:∀ᶠ a in 𝓝 (0:A),Ψ a∈s:=
    hΨcd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hΨmem)
  have hUac:Continuous Ua:=actualOldPhysicalInsertedFieldContinuous432 U
  have hopen:IsOpen {U':Config N.val|rawSiteOK432 G U' y}:=
    actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
  have hOKevent:∀ᶠ a in 𝓝 (0:A),rawSiteOK432 G (Ua a) y:=
    hUac.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by simpa [hUa0] using hOK))
  have hEq:z=ᶠ[𝓝 (0:A)]Ψ:=by
    filter_upwards [hOKevent,hΨevent,hΨstat] with a ha hp hstat
    have hz:=actualOldNativeChosenLogUniformH432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (Ua a) y
      hδ hsmall ha (h a) (c a) (hm a) (hc a)
    have hznorm:‖z a‖<ρ:=((pi_norm_le_iff_of_nonneg hb0).2 hz.1).trans_lt hBρ
    have hzmem:z a∈s:=by simpa [s,Metric.mem_ball,dist_zero_right] using hznorm
    have hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 (Ua a) Wt i j o)≤δF:=by
      intro i j o
      rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (Ua a) y i j o σ]
      exact (ha i j o σ).le
    have hH:∀w∈s,‖actualFrameJacobian (Ua a) Wt 0 w-frameH0‖≤(1/2:ℝ):=by
      intro w hw
      have hwm:‖w‖<ρ:=by simpa [s,Metric.mem_ball,dist_zero_right] using hw
      exact (actualOldNativeBasedHCloseUniform432 (Ua a) r T.lift σ δF w hδ ρ hερ hwm (hs.2.2.2 I) hW).1
    have hYz:actualFrameY (Ua a) Wt 0 (z a)=0:=hz.2.1
    have hYΨ:actualFrameY (Ua a) Wt 0 (Ψ a)=0:=by
      rw [actualOldPhysicalYInsertion432]
      exact hstat
    exact actualOldFrameWeakStationaryUnique432 (Ua a) Wt 0 s (convex_ball _ _) hH
      (z a) (Ψ a) hzmem hp (hYz.trans hYΨ.symm)
  exact hΨcd.congr_of_eventuallyEq hEq
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeChosenLogMultivariateSmooth432
