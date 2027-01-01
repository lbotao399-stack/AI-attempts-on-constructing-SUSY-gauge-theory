import ActualOldNativeChosenLogUniformH432
import ActualOldFrameStationaryDerivativeValue432
import ActualOldNativeRawSiteOKAlongInsertion432
import ActualOldNativePhysicalInputInsertion432
import Step05ActualOriginalMultivariateFrameIFT432
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Actual chosen compact log branch along the exact inserted
physical field, not a freely supplied continuous log selection.
Uniform rawSiteOK persists, the actual h/c logs remain in a
single uniform weak chart and satisfy Y=0. The smooth IFT branch
must equal them locally by the same chart's injectivity. The
derivative is the literal original reference frame velocity. -/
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
local notation "Ut" => fun t:ℝ=>actualOldPhysicalInsertedField432 U (t • b)

theorem actualOldNativeChosenLogDerivative432
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hOK:rawSiteOK432 G U y)
    (h:ℝ→I→SU2)(c:ℝ→SU2)
    (hm:∀t q,totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) Wt) (fun _=>1/24) (h t)≤
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) Wt) (fun _=>1/24) q)
    (hc:∀t q,actualOldCompactMeanAngleCost432 (h t) (c t)≤actualOldCompactMeanAngleCost432 (h t) q):
    let z:=fun t:ℝ=>fun p:FrameSlot I=>actualOldCompactLogVector432 (c t*h t p.1) p.2
    HasDerivAt z (actualFirstReferenceFrameVelocity432 N U Wt (z 0) b) 0:=by
  let z:=fun t:ℝ=>fun p:FrameSlot I=>actualOldCompactLogVector432 (c t*h t p.1) p.2
  have hs:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsm,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδ hsmall
  let ρ:=actualOldNativeRawBorelUniformRadius432
  have hUt0:(Ut) 0=U:=by simp [actualOldPhysicalInsertedFieldZero432]
  have hm0:=hm 0
  rw [hUt0] at hm0
  have h0:=actualOldNativeChosenLogUniformH432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y
    hδ hsmall hOK (h 0) (c 0) hm0 (hc 0)
  have hY0:actualFrameY U Wt 0 (z 0)=0:=h0.2.1
  have hH0:IsUnit (actualFrameJacobian U Wt 0 (z 0)).det:=h0.2.2.1
  have hb0:0≤actualOldNativeUniformLogBound432 δF:=actualOldNativeUniformLogBoundNonneg432 δF hδ
  have hz0norm:‖z 0‖<ρ:=((pi_norm_le_iff_of_nonneg hb0).2 h0.1).trans_lt hBρ
  obtain ⟨Ψ,hΨ0,hΨcd,hΨstat,_⟩:=rawTopActualOriginalMultivariateFrameIFT432 N U Wt (z 0) hY0 hH0
  let ψ:=fun t:ℝ=>Ψ (t • b)
  have htb:HasDerivAt (fun t:ℝ=>t • b) b 0:=by simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const b
  have hΨd:HasFDerivAt Ψ (fderiv ℝ Ψ 0) 0:=(hΨcd.differentiableAt (by simp)).hasFDerivAt
  have hψd:HasDerivAt ψ ((fderiv ℝ Ψ 0) b) 0:=
    hΨd.comp_hasDerivAt_of_eq 0 htb (by simp)
  have hψ0:ψ 0=z 0:=by simpa [ψ] using hΨ0
  have hψstat:∀ᶠ t in 𝓝 (0:ℝ),actualFrameY U Wt (t • b) (ψ t)=0:=by
    have ht:Tendsto (fun t:ℝ=>t • b) (𝓝 (0:ℝ)) (𝓝 (0:ActualFrameInput N.val)):=by
      simpa using htb.continuousAt.tendsto
    exact ht.eventually hΨstat
  let s:Set (FrameVec I):=Metric.ball 0 ρ
  have hψmem:ψ 0∈s:=by simpa [s,hψ0,Metric.mem_ball,dist_zero_right] using hz0norm
  have hψevent:∀ᶠ t in 𝓝 (0:ℝ),ψ t∈s:=
    hψd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hψmem)
  have hOKevent:=actualOldNativeRawSiteOKEventuallyInserted432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U b y hOK
  have hEq:z=ᶠ[𝓝 (0:ℝ)]ψ:=by
    filter_upwards [hOKevent,hψevent,hψstat] with t ht hp hstat
    have hz:=actualOldNativeChosenLogUniformH432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ((Ut) t) y
      hδ hsmall ht (h t) (c t) (hm t) (hc t)
    have hznorm:‖z t‖<ρ:=((pi_norm_le_iff_of_nonneg hb0).2 hz.1).trans_lt hBρ
    have hzmem:z t∈s:=by simpa [s,Metric.mem_ball,dist_zero_right] using hznorm
    have hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 ((Ut) t) Wt i j o)≤δF:=by
      intro i j o
      rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ((Ut) t) y i j o σ]
      exact (ht i j o σ).le
    have hH:∀w∈s,‖actualFrameJacobian ((Ut) t) Wt 0 w-frameH0‖≤(1/2:ℝ):=by
      intro w hw
      have hwm:‖w‖<ρ:=by simpa [s,Metric.mem_ball,dist_zero_right] using hw
      exact (actualOldNativeBasedHCloseUniform432 ((Ut) t) r T.lift σ δF w hδ ρ hερ hwm (hs.2.2.2 I) hW).1
    have hYz:actualFrameY ((Ut) t) Wt 0 (z t)=0:=hz.2.1
    have hYψ:actualFrameY ((Ut) t) Wt 0 (ψ t)=0:=by
      rw [actualOldPhysicalYInsertion432]
      exact hstat
    exact actualOldFrameWeakStationaryUnique432 ((Ut) t) Wt 0 s (convex_ball _ _) hH
      (z t) (ψ t) hzmem hp (hYz.trans hYψ.symm)
  have hval:=actualOldFrameStationaryDerivativeValue432 N U Wt (z 0) b ψ ((fderiv ℝ Ψ 0) b) hψ0 hψd hψstat hH0
  rw [hval] at hψd
  exact hψd.congr_of_eventuallyEq hEq
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeChosenLogDerivative432
