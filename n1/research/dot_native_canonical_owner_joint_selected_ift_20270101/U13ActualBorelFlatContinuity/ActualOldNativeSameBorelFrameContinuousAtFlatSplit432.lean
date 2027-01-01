import ActualOldNativeBasedChordEventuallySmall432
import ActualOldSameBorelWeakLogCap432
/-! Continuity at the exact identity field of the same physical Borel
selected frame, by its actual uniform weak cap, not a new selector. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators Matrix.Norms.Operator
open Filter Topology
set_option maxHeartbeats 2000000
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
include axialDecode member decode δF δQ Cn in
theorem actualOldNativeSameBorelFrameContinuousAtFlat432 (y:Site M.val):
    ContinuousAt (fun U:Config N.val=>actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y) (fun _=>1):=by
  unfold ContinuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C:ℝ:=3*(Real.pi/2)*(Real.pi/2+2)*12
  have hC:0≤C:=by dsimp [C];positivity
  let a:=min actualOldNativeUniformDeltaF432 (ε/(1+C))
  have ha:0<a:=lt_min actualOldNativeUniformThresholdSpec432.2.1 (div_pos hε (by linarith))
  -- Use the open neighborhood of the exact identity, then convert to the metric form below.
  have hnear:=actualOldNativeBasedChordEventuallySmall432 (hNM:=hNM) T y (T.order y) a ha
  have hc:∀ᶠ U:Config N.val in 𝓝 (fun _=>1),
    dist (actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y)
      (actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (fun _=>1) y)<ε:=by
    filter_upwards [hnear] with U hU
    have hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 (actualOldLocalGaugeField432 (fun _=>1) U)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)≤a:=by
      have he:actualOldLocalGaugeField432 (fun _=>1) U=U:=by funext e;simp [actualOldLocalGaugeField432]
      rw [he];intro i j o;exact (hU i j o).le
    have hcap:=actualOldSameBorelWeakLogCap432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      (fun _=>1) U y a ha.le (min_le_left _ _) hW
    rw [actualOldNativeFrameLogGaugeOne432] at hcap
    rw [actualOldNativeSameBorelFlatFrameZero432,dist_zero_right]
    apply hcap.trans_lt
    have he:3*actualOldNativeUniformLogBound432 a=C*a:=by unfold actualOldNativeUniformLogBound432 C;ring
    rw [he]
    have hb:a≤ε/(1+C):=min_le_right _ _
    apply (mul_le_mul_of_nonneg_left hb hC).trans_lt
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by linarith : 0<1+C)).2
    nlinarith
  exact hc
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelFrameContinuousAtFlat432
