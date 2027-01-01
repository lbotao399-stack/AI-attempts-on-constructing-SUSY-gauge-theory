import Step05ActualNativeUniformIBorelData432
import Step05ActualNativeUniformIBasedStationaryUnique432
import ActualOldNativeJointBasedFrameIFT432
/-! Actual same chosen Borel frame weak finite bank enters a fixed
ambient local uniqueness chart at radius chosen before physical volume. -/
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
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff
open Filter Topology
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Bank"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I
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
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn


/-! At any genuinely weak physical U0, choose IFT at its ACTUAL
same Borel bank/log (not a fixed-I radius about flat). Uniform H0
chart injectivity compares every nearby actual Borel log to this
local smooth ψ. The needed weak radius is entirely cardinal-uniform;
only the open differentiability neighborhood may depend on U0. -/
include axialDecode member decode δF δQ Cn in
theorem rawTopNativeActualUniformIBorelLocalBranch432(y:Site M.val)(U0:Config N.val)(ε ρ:ℝ)
    (hε:0<ε)(hεδ:ε<δF)(hεu:ε≤actualOldNativeUniformDeltaF432)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hερ:ε<ρ)(hlogρ:3*actualOldNativeUniformLogBound432 ε<ρ)
    (hH:∀A:Bank,∀z:Z,‖A-actualOldBasedFlatBank432‖<ρ→‖z‖<ρ→‖actualOldBasedJacobian432 A z-frameH0‖≤(1/2:ℝ))
    (hNear:∀ᶠ U in 𝓝 U0,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)≤ε):
    ∃ψ:Bank→Z,ψ (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U0)=actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U0 y∧
      ContDiffAt ℝ ⊤ ψ (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U0)∧
      (∀ᶠ A in 𝓝 (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U0),actualOldBasedFrameY432 A (ψ A)=0)∧
      (∀ᶠ U in 𝓝 U0,ψ (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U)=actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y∧rawSiteOK432 G U y):=by
  let F:=actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y
  let z:=fun U:Config N.val=>actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y
  have hd0:=rawTopNativeActualWeakBorelData432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y U0 ε hε.le hεδ hεu hsmall hNear.self_of_nhds
  have hH0:IsUnit (actualOldBasedJacobian432 (F U0) (z U0)).det:=
    actualOldFrameH0CloseIsUnit432 _ (hH _ _ (hd0.1.trans_lt hερ) (hd0.2.1.trans_lt hlogρ))
  obtain ⟨ψ,h0,hψ,hEq,_⟩:=actualOldNativeJointBasedFrameIFT432 _ _ hd0.2.2.1 hH0
  refine ⟨ψ,h0,hψ,hEq,?_⟩
  have hF:Continuous F:=actualOldNativePhysicalBasedBankContinuous432 (hNM:=hNM) T y
  have hEqU:∀ᶠ U in 𝓝 U0,actualOldBasedFrameY432 (F U) (ψ (F U))=0:=
    hF.continuousAt.tendsto.eventually hEq
  have hψU:ContinuousAt (ψ∘F) U0:=hψ.continuousAt.comp hF.continuousAt
  have hψ0:‖ψ (F U0)‖<ρ:=by rw [h0];exact hd0.2.1.trans_lt hlogρ
  have hψNear:∀ᶠ U in 𝓝 U0,‖ψ (F U)‖<ρ:=hψU.norm.eventually_lt continuousAt_const hψ0
  filter_upwards [hNear,hEqU,hψNear] with U hW hYU hψU'
  have hd:=rawTopNativeActualWeakBorelData432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y U ε hε.le hεδ hεu hsmall hW
  refine ⟨?_,hd.2.2.2⟩
  apply rawTopNativeActualBasedWeakStationaryUnique432 (F U) (Metric.ball (0:Z) ρ) (convex_ball _ _)
    (fun zz hzz=>hH _ zz (hd.1.trans_lt hερ) (by simpa [Metric.mem_ball,dist_zero_right] using hzz))
  · simpa [Metric.mem_ball,dist_zero_right] using hψU'
  · simpa [Metric.mem_ball,dist_zero_right] using hd.2.1.trans_lt hlogρ
  · rw [hYU,hd.2.2.1]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualUniformIBorelLocalBranch432
