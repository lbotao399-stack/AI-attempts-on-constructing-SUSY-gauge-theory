import Step05ActualNativeActualNoiseFullFactorPrice432
import Step05ActualNativeActualNoiseTensorSemantic432
import Step05ActualNativeActualNoiseBondTracePrice432
import Step05ActualNativeActualCenterUniformPrice432
import Step05ActualNativeActualPredictorFromRootedPrice432
import Step05ActualNativeJointCoarseColorRead432
import Step05ActualNativeRawJointNoiseMultivariate432
import Step05ActualNativeFixedJointNoiseTrace432
import Step05ActualNativeFinitePiLocalJetCap432
import Step05ActualNativeRawPredictorFlatValue432
import Step05ActualNativeRawCenterFlatAllSites432
import ActualOldNativeRawPhysicalUniformMean432
import Step05ActualOriginalNormalizedMeanGeneric432
import ActualOldNativeChosenLogBasedMin432
import ActualOldNativeRawSelectedFrameFromBasedLogs432
import Step05ActualOriginalProtectedRootSmoothCore432


/-! Actual chosen compact log branch on complete inserted
physical input, not a freely supplied continuous log selection.
Uniform rawSiteOK persists, the actual h/c logs remain in a
single uniform weak chart and satisfy Y=0. The smooth IFT branch
must equal them locally by the same chart's injectivity. The
multivariate smoothness is on the original stored-link input. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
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
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "X" => RawTopActualJointAllInput432 N M

local notation "Dsample"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Ssample"=>Dsample→(Fin 3→ℝ)

/-! Complete genuine original selected compact bond tensor pointwise
price, all six factors supplied by the actual fixed branch geometry.
No generic predictor or center derivative callback remains. -/
theorem rawTopNativeActualNoiseTensorPoint432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (P:ℕ)(hLift:∀i j,|T.lift i j|≤(P:ℤ))(φ:Ssample→(Fin 3→ℝ))(hφ0:φ 0=0)
    (hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:Ssample),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(e:Link M.val):
    let D:=rawTopNativeActualNoiseFactorConst432 (step:=step) ψ h0 hψ φ hφ*(1+P+step.L:ℝ)
    let f:=rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e
    ContDiffAt ℝ ⊤ f 0∧∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀q:Fin k→RawTopNativeJointAllSlot432 N M,
      |rawTopNativeActualNoiseBondTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e k q|≤
        (rawTopNativeActualNoiseTraceConst432*D)^k/(k.factorial:ℝ):=by
  intro D f
  have h:=rawTopNativeActualNoiseFullFactorPrice432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ h0 hψ hUniq hδ hsmall hQpos hδQ
    P hLift φ hφ0 hφ rad hUnique a b e
  have hTrace:=rawTopNativeActualNoiseBondTracePrice432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e D h.1
    (fun j=>(h.2 j).2.1) (fun j=>(h.2 j).1) (fun j=>(h.2 j).2.2)
  refine ⟨hTrace.1,?_⟩
  intro k hk hk4 q
  unfold rawTopNativeActualNoiseBondTensor432
  exact rawTopNativeJointAllDerivativeTensorPoint432 N M f k _
    (by
      have hC:1≤rawTopNativeActualNoiseTraceConst432:=(Classical.choose_spec rawTopNativeFixedJointNoiseTracePrice432).1
      exact pow_nonneg (mul_nonneg (by linarith) (by linarith [h.1])) _)
    (hTrace.2 k hk hk4) q

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseTensorPoint432
