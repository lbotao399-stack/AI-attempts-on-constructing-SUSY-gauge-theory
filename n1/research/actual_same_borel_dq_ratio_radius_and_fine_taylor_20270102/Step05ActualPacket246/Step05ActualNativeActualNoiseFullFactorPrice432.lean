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

def rawTopNativeActualNoiseFactorConst432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (φ:Ssample→(Fin 3→ℝ))(hφ:ContDiffAt ℝ ⊤ φ 0):ℝ:=
  1+rawTopNativeFixedColorJetConst432+rawTopNativeFixedCenterPriceConst432 φ hφ*rawTopNativeActualRootedPriceConst432 ψ h0 hψ+
    rawTopNativeActualPredictorPriceConst432 ψ h0 hψ

/-! All six actual physical selected bond factors have one genuine
stage price, fixed only by the finite ambient based/sample branches
and actual stage geometry, not by the period. -/
theorem rawTopNativeActualNoiseFullFactorPrice432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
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
    let f:=rawTopNativeActualNoiseBondFactors432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e
    1≤D∧∀j:Fin 6,f 0 j=1∧ContDiffAt ℝ ⊤ (fun p:X=>f p j) 0∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k (fun p:X=>f p j) 0‖≤D^k:=by
  intro D f
  let Bc:=rawTopNativeFixedCenterPriceConst432 φ hφ*rawTopNativeActualRootedPriceConst432 ψ h0 hψ
  let Bq:=rawTopNativeActualPredictorPriceConst432 ψ h0 hψ
  let Bf:=rawTopNativeFixedColorJetConst432
  have hCenter(y:Site M.val):=rawTopNativeActualCenterUniformPrice432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
    ψ h0 hψ hUniq hδ hsmall P hLift φ hφ0 hφ rad hUnique
  have hPred:=rawTopNativeActualPredictorFromRootedPrice432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ h0 hψ hUniq hδ hsmall hQpos hδQ P hLift a e b
  have hBc:1≤Bc:=(hCenter e.1).1
  have hBq:1≤Bq:=hPred.1
  have hBf:1≤Bf:=rawTopNativeFixedColorJetConstOne432
  have hD:1≤D:=by unfold D rawTopNativeActualNoiseFactorConst432;nlinarith
  have hDc:Bc*(1+P:ℝ)≤D:=by unfold D rawTopNativeActualNoiseFactorConst432;nlinarith
  have hDq:Bq*(1+P+step.L:ℝ)≤D:=by unfold D rawTopNativeActualNoiseFactorConst432;nlinarith
  have hDf:Bf≤D:=by unfold D rawTopNativeActualNoiseFactorConst432;nlinarith
  let c:=fun (y:Site M.val) (t:A)=>rawTopOriginalCenter432 G rad (V t) y
  let Q:=fun t:A=>rawPredictor432 G (V t) a b hδQ e
  have hc(y:Site M.val)(s:Bool):=
    rawTopNativeJointFineGroupJet432 N M (c y) s D hD (hCenter y).2.1 (hCenter y).2.2.1
      (fun k hk hk4=>(hCenter y).2.2.2 k hk hk4 |>.trans (pow_le_pow_left₀ (by positivity) hDc _))
  have hq(s:Bool):=rawTopNativeJointFineGroupJet432 N M Q s D hD hPred.2.1 hPred.2.2.1
      (fun k hk hk4=>(hPred.2.2.2 k hk hk4).trans (pow_le_pow_left₀ (by positivity) hDq _))
  have hF(y:Site M.val)(s:Bool):=rawTopNativeJointFrameColorJet432 N M y s
  have hU(s:Bool):=rawTopNativeJointStrikeColorJet432 N M e s
  refine ⟨hD,?_⟩
  intro j
  fin_cases j
  · exact ⟨(hU true).1,(hU true).2.1,fun k hk hk4=>(hU true).2.2 k hk hk4 |>.trans (pow_le_pow_left₀ (by positivity) hDf _)⟩
  · exact ⟨(hF (advance e.1 e.2) true).1,(hF (advance e.1 e.2) true).2.1,fun k hk hk4=>(hF (advance e.1 e.2) true).2.2 k hk hk4 |>.trans (pow_le_pow_left₀ (by positivity) hDf _)⟩
  · exact hc (advance e.1 e.2) true
  · exact hq false
  · exact hc e.1 false
  · exact ⟨(hF e.1 false).1,(hF e.1 false).2.1,fun k hk hk4=>(hF e.1 false).2.2 k hk hk4 |>.trans (pow_le_pow_left₀ (by positivity) hDf _)⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseFullFactorPrice432
