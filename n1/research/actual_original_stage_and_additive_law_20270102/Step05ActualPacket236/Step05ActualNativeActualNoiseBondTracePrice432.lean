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

def rawTopNativeActualNoiseBondFactors432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val)(p:X):RawTopNativeJointNoiseFactors432:=
  let Uf:=V p.1
  let Φ:=fun y=>actualFrameExpGroup (fun c=>p.2.1 (y,c))
  let Uc:=fun e=>actualFrameExpGroup (fun c=>p.2.2 (e,c))
  let c:=fun y=>rawTopOriginalCenter432 G rad Uf y
  let Q:=rawPredictor432 G Uf a b hδQ
  let z:=advance e.1 e.2
  ![fundamental (Uc e),fundamental (Φ z),fundamental (c z),fundamental ((Q e)⁻¹),
    fundamental ((c e.1)⁻¹),fundamental ((Φ e.1)⁻¹)]

theorem rawTopNativeActualNoiseBondTraceLiteral432(κ rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (p:X):rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ p=
    (κ/2)*∑e:Link M.val,rawTopNativeFixedJointNoiseTrace432
      (rawTopNativeActualNoiseBondFactors432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e p):=by
  unfold rawTopNativeJointNoiseField432
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  unfold rawTopNativeActualNoiseBondFactors432
  dsimp only
  rw [rawTopNativeFixedJointNoiseTraceExact432]
  rfl

def rawTopNativeActualNoiseTraceConst432:ℝ:=Classical.choose rawTopNativeFixedJointNoiseTracePrice432

theorem rawTopNativeActualNoiseBondTracePrice432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val)(D:ℝ)(hD:1≤D)
    (hf:∀j:Fin 6,ContDiffAt ℝ ⊤ (fun p:X=>rawTopNativeActualNoiseBondFactors432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e p j) 0)
    (h0:∀j:Fin 6,rawTopNativeActualNoiseBondFactors432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e 0 j=1)
    (hJet:∀j:Fin 6,∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k
      (fun p:X=>rawTopNativeActualNoiseBondFactors432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e p j) 0‖≤D^k):
    let f:=rawTopNativeActualNoiseBondFactors432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e
    ContDiffAt ℝ ⊤ (rawTopNativeFixedJointNoiseTrace432∘f) 0∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k (rawTopNativeFixedJointNoiseTrace432∘f) 0‖≤(rawTopNativeActualNoiseTraceConst432*D)^k:=by
  intro f
  have hs:ContDiffAt ℝ ⊤ f 0:=contDiffAt_pi' hf
  have hz:f 0=(fun _=>1):=funext h0
  have hF(k:ℕ)(hk1:1≤k)(hk4:k≤4):‖iteratedFDeriv ℝ k f 0‖≤D^k:=
    rawTopNativeFinitePiLocalJetCap432 f k 0 _ (by positivity) (hs.of_le (by simp)) (fun j=>hJet j k hk1 hk4)
  obtain ⟨_,hC⟩:=Classical.choose_spec rawTopNativeFixedJointNoiseTracePrice432
  exact ⟨rawTopNativeFixedJointNoiseTraceSmooth432.contDiffAt.comp _ hs,hC X f 0 hz hs D hD hF⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseBondTraceLiteral432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseBondTracePrice432
