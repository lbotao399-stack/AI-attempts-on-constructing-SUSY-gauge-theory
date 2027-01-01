import Step05ActualNativeFlatRootedReadCore432
import Step05ActualNativeFlatQuadraticDerivative432
import ActualOldRawFramePhysicalSineJet432
import ActualOldNativeRootedLinearMap432
import ActualOldNativeRawPairReverse432
import Step05ActualNativeFlatPathDerivative432
import Step05ActualNativeGaugeRootedDerivative432
import Step05ActualNativeRawCenterFlatAllSitesCondition432
import Step05ReboundOriginalRtotCore432
import Step05ActualNativePureGaugeInput432
import Step05ActualNativeRawJointNoiseHomogeneous432
import Step05ReboundOriginalX0Core432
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
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ


theorem rawTopNativeFlatRootedDerivative432(v:A)(y:Site M.val)(i:I)(c:Fin 3)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀i j o,((G).pairPath y i j o).length≤K):
    HasDerivAt (fun s:ℝ=>actualOldQuaternionRead432 (rawRootedMin432 G (V (s • v)) y i) c)
      (rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v y i c-
      rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v y ((G).root y) c) 0:=by
  let a:=fun _ : Site M.val=>Classical.choice (inferInstance:Nonempty TagA)
  let B:=3*‖v‖
  let f:=fun s:ℝ=>actualOldQuaternionRead432 (rawRootedMin432 G (V (s • v)) y i) c
  let g:=fun s:ℝ=>actualOldRawFrameSineResponse432 G (V (s • v)) y c i-
    actualOldRawFrameSineResponse432 G (V (s • v)) y c ((G).root y)
  have hg:= (rawTopNativeFlatFrameResponseDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v y i c).sub
    (rawTopNativeFlatFrameResponseDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v y ((G).root y) c)
  have hs:ContDiffAt ℝ ⊤ (fun s:ℝ=>s • v) 0:=by fun_prop
  have hs0:(0:ℝ) • v=0:=zero_smul _ _
  have ht:Tendsto (fun s:ℝ=>s • v) (𝓝 0) (𝓝 0):=by simpa [hs0] using hs.continuousAt.tendsto
  have hOK:rawSiteOK432 G U0 y:=actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ
  have hev:∀ᶠ t in 𝓝 (0:A),rawSiteOK432 G (V t) y:=by
    have hopen:IsOpen {u:Config N.val|rawSiteOK432 G u y}:=
      actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
    exact (actualOldPhysicalInsertedFieldContinuous432 U0).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (by simpa [actualOldPhysicalInsertedFieldZero432] using hOK))
  have hsmall':∀ᶠ s in 𝓝 (0:ℝ),13*(K:ℝ)*(B*|s|)<1:=by
    have hC:ContinuousAt (fun s:ℝ=>13*(K:ℝ)*(B*|s|)) 0:=by fun_prop
    exact hC.eventually_lt continuousAt_const (by simp)
  have hzero:f 0=g 0:=by
    unfold f g actualOldRawFrameSineResponse432
    rw [hs0,actualOldPhysicalInsertedFieldZero432,actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall]
    have hz:(fun e:Link N.val=>curvature (U0 e) c)=0:=by
      funext e
      fin_cases c <;> simp [curvature,colorCoeff,traceReal,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,quat,fund_one]
    rw [←actualOldNativeFrameResponseMapRead432,←actualOldNativeFrameResponseMapRead432,hz,map_zero,map_zero,sub_self]
    fin_cases c <;> simp [actualOldQuaternionRead432,fund_one]
  apply rawTopNativeFlatQuadraticDerivative432 f g _ (196*((K:ℝ)*B)^2) hzero hg
  filter_upwards [ht.eventually hev,hsmall'] with s hpass hsmallS
  have hh:=actualOldRawFrameRootedSineJet432 G (V (s • v)) a y hpass
    actualOldNativeRawReverseOrderEquiv432 (actualOldNativeSharedRawPairReverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (V (s • v)) y)
    (actualOldNativeSharedRawPairSelf432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (V (s • v)) y)
    K (B*|s|) (by positivity) hsmallS hLen
    (fun i j o e _=>rawTopNativeFlatLinkChordBound432 v s e) c i
  rw [rawSelectedFrame432,if_pos hpass,curvature,rawTopNativeColorQuaternionRead432] at hh
  unfold f g
  convert hh using 1
  simp [mul_pow,sq_abs]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFlatRootedDerivative432
