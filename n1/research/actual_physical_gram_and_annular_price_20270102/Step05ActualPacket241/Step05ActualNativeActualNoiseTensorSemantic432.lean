import Step05ActualNativeActualNoiseBondTracePrice432
import Step05ActualNativeJointAllDerivativeTensor432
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

/-! Exact original all-bond physical noise Taylor coefficient as the
sum of its actual ordered numbered local tensor. Individual tensor
entries are priced by the genuine fixed six-factor derivative bound. -/
def rawTopNativeActualNoiseBondTensor432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val)(k:ℕ)(q:Fin k→RawTopNativeJointAllSlot432 N M):ℝ:=
  rawTopNativeJointAllDerivativeTensor432 N M
    (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) k q

theorem rawTopNativeActualNoiseTensorSemantic432(κ rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (k:ℕ)(p:X)
    (hs:∀e:Link M.val,ContDiffAt ℝ k (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0):
    (iteratedFDeriv ℝ k (rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ)
      0 (fun _=>p))/(k.factorial:ℝ)=
    (κ/2)*∑e:Link M.val,∑q:Fin k→RawTopNativeJointAllSlot432 N M,
      rawTopNativeActualNoiseBondTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e k q*
        ∏t:Fin k,rawTopNativeJointAllRead432 N M p (q t):=by
  classical
  let f:=fun e:Link M.val=>rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e
  have he:rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ=
      (fun p:X=>(κ/2) • ∑e:Link M.val,f e p):=by
    funext p
    exact rawTopNativeActualNoiseBondTraceLiteral432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ p
  let g:X→ℝ:=fun p=>∑e:Link M.val,f e p
  have hg:ContDiffAt ℝ k g 0:=ContDiffAt.sum (fun e _=>hs e)
  have he':rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ=(κ/2) • g:=he
  rw [he',iteratedFDeriv_const_smul_apply hg]
  unfold g
  rw [iteratedFDeriv_fun_sum_apply (fun e _=>hs e)]
  simp only [ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.sum_apply,smul_eq_mul]
  rw [mul_div_assoc,Finset.sum_div]
  apply congrArg (fun z:ℝ=>(κ/2)*z)
  apply Finset.sum_congr rfl
  intro e _
  exact rawTopNativeJointAllDerivativeTensorDiagonal432 N M (f e) k p

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseTensorSemantic432
