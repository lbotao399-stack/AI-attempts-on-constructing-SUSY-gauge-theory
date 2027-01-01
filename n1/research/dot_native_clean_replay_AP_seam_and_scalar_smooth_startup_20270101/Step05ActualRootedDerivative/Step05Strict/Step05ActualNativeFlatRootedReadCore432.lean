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
open XuGap.ActualNativeAdjointPathLipschitz851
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


def rawTopNativeFlatFrameResponse432(v:A)(y:Site M.val)(i:I)(c:Fin 3):ℝ:=
  frameResponse ((G).site y) ((G).pairPath y) (actualOldUniformReference432 FrameOrder) (fun e=>v (e,c)) i

theorem rawTopNativeFrameExpDisplacement432 (v:Fin 3→ℝ):
    chord (actualFrameExpGroup v)≤∑a,|v a|:=by
  let s:=∑a,v a^2
  let ρ:=Real.sqrt s
  have hs:0≤s:=Finset.sum_nonneg fun a _=>sq_nonneg (v a)
  have hr:ρ^2=s:=Real.sq_sqrt hs
  have hr0:0≤ρ:=Real.sqrt_nonneg _
  have hch:=chord_sq (actualFrameExpGroup v)
  have hread:(fundamental (actualFrameExpGroup v) 0 0).re=Real.cos ρ:=by
    rw [actualFrameExpGroupMatrix,actualFrameExpQuat]
    change (quat (actualFrameCosSeries s) _ _ _ 0 0).re=Real.cos ρ
    simp [quat,Complex.mul_re]
    rw [←hr,actualFrameCosSquareEval]
  rw [hread] at hch
  have hc : 1-ρ^2/2 ≤ Real.cos ρ := Real.one_sub_sq_div_two_le_cos
  have hnon:0≤chord (actualFrameExpGroup v):=Real.sqrt_nonneg _
  have hprice:chord (actualFrameExpGroup v)≤ρ:=by nlinarith
  apply hprice.trans
  have hsum:0≤∑a:Fin 3,|v a|:=Finset.sum_nonneg fun a _=>abs_nonneg _
  apply (sq_le_sq₀ hr0 hsum).mp
  rw [hr]
  simp only [s,Fin.sum_univ_three]
  have h0:=abs_nonneg (v 0)
  have h1:=abs_nonneg (v 1)
  have h2:=abs_nonneg (v 2)
  nlinarith [mul_nonneg h0 h1,mul_nonneg h0 h2,mul_nonneg h1 h2,
    sq_abs (v 0),sq_abs (v 1),sq_abs (v 2)]


theorem rawTopNativeFlatLinkChordBound432(v:A)(s:ℝ)(e:Link N.val):
    chord (V (s • v) e)≤3*‖v‖ * |s|:=by
  have he:V (s • v) e=actualFrameExpGroup (s • fun c=>v (e,c)):=by simp [actualOldPhysicalInsertedField432];rfl
  rw [he]
  have h:=rawTopNativeFrameExpDisplacement432 (s • fun c=>v (e,c))
  refine h.trans ?_
  calc
    _≤∑c:Fin 3,|s| * ‖v‖:=Finset.sum_le_sum (fun c _=>by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v (e,c)) (abs_nonneg _))
    _=_:=by simp;ring

theorem rawTopNativeFlatCurvatureDerivative432(v:A)(c:Fin 3):
    HasDerivAt (fun s:ℝ=>(fun e:Link N.val=>curvature (V (s • v) e) c)) (fun e=>v (e,c)) 0:=by
  apply hasDerivAt_pi.mpr
  intro e
  have hs:ContDiffAt ℝ ⊤ (fun s:ℝ=>actualOldQuaternionRead432 (V (s • v) e) c) 0:=by
    have hh:=rawTopNativeFlatLinkSmooth432 v e
    fin_cases c
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hh 0 1)
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ (hh 0 1)
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hh 0 0)
  have hd:deriv (fun s:ℝ=>actualOldQuaternionRead432 (V (s • v) e) c) 0=v (e,c):=by
    have h:=congrFun (rawTopNativeFlatLinkReadDerivative432 v e) c
    rw [deriv_pi (fun k=>by
      have hh:=rawTopNativeFlatLinkSmooth432 v e
      fin_cases k
      · exact (Complex.imCLM.contDiff.contDiffAt.comp _ (hh 0 1)).differentiableAt (by simp)
      · exact (Complex.reCLM.contDiff.contDiffAt.comp _ (hh 0 1)).differentiableAt (by simp)
      · exact (Complex.imCLM.contDiff.contDiffAt.comp _ (hh 0 0)).differentiableAt (by simp))] at h
    exact h
  have hh:HasDerivAt (fun s:ℝ=>actualOldQuaternionRead432 (V (s • v) e) c) (v (e,c)) 0:=by
    rw [←hd]
    exact (hs.differentiableAt (by simp)).hasDerivAt
  simpa [curvature,rawTopNativeColorQuaternionRead432] using hh

theorem rawTopNativeFlatFrameResponseDerivative432(v:A)(y:Site M.val)(i:I)(c:Fin 3):
    HasDerivAt (fun s:ℝ=>actualOldRawFrameSineResponse432 G (V (s • v)) y c i)
      (rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v y i c) 0:=by
  let f:=actualOldNativeFrameResponseMap432 ((G).site y) ((G).pairPath y) (actualOldUniformReference432 FrameOrder) i
  have hh:=f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (rawTopNativeFlatCurvatureDerivative432 v c)
  simpa [f,Function.comp_def,actualOldNativeFrameResponseMapRead432,rawTopNativeFlatFrameResponse432,actualOldRawFrameSineResponse432] using hh


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFlatLinkChordBound432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFlatFrameResponseDerivative432
