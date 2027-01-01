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

theorem rawTopNativeCenterGeneralDerivative432(v:A)
    (rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(y:Site M.val):
    deriv (fun s:ℝ=>ψ y (s • v)) 0=
      -((Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹) •
        ∑d:Fin step.J→(Fin 4→Fin step.L),deriv (fun s:ℝ=>
          actualOldQuaternionRead432 (rawRootedMin432 G (V (s • v)) y (rawTopOriginalCenterSample432 G y d))) 0:=by
  let u:=fun (s:ℝ)(d:Fin step.J→(Fin 4→Fin step.L))=>
    rawRootedMin432 G (V (s • v)) y (rawTopOriginalCenterSample432 G y d)
  let z:=fun s:ℝ=>ψ y (s • v)
  have hv:ContDiffAt ℝ ⊤ (fun s:ℝ=>s • v) 0:=by fun_prop
  have hv0:(0:ℝ) • v=0:=zero_smul _ _
  have hu0:∀d,u 0 d=1:=by
    intro d
    simp only [u,hv0,actualOldPhysicalInsertedFieldZero432]
    exact actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall _
  have hOK:rawSiteOK432 G U0 y:=actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ
  have hu:∀d i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (u s d) i j) 0:=by
    intro d i j
    have hh:=actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U0 y hδ.le hsmall hOK
        (rawTopOriginalCenterSample432 G y d) i j
    rw [←hv0] at hh
    exact hh.comp (0:ℝ) hv
  have hz0:z 0=0:=by simp [z,hv0,hψ0]
  have hz:ContDiffAt ℝ ⊤ z 0:=by
    have hh:=hψ y
    rw [←hv0] at hh
    exact hh.comp (0:ℝ) hv
  have ht:Tendsto (fun s:ℝ=>s • v) (𝓝 0) (𝓝 0):=by simpa [hv0] using hv.continuousAt.tendsto
  have hcenter:∀ᶠ s in 𝓝 (0:ℝ),actualOldCompactCenterEquation432 u (s,z s)=0:=by
    filter_upwards [ht.eventually he] with s hs
    have hc:=(hs y).2.2.2
    rw [(hs y).1] at hc
    funext i
    simpa [actualOldCompactCenterEquation432,u,z,Finset.sum_apply,rawTopOriginalCompactLog432,actualOldCompactLogVector432] using hc i
  exact actualOldCompactCenterDerivativeAverage432 u hu0 hu z hz0 hz hcenter

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCenterGeneralDerivative432
