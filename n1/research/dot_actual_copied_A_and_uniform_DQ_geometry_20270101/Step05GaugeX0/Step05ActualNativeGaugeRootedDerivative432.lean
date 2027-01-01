import Step05ActualNativeRtotGaugeCurve432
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

theorem rawTopNativeGaugeInputSmooth432(q:RawTopOriginalGaugeSite432 N→ℝ):
    ContDiffAt ℝ ⊤ (rawTopNativeGaugeInput432 q) 0:=by
  apply contDiffAt_pi'
  intro e
  let u:=rawTopNativeGaugePair432 q e.1.1 (advance e.1.1 e.1.2)
  have hu:=actualOldCompactLogSmoothAtIdentity432 0 u
    (rawTopNativeGaugePairZero432 q _ _) (rawTopNativeGaugePairRead432 q _ _)
  exact (contDiffAt_pi.mp hu) e.2

theorem rawTopNativeGaugeRootedIdentity432(q:RawTopOriginalGaugeSite432 N→ℝ)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(y:Site M.val)(i:I)(s:ℝ):
    rawRootedMin432 G (actualOldLocalGaugeField432 (rawTopNativeGaugeCurve432 q s) (fun _=>1)) y i=
      rawTopNativeGaugePair432 q ((G).site y ((G).root y)) ((G).site y i) s:=by
  let g:=rawTopNativeGaugeCurve432 q s
  let a:Site M.val→TagA:=fun _=>Classical.choice inferInstance
  have hOK:=actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ
  have hgOK:rawSiteOK432 G (actualOldLocalGaugeField432 g U0) y:=
    (actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U0 y).2 hOK
  have hs:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsm,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδ.le hsmall
  have he:=actualOldNativeSharedRawUniformFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    actualOldNativeRawBorelUniformRadius432 hδ.le hερ hsm hBρ hBπ (hs.2.2.2 I) g U0 a y i
  simp only [rawSelectedFrame432,if_pos hgOK,if_pos hOK] at he
  have hz:rawRootedMin432 G U0 y i=1:=actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall i
  rw [hz,mul_one] at he
  exact he

theorem rawTopNativeGaugeRootedReadDerivative432(q:RawTopOriginalGaugeSite432 N→ℝ)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(y:Site M.val)(i:I):
    deriv (fun s=>actualOldQuaternionRead432 (rawRootedMin432 G
      (actualOldPhysicalInsertedField432 (fun _=>1) (rawTopNativeGaugeInput432 q s)) y i)) 0=
      (fun c=>q ((G).site y ((G).root y),c)-q ((G).site y i,c)):=by
  have he:(fun s:ℝ=>actualOldQuaternionRead432 (rawRootedMin432 G
      (actualOldPhysicalInsertedField432 (fun _=>1) (rawTopNativeGaugeInput432 q s)) y i))=ᶠ[𝓝 0]
      (fun s=>actualOldQuaternionRead432 (rawTopNativeGaugePair432 q ((G).site y ((G).root y)) ((G).site y i) s)):=by
    filter_upwards [rawTopNativeGaugeInputExact432 q] with s hs
    rw [hs,rawTopNativeGaugeRootedIdentity432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q hδ hsmall]
  rw [he.deriv_eq,rawTopNativeGaugePairReadDerivative432]

theorem rawTopNativeGaugeRootedReadSmooth432(q:RawTopOriginalGaugeSite432 N→ℝ)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(y:Site M.val)(i:I)(a b:Fin 2):
    ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (rawRootedMin432 G
      (actualOldPhysicalInsertedField432 (fun _=>1) (rawTopNativeGaugeInput432 q s)) y i) a b) 0:=by
  have hh:=actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (fun _=>1) y
    hδ.le hsmall (actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ) i a b
  rw [←rawTopNativeGaugeInputZero432 q] at hh
  exact hh.comp 0 (rawTopNativeGaugeInputSmooth432 q)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeInputSmooth432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeRootedIdentity432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeRootedReadDerivative432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeRootedReadSmooth432
