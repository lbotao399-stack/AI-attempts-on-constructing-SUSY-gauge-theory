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

theorem rawTopNativeGaugeCenterDerivative432(q:RawTopOriginalGaugeSite432 N→ℝ)
    (rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(y:Site M.val):
    deriv (fun s=>ψ y (rawTopNativeGaugeInput432 q s)) 0=
      (fun c=>rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c-
        q ((G).site y ((G).root y),c)):=by
  let u:=fun (s:ℝ)(d:Fin step.J→(Fin 4→Fin step.L))=>
    rawRootedMin432 G (V (rawTopNativeGaugeInput432 q s)) y (rawTopOriginalCenterSample432 G y d)
  let z:=fun s:ℝ=>ψ y (rawTopNativeGaugeInput432 q s)
  have hu0:∀d,u 0 d=1:=by
    intro d
    simp only [u,rawTopNativeGaugeInputZero432,actualOldPhysicalInsertedFieldZero432]
    exact actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall _
  have hu:∀d i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (u s d) i j) 0:=fun d i j=>
    rawTopNativeGaugeRootedReadSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q hδ hsmall y
      (rawTopOriginalCenterSample432 G y d) i j
  have hz0:z 0=0:=by simp [z,rawTopNativeGaugeInputZero432,hψ0]
  have hz:ContDiffAt ℝ ⊤ z 0:=by
    have hh:=hψ y
    rw [←rawTopNativeGaugeInputZero432 q] at hh
    exact hh.comp 0 (rawTopNativeGaugeInputSmooth432 q)
  have ht:Tendsto (rawTopNativeGaugeInput432 q) (𝓝 0) (𝓝 0):=by
    simpa [rawTopNativeGaugeInputZero432] using (rawTopNativeGaugeInputSmooth432 q).continuousAt.tendsto
  have hcenter:∀ᶠ s in 𝓝 (0:ℝ),actualOldCompactCenterEquation432 u (s,z s)=0:=by
    filter_upwards [ht.eventually he] with s hs
    have hc:=(hs y).2.2.2
    rw [(hs y).1] at hc
    funext i
    simpa [actualOldCompactCenterEquation432,u,z,Finset.sum_apply,rawTopOriginalCompactLog432,actualOldCompactLogVector432] using hc i
  have hv:=actualOldCompactCenterDerivativeAverage432 u hu0 hu z hz0 hz hcenter
  change deriv z 0=_
  rw [hv]
  have hroot:∀d,deriv (fun s=>actualOldQuaternionRead432 (u s d)) 0=
      (fun c=>q ((G).site y ((G).root y),c)-q ((G).site y (rawTopOriginalCenterSample432 G y d),c)):=
    fun d=>rawTopNativeGaugeRootedReadDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q hδ hsmall y _
  simp_rw [hroot]
  funext c
  simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  unfold rawTopNativeGaugeAverage432
  have hn:(Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)≠0:=by exact_mod_cast (Fintype.card_ne_zero)
  rw [Finset.card_univ]
  field_simp
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeCenterDerivative432
