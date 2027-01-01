import Step05ActualNativeRawX0Multivariate432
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

theorem rawTopNativeX0Action432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>1) a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(q:RawTopOriginalGaugeSite432 N)(v:Y):
    (rawTopOriginalX0432 N M G rad step *ᵥ v) q=
      -(fderiv ℝ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) 0 v):=by
  classical
  let d:=fderiv ℝ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) 0
  let e:=rawTopOriginalNativeUnit432 N M
  have hBasis:(∑j:RawTopOriginalJointTangent432 N M,(v j) • e j)=v:=by
    funext k
    cases k <;> simp [e,rawTopOriginalNativeUnit432,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Matrix.mulVec,dotProduct]
  simp_rw [rawTopNativeX0Derivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ he hδ hsmall q]
  change (∑ j:RawTopOriginalJointTangent432 N M,-(d (e j))*v j)=-(d v)
  calc
    _= -(∑j:RawTopOriginalJointTangent432 N M,d ((v j) • e j)):=by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul]
      ring
    _=-(d v):=by rw [←map_sum,hBasis]

theorem actualOldNativeRawNoiseAndX0SameRadius432(κ:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (hMember:∀x:Site N.val,∃! i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x):
    ∃rad:ℝ,0<rad∧
      ContDiffAt ℝ ⊤ (rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ) 0∧
      (∀q:RawTopOriginalGaugeSite432 N,ContDiffAt ℝ ⊤ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) 0)∧
      (∀q:RawTopOriginalGaugeSite432 N,∀v:Y,(rawTopOriginalX0432 N M G rad step *ᵥ v) q=
        -(fderiv ℝ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) 0 v))∧
      (∀x:Site N.val,(G).site (rawTopOriginalJointParent432 N M step x)
        (rawTopOriginalJointMember432 N M G step x)=x):=by
  obtain ⟨rad,hr,ψ,hψ0,hψ,he⟩:=actualOldNativeRawCenterFlatAllSites432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδ hsmall
  exact ⟨rad,hr,
    actualOldNativeRawJointNoiseMultivariateSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ a b
      hδ hsmall hQpos hδQ rad ψ hψ he,
    fun q=>rawTopNativeFrameColorMultivariate432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ he hδ hsmall q,
    fun q v=>rawTopNativeX0Action432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ he hδ hsmall q v,
    fun x=>rawTopOriginalJointMember_eq432 N M G step x (hMember x)⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0Action432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawNoiseAndX0SameRadius432
