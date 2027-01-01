import Step05ActualNativeRawJointNoiseWithCenter432
import Step05ReboundOriginalJointTotalFrameCore432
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

theorem actualOldNativeRawJointNoiseAndFrameSmooth432 (κ:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (hMember:∀x:Site N.val,∃! i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x):
    ∃rad:ℝ,0<rad∧
      (∀(fine:RawTopPhysicalPotential432 N.val)(χ:Site M.val→Fin 3→ℝ)(coarse:RawTopPhysicalPotential432 M.val),
        ContDiffAt ℝ ⊤ (rawTopOriginalJointNoiseScalar432 G κ rad a b hδQ fine χ coarse) 0)∧
      (∀(w:RawTopOriginalJointTangent432 N M→ℝ)(x:Site N.val)(i j:Fin 2),
        ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (rawTopOriginalJointTotalFrame432 N M G rad step w x s) i j) 0)∧
      (∀x:Site N.val,(G).site (rawTopOriginalJointParent432 N M step x)
        (rawTopOriginalJointMember432 N M G step x)=x):=by
  obtain ⟨rad,hr,ψ,hψ0,hψ,he⟩:=actualOldNativeRawCenterFlatAllSites432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδ hsmall
  refine ⟨rad,hr,actualOldNativeRawJointNoiseWithCenter432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ a b
    hδ hsmall hQpos hδQ rad ψ hψ he,?_,?_⟩
  · intro w x i j
    let fine:=rawTopOriginalJointFine432 N M w
    let χ:=rawTopOriginalJointFrame432 N M w
    let v:=fun s:ℝ=>fun p:Link N.val×Fin 3=>s*fine p.1 p.2
    have hv:ContDiffAt ℝ ⊤ v 0:=by apply contDiffAt_pi';intro p;fun_prop
    have hv0:v 0=0:=by ext p;simp [v]
    have hvt:Tendsto v (𝓝 (0:ℝ)) (𝓝 (0:A)):=by simpa [hv0] using hv.continuousAt.tendsto
    let Uf:=rawTopOriginalPotentialGroup432 fine
    have hUf:∀s,Uf s=V (v s):=by
      intro s;funext e
      simp [Uf,rawTopOriginalPotentialGroup432,v,actualOldPhysicalInsertedField432]
    let Φ:=rawTopOriginalFrameGroup432 χ
    let y:=rawTopOriginalJointParent432 N M step x
    let m0:=rawTopOriginalJointMember432 N M G step x
    let c:=fun s:ℝ=>rawTopOriginalCenter432 G rad (Uf s) y
    let f:=fun s:ℝ=>rawRootedMin432 G (Uf s) y m0
    have hΦ:∀i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (Φ s y) i j) 0:=by
      intro i j
      apply rawTopGroupExpEntrySmoothAt432
      apply contDiffAt_pi'
      intro d
      fun_prop
    have hc:∀i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (c s) i j) 0:=by
      intro i j
      have hh:ContDiffAt ℝ ⊤ (ψ y) (v 0):=by simpa [hv0] using hψ y
      have hcv:ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (actualFrameExpGroup (ψ y (v s))) i j) 0:=
        rawTopGroupExpEntrySmoothAt432 0 _ (hh.comp 0 hv) i j
      apply hcv.congr_of_eventuallyEq
      filter_upwards [hvt.eventually he] with s hs
      simp [c,hUf,hs y]
    have hf:∀i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (f s) i j) 0:=by
      intro i j
      simp only [f,hUf]
      change ContDiffAt ℝ ⊤ ((fun t:A=>fundamental (rawRootedMin432 G (V t) y m0) i j) ∘ v) 0
      have hh:=actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U0 y
        hδ.le hsmall (actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ) m0 i j
      rw [←hv0] at hh
      exact hh.comp 0 hv
    change ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (Φ s y*c s*f s) i j) 0
    exact rawTopGroupProductEntrySmoothAt432 0 _ _ (rawTopGroupProductEntrySmoothAt432 0 _ _ hΦ hc) hf i j
  · intro x
    exact rawTopOriginalJointMember_eq432 N M G step x (hMember x)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawJointNoiseAndFrameSmooth432
