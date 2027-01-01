import Step05ActualNativeRawJointNoiseAndFrameSmooth432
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

def rawTopNativeTotalFrameField432 (rad:ℝ)(p:Y)(x:Site N.val):SU2:=
  let Uf:=actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>1) (fun e=>p (.inl e))
  let y:=rawTopOriginalJointParent432 N M step x
  actualFrameExpGroup (fun c=>p (.inr (y,c)))*rawTopOriginalCenter432 G rad Uf y*
    rawRootedMin432 G Uf y (rawTopOriginalJointMember432 N M G step x)

theorem rawTopNativeTotalFrameFieldRadial432(rad:ℝ)(p:Y)(x:Site N.val)(s:ℝ):
    rawTopNativeTotalFrameField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad (s • p) x=
      rawTopOriginalJointTotalFrame432 N M G rad step p x s:=by
  unfold rawTopNativeTotalFrameField432 rawTopOriginalJointTotalFrame432
  have hU:actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>1) (fun e=>(s • p) (.inl e))=
      rawTopOriginalPotentialGroup432 (rawTopOriginalJointFine432 N M p) s:=by
    funext e
    simp [actualOldPhysicalInsertedField432,rawTopOriginalPotentialGroup432,rawTopOriginalJointFine432,smul_eq_mul]
  rw [hU]
  rfl

theorem rawTopNativeTotalFrameMultivariate432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>1) a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (x:Site N.val)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (rawTopNativeTotalFrameField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad p x) i j) 0:=by
  let v:=fun p:Y=>fun e:Link N.val×Fin 3=>p (.inl e)
  have hv:ContDiffAt ℝ ⊤ v 0:=by apply contDiffAt_pi';intro e;fun_prop
  have hv0:v 0=0:=rfl
  have hvt:Tendsto v (𝓝 (0:Y)) (𝓝 (0:A)):=by simpa [hv0] using hv.continuousAt.tendsto
  let Ufield:=actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>1)
  let y:=rawTopOriginalJointParent432 N M step x
  let m0:=rawTopOriginalJointMember432 N M G step x
  let Φ:=fun p:Y=>actualFrameExpGroup (fun c=>p (.inr (y,c)))
  let c:=fun p:Y=>rawTopOriginalCenter432 G rad (Ufield (v p)) y
  let f:=fun p:Y=>rawRootedMin432 G (Ufield (v p)) y m0
  have hΦ:∀i j,ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (Φ p) i j) 0:=by
    intro i j
    apply rawTopGroupExpEntrySmoothAt432
    apply contDiffAt_pi'
    intro d
    fun_prop
  have hc:∀i j,ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (c p) i j) 0:=by
    intro i j
    have hh:ContDiffAt ℝ ⊤ (ψ y) (v 0):=by simpa [hv0] using hψ y
    have hcv:ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (actualFrameExpGroup (ψ y (v p))) i j) 0:=
      rawTopGroupExpEntrySmoothAt432 0 _ (hh.comp 0 hv) i j
    apply hcv.congr_of_eventuallyEq
    filter_upwards [hvt.eventually he] with p hp
    simp [c,Ufield,hp y]
  have hf:∀i j,ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (f p) i j) 0:=by
    intro i j
    change ContDiffAt ℝ ⊤ ((fun t:A=>fundamental (rawRootedMin432 G (Ufield t) y m0) i j) ∘ v) 0
    have hh:=actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (fun _=>1) y
      hδ.le hsmall (actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ) m0 i j
    rw [←hv0] at hh
    exact hh.comp 0 hv
  change ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (Φ p*c p*f p) i j) 0
  exact rawTopGroupProductEntrySmoothAt432 0 _ _ (rawTopGroupProductEntrySmoothAt432 0 _ _ hΦ hc) hf i j

def rawTopNativeFrameColorField432(rad:ℝ)(q:RawTopOriginalGaugeSite432 N)(p:Y):ℝ:=
  colorCoeff (fundamental (rawTopNativeTotalFrameField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad p q.1)) q.2

theorem rawTopNativeFrameColorMultivariate432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>1) a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(q:RawTopOriginalGaugeSite432 N):
    ContDiffAt ℝ ⊤ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) 0:=by
  unfold rawTopNativeFrameColorField432 colorCoeff traceReal Matrix.trace
  apply ContDiffAt.mul contDiffAt_const
  have hh:ContDiffAt ℝ ⊤ (fun p:Y=>∑ i:Fin 2,(colorBasis q.2*fundamental
      (rawTopNativeTotalFrameField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad p q.1)) i i) 0:=by
    apply ContDiffAt.sum
    intro i _
    simp only [Matrix.mul_apply]
    apply ContDiffAt.sum
    intro k _
    exact contDiffAt_const.mul (rawTopNativeTotalFrameMultivariate432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ
      hψ he hδ hsmall q.1 k i)
  exact Complex.reCLM.contDiff.contDiffAt.comp _ hh

theorem rawTopNativeX0Derivative432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>1) a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(q:RawTopOriginalGaugeSite432 N)(j:RawTopOriginalJointTangent432 N M):
    rawTopOriginalX0432 N M G rad step q j=
      -(fderiv ℝ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) 0
        (rawTopOriginalNativeUnit432 N M j)):=by
  unfold rawTopOriginalX0432
  congr 1
  let f:=rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q
  have hf:=rawTopNativeFrameColorMultivariate432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ he hδ hsmall q
  have hh:=rawTopIteratedFDerivLineAtZero432 f hf (rawTopOriginalNativeUnit432 N M j) 1
  simp only [iteratedFDeriv_one_apply] at hh
  simp only [f,rawTopNativeFrameColorField432,rawTopNativeTotalFrameFieldRadial432] at hh
  exact hh

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTotalFrameFieldRadial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTotalFrameMultivariate432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFrameColorMultivariate432
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0Derivative432
