import Step05ActualNativeGaugeCenterDerivative432
import Step05ActualNativeColorQuaternionRead432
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

theorem rawTopNativeX0RtotGaugeAction432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hMember:∀x:Site N.val,∃! i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (q:RawTopOriginalGaugeSite432 N→ℝ):
    rawTopOriginalX0432 N M G rad step *ᵥ (rawTopOriginalRtot432 N M G *ᵥ q)=q:=by
  have heq:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a):=
    he.mono fun a ha y=>(ha y).1
  funext p
  let x:=p.1
  let y:=rawTopOriginalJointParent432 N M step x
  let m0:=rawTopOriginalJointMember432 N M G step x
  have hm:(G).site y m0=x:=rawTopOriginalJointMember_eq432 N M G step x (hMember x)
  let Acurve:=rawTopNativeGaugeInput432 q
  let Pcurve:=rawTopNativeGaugeJointCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q
  let cvec:=fun s:ℝ=>ψ y (Acurve s)
  let avg:=fun c=>rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c
  let Φ:=fun s:ℝ=>actualFrameExpGroup (s • (fun c:Fin 3=>-avg c))
  let ctr:=fun s:ℝ=>actualFrameExpGroup (cvec s)
  let f:=fun s:ℝ=>rawRootedMin432 G (V (Acurve s)) y m0
  have hpc0:Pcurve 0=0:=rawTopNativeGaugeJointCurveZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q
  have hpcd:HasDerivAt Pcurve (rawTopOriginalRtot432 N M G *ᵥ q) 0:=
    rawTopNativeGaugeJointCurveDeriv432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q
  have hA0:Acurve 0=0:=rawTopNativeGaugeInputZero432 q
  have hAt:Tendsto Acurve (𝓝 (0:ℝ)) (𝓝 (0:A)):=by
    simpa [Acurve,hA0,rawTopNativeGaugeInputZero432] using (rawTopNativeGaugeInputSmooth432 q).continuousAt.tendsto
  have hcv0:cvec 0=0:=by simp [cvec,hA0,hψ0]
  have hcv:ContDiffAt ℝ ⊤ cvec 0:=by
    have hh:=hψ y
    rw [←hA0] at hh
    exact hh.comp 0 (rawTopNativeGaugeInputSmooth432 q)
  have hΦ0:Φ 0=1:=by simp [Φ,actualOldFrameExpZero432]
  have hctr0:ctr 0=1:=by simp [ctr,hcv0,actualOldFrameExpZero432]
  have hf0:f 0=1:=by
    simp only [f,hA0,actualOldPhysicalInsertedFieldZero432]
    exact actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall m0
  have hΦ:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (Φ s) i j) 0:=fun i j=>
    rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j
  have hctr:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (ctr s) i j) 0:=fun i j=>
    rawTopGroupExpEntrySmoothAt432 0 cvec hcv i j
  have hf:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s) i j) 0:=fun i j=>
    rawTopNativeGaugeRootedReadSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q hδ hsmall y m0 i j
  have hΦd:deriv (fun s=>actualOldQuaternionRead432 (Φ s)) 0=(fun c=>-avg c):=by
    unfold Φ
    rw [actualOldQuaternionReadExpDerivative432 _ (by fun_prop) (by simp)]
    simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const (fun c:Fin 3=>-avg c)).deriv
  have hctrd:deriv (fun s=>actualOldQuaternionRead432 (ctr s)) 0=
      (fun c=>avg c-q ((G).site y ((G).root y),c)):=by
    unfold ctr
    rw [actualOldQuaternionReadExpDerivative432 _ hcv hcv0]
    exact rawTopNativeGaugeCenterDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q rad ψ hψ0 hψ he hδ hsmall y
  have hfd:deriv (fun s=>actualOldQuaternionRead432 (f s)) 0=
      (fun c=>q ((G).site y ((G).root y),c)-q (x,c)):=by
    have hh:=rawTopNativeGaugeRootedReadDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q hδ hsmall y m0
    rwa [hm] at hh
  have hΦctr:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (Φ s*ctr s) i j) 0:=
    rawTopGroupProductEntrySmoothAt432 0 Φ ctr hΦ hctr
  have htotald:deriv (fun s=>actualOldQuaternionRead432 (Φ s*ctr s*f s)) 0=(fun c=>-q (x,c)):=by
    rw [actualOldQuaternionReadDerivativeProd432 (fun s=>Φ s*ctr s) f (by simp [hΦ0,hctr0]) hf0 hΦctr hf,
      actualOldQuaternionReadDerivativeProd432 Φ ctr hΦ0 hctr0 hΦ hctr,
      hΦd,hctrd,hfd]
    funext c
    simp only [Pi.add_apply]
    ring
  let tot:=fun s:ℝ=>rawTopNativeTotalFrameField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad (Pcurve s) x
  have hte:(fun s=>actualOldQuaternionRead432 (tot s))=ᶠ[𝓝 0](fun s=>actualOldQuaternionRead432 (Φ s*ctr s*f s)):=by
    filter_upwards [hAt.eventually heq] with s hs
    unfold tot rawTopNativeTotalFrameField432 Pcurve rawTopNativeGaugeJointCurve432
    change actualOldQuaternionRead432 (Φ s*rawTopOriginalCenter432 G rad (V (Acurve s)) y*f s)=_
    rw [hs y]
  have htd:deriv (fun s=>actualOldQuaternionRead432 (tot s)) 0=(fun c=>-q (x,c)):=hte.deriv_eq.trans htotald
  have hCol:∀ c:Fin 3,ContDiffAt ℝ ⊤ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad (x,c)) 0:=
    fun c=>rawTopNativeFrameColorMultivariate432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ heq hδ hsmall (x,c)
  have hDiff:∀c:Fin 3,DifferentiableAt ℝ (fun s:ℝ=>actualOldQuaternionRead432 (tot s) c) 0:=by
    intro c
    simp only [←rawTopNativeColorQuaternionRead432,tot]
    change DifferentiableAt ℝ ((rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad (x,c)) ∘ Pcurve) 0
    have hh:=hCol c
    rw [←hpc0] at hh
    exact (hh.differentiableAt (by simp)).comp 0 hpcd.differentiableAt
  have hdc:deriv (fun s:ℝ=>actualOldQuaternionRead432 (tot s) p.2) 0= -q p:=by
    have hh:=congrFun htd p.2
    rw [deriv_pi hDiff] at hh
    exact hh
  have hh:=hCol p.2
  rw [←hpc0] at hh
  have hcder:HasDerivAt ((rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad p) ∘ Pcurve)
      (fderiv ℝ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad p) (Pcurve 0)
        (rawTopOriginalRtot432 N M G *ᵥ q)) 0:=
    (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hpcd
  have hcv:=hcder.deriv
  rw [hpc0] at hcv
  rw [rawTopNativeX0Action432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ heq hδ hsmall p]
  rw [←hcv]
  have heval:((rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad p) ∘ Pcurve)=
      (fun s=>actualOldQuaternionRead432 (tot s) p.2):=by
    funext s
    exact rawTopNativeColorQuaternionRead432 (tot s) p.2
  rw [heval,hdc,neg_neg]

theorem rawTopNativeX0RtotGaugeIdentity432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hMember:∀x:Site N.val,∃! i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x):
    rawTopOriginalX0432 N M G rad step * rawTopOriginalRtot432 N M G=1:=by
  classical
  ext i j
  have hh:=rawTopNativeX0RtotGaugeAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall hMember (Pi.single j 1)
  rw [Matrix.mulVec_mulVec] at hh
  have heq:=congrFun hh i
  simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,eq_comm] using heq

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0RtotGaugeAction432
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0RtotGaugeIdentity432
