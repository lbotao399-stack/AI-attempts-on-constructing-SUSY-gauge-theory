import Step05ActualNativeFlatRootedDerivativeSplit432
import Step05ActualNativeCenterGeneralDerivative432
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


theorem rawTopNativeX0FlatResponse432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)(p:Y)(q:RawTopOriginalGaugeSite432 N):
    let y:=rawTopOriginalJointParent432 N M step q.1
    let i:=rawTopOriginalJointMember432 N M G step q.1
    let R:=rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (fun ec=>p (.inl ec)) y
    (rawTopOriginalX0432 N M G rad step*ᵥp) q=
      -p (.inr (y,q.2))-R i q.2+
        (Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹*∑d:Fin step.J→(Fin 4→Fin step.L),R (rawTopOriginalCenterSample432 G y d) q.2:=by
  intro y i R
  let v:=fun ec:Link N.val×Fin 3=>p (.inl ec)
  let χ:=fun c:Fin 3=>p (.inr (y,c))
  let Φ:=fun s:ℝ=>actualFrameExpGroup (s • χ)
  let ctr:=fun s:ℝ=>actualFrameExpGroup (ψ y (s • v))
  let f:=fun s:ℝ=>rawRootedMin432 G (V (s • v)) y i
  let RF:=fun j:I=>fun c:Fin 3=>R j c-R ((G).root y) c
  have hs:ContDiffAt ℝ ⊤ (fun s:ℝ=>s • v) 0:=by fun_prop
  have hs0:(0:ℝ) • v=0:=zero_smul _ _
  have ht:Tendsto (fun s:ℝ=>s • v) (𝓝 0) (𝓝 0):=by simpa [hs0] using hs.continuousAt.tendsto
  have hc0:ψ y ((0:ℝ) • v)=0:=by rw [hs0,hψ0]
  have hc:ContDiffAt ℝ ⊤ (fun s:ℝ=>ψ y (s • v)) 0:=by
    have hh:=hψ y
    rw [←hs0] at hh
    exact hh.comp 0 hs
  have hΦ0:Φ 0=1:=by simp [Φ,actualOldFrameExpZero432]
  have hctr0:ctr 0=1:=by simp [ctr,hψ0,actualOldFrameExpZero432]
  have hf0:f 0=1:=by
    simp only [f,hs0,actualOldPhysicalInsertedFieldZero432]
    exact actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall i
  have hΦ:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (Φ s) i j) 0:=fun i j=>rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j
  have hctr:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (ctr s) i j) 0:=fun i j=>rawTopGroupExpEntrySmoothAt432 0 _ hc i j
  have hOK:rawSiteOK432 G U0 y:=actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ
  have hf:∀a b,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s) a b) 0:=by
    intro a b
    have hh:=actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U0 y hδ.le hsmall hOK i a b
    rw [←hs0] at hh
    exact hh.comp 0 hs
  have hR(j:I):deriv (fun s:ℝ=>actualOldQuaternionRead432 (rawRootedMin432 G (V (s • v)) y j)) 0=RF j:=by
    have hh:HasDerivAt (fun s:ℝ=>actualOldQuaternionRead432 (rawRootedMin432 G (V (s • v)) y j)) (RF j) 0:=by
      apply hasDerivAt_pi.mpr
      intro c
      exact rawTopNativeFlatRootedDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v y j c hδ hsmall K (hLen y)
    exact hh.deriv
  have hΦd:deriv (fun s=>actualOldQuaternionRead432 (Φ s)) 0=χ:=by
    unfold Φ
    rw [actualOldQuaternionReadExpDerivative432 _ (by fun_prop) (by simp)]
    simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const χ).deriv
  have hctrd:deriv (fun s=>actualOldQuaternionRead432 (ctr s)) 0=
      -((Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹) •
      ∑d:Fin step.J→(Fin 4→Fin step.L),RF (rawTopOriginalCenterSample432 G y d):=by
    unfold ctr
    rw [actualOldQuaternionReadExpDerivative432 _ hc hc0,rawTopNativeCenterGeneralDerivative432 (hNM:=hNM)
       T axialDecode member decode δF δQ Cn v rad ψ hψ0 hψ he hδ hsmall y]
    simp_rw [hR]
  have hfd:deriv (fun s=>actualOldQuaternionRead432 (f s)) 0=RF i:=hR i
  have hΦctr:=rawTopGroupProductEntrySmoothAt432 0 Φ ctr hΦ hctr
  have htotal:=actualOldQuaternionReadDerivativeProd432 (fun s=>Φ s*ctr s) f (by simp [hΦ0,hctr0]) hf0 hΦctr hf
  rw [actualOldQuaternionReadDerivativeProd432 Φ ctr hΦ0 hctr0 hΦ hctr,hΦd,hctrd,hfd] at htotal
  let tot:=fun s:ℝ=>rawTopNativeTotalFrameField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad (s • p) q.1
  have hte:(fun s=>actualOldQuaternionRead432 (tot s))=ᶠ[𝓝 0](fun s=>actualOldQuaternionRead432 (Φ s*ctr s*f s)):=by
    filter_upwards [ht.eventually he] with s hs
    unfold tot rawTopNativeTotalFrameField432
    change actualOldQuaternionRead432 (Φ s*rawTopOriginalCenter432 G rad (V (s • v)) y*f s)=_
    rw [(hs y).1]
  have htd:=hte.deriv_eq.trans htotal
  have heq:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a):=
    he.mono (fun _ ha y=>(ha y).1)
  have hCol:∀ c:Fin 3,ContDiffAt ℝ ⊤ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad (q.1,c)) 0:=
    fun c=>rawTopNativeFrameColorMultivariate432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ heq hδ hsmall (q.1,c)
  have hp:HasDerivAt (fun s:ℝ=>s • p) p 0:=by simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const p)
  have hDiff:∀c:Fin 3,DifferentiableAt ℝ (fun s:ℝ=>actualOldQuaternionRead432 (tot s) c) 0:=by
    intro c
    simp only [←rawTopNativeColorQuaternionRead432,tot]
    change DifferentiableAt ℝ ((rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad (q.1,c)) ∘ (fun s:ℝ=>s • p)) 0
    have hh: DifferentiableAt ℝ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad (q.1,c)) ((fun s:ℝ=>s • p) 0):=by
      simpa only [zero_smul] using (hCol c).differentiableAt (by simp)
    exact hh.comp 0 hp.differentiableAt
  have hdc:=congrFun htd q.2
  rw [deriv_pi hDiff] at hdc
  change deriv (fun s=>actualOldQuaternionRead432 (tot s) q.2) 0 = _ at hdc
  have hcder:HasDerivAt ((rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) ∘ (fun s:ℝ=>s • p))
    (fderiv ℝ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) 0 p) 0:=by
    have hh:HasFDerivAt (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q)
      (fderiv ℝ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) 0) 0:=
      ((hCol q.2).differentiableAt (by simp)).hasFDerivAt
    have hh':HasFDerivAt (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q)
      (fderiv ℝ (rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) 0) ((fun s:ℝ=>s • p) 0):=by
      simpa only [zero_smul] using hh
    exact hh'.comp_hasDerivAt 0 hp
  rw [rawTopNativeX0Action432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ heq hδ hsmall q,←hcder.deriv]
  have heval:((rawTopNativeFrameColorField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad q) ∘ (fun s:ℝ=>s • p))=
      (fun s=>actualOldQuaternionRead432 (tot s) q.2):=by
    funext s
    exact rawTopNativeColorQuaternionRead432 (tot s) q.2
  rw [heval,hdc]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,RF,χ,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn:(Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)≠0:=by positivity
  field_simp [hn]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0FlatResponse432
