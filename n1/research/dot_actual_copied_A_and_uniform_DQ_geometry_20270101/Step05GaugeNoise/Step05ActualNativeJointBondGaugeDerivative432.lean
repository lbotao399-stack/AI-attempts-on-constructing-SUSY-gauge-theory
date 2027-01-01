import Step05ActualNativeJointBondField432
import Step05ActualNativeGaugeCenterDerivative432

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

theorem rawTopNativeJointBondGaugeDerivative432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (q:RawTopOriginalGaugeSite432 N→ℝ)(e:Link M.val):
    deriv (fun s:ℝ=>actualOldQuaternionRead432
      (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
        (s • (rawTopOriginalRtot432 N M G *ᵥ q)) e)) 0=0:=by
  have heq:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a):=
    he.mono fun a ha y=>(ha y).1
  let Acurve:=rawTopNativeGaugeInput432 q
  let Pcurve:=rawTopNativeGaugeJointCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q
  let avg:=fun y c=>rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c
  let root:=fun y c=>q ((G).site y ((G).root y),c)
  let Φ:=fun y (s:ℝ)=>actualFrameExpGroup (s • (fun c:Fin 3=>-avg y c))
  let ctr:=fun y (s:ℝ)=>actualFrameExpGroup (ψ y (Acurve s))
  let Q:=fun s:ℝ=>rawPredictor432 G (V (Acurve s)) a b hδQ e
  have hpc0:Pcurve 0=0:=rawTopNativeGaugeJointCurveZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q
  have hpcd:HasDerivAt Pcurve (rawTopOriginalRtot432 N M G *ᵥ q) 0:=
    rawTopNativeGaugeJointCurveDeriv432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q
  have hA0:Acurve 0=0:=rawTopNativeGaugeInputZero432 q
  have hAt:Tendsto Acurve (𝓝 (0:ℝ)) (𝓝 (0:A)):=by
    simpa [Acurve,hA0,rawTopNativeGaugeInputZero432] using (rawTopNativeGaugeInputSmooth432 q).continuousAt.tendsto
  have hΦ0:∀y,Φ y 0=1:=by intro y; simp [Φ,actualOldFrameExpZero432]
  have hctr0:∀y,ctr y 0=1:=by intro y; simp [ctr,hA0,hψ0,actualOldFrameExpZero432]
  have hQ0:Q 0=1:=by
    simp only [Q,hA0,actualOldPhysicalInsertedFieldZero432]
    exact actualOldNativeRawPredictorFlatValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ
  have hΦ:∀y i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (Φ y s) i j) 0:=fun y i j=>
    rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j
  have hcv:∀y,ContDiffAt ℝ ⊤ (fun s=>ψ y (Acurve s)) 0:=by
    intro y
    have hh:=hψ y
    rw [←hA0] at hh
    exact hh.comp 0 (rawTopNativeGaugeInputSmooth432 q)
  have hctr:∀y i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (ctr y s) i j) 0:=fun y i j=>
    rawTopGroupExpEntrySmoothAt432 0 _ (hcv y) i j
  have hQ:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (Q s) i j) 0:=fun i j=>
    rawTopNativeGaugePredictorReadSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q hδ hsmall hQpos a b hδQ e i j
  have hΦd:∀y,deriv (fun s=>actualOldQuaternionRead432 (Φ y s)) 0=(fun c=>-avg y c):=by
    intro y
    unfold Φ
    rw [actualOldQuaternionReadExpDerivative432 _ (by fun_prop) (by simp)]
    simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const (fun c:Fin 3=>-avg y c)).deriv
  have hctrd:∀y,deriv (fun s=>actualOldQuaternionRead432 (ctr y s)) 0=
      (fun c=>avg y c-root y c):=by
    intro y
    unfold ctr
    rw [actualOldQuaternionReadExpDerivative432 _ (hcv y) (by simp [hA0,hψ0])]
    exact rawTopNativeGaugeCenterDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q rad ψ hψ0 hψ he hδ hsmall y
  have hQd:deriv (fun s=>actualOldQuaternionRead432 (Q s)) 0=
      (fun c=>root e.1 c-root (advance e.1 e.2) c):=
    rawTopNativeGaugePredictorReadDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q hδ hsmall hQpos a b hδQ e
  let l:=fun s:ℝ=>Φ e.1 s*ctr e.1 s
  let rightF:=fun s:ℝ=>Φ (advance e.1 e.2) s*ctr (advance e.1 e.2) s
  have hl0:l 0=1:=by simp [l,hΦ0,hctr0]
  have hr0:rightF 0=1:=by simp [rightF,hΦ0,hctr0]
  have hl:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (l s) i j) 0:=
    rawTopGroupProductEntrySmoothAt432 0 _ _ (hΦ e.1) (hctr e.1)
  have hr:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (rightF s) i j) 0:=
    rawTopGroupProductEntrySmoothAt432 0 _ _ (hΦ _) (hctr _)
  have hld:deriv (fun s=>actualOldQuaternionRead432 (l s)) 0=(fun c=>-root e.1 c):=by
    unfold l
    rw [actualOldQuaternionReadDerivativeProd432 _ _ (hΦ0 _) (hctr0 _) (hΦ _) (hctr _),hΦd,hctrd]
    funext c
    simp only [Pi.add_apply]
    ring
  have hrd:deriv (fun s=>actualOldQuaternionRead432 (rightF s)) 0=(fun c=>-root (advance e.1 e.2) c):=by
    unfold rightF
    rw [actualOldQuaternionReadDerivativeProd432 _ _ (hΦ0 _) (hctr0 _) (hΦ _) (hctr _),hΦd,hctrd]
    funext c
    simp only [Pi.add_apply]
    ring
  have hprod:deriv (fun s=>actualOldQuaternionRead432 (l s*Q s*(rightF s)⁻¹)) 0=0:=by
    rw [actualOldQuaternionReadDerivativeProd432 _ _ (by simp [hl0,hQ0]) (by simp [hr0])
      (rawTopGroupProductEntrySmoothAt432 0 l Q hl hQ) (rawTopGroupInverseEntrySmoothAt432 0 rightF hr),
      actualOldQuaternionReadDerivativeProd432 l Q hl0 hQ0 hl hQ,
      actualOldQuaternionReadDerivativeInv432 rightF hr0 hr,hld,hQd,hrd]
    funext c
    simp only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply]
    ring
  let F:=fun p:Y=>actualOldQuaternionRead432 (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ p e)
  have hF:ContDiffAt ℝ ⊤ F 0:=by
    apply contDiffAt_pi'
    intro c
    have hh:=rawTopNativeJointBondFieldSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ heq hδ hsmall hQpos e
    fin_cases c
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hh 0 1)
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ (hh 0 1)
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hh 0 0)
  have hE:(F ∘ Pcurve)=ᶠ[𝓝 0](fun s=>actualOldQuaternionRead432 (l s*Q s*(rightF s)⁻¹)):=by
    filter_upwards [hAt.eventually heq] with s hs
    unfold Function.comp F rawTopNativeJointBondField432 Pcurve rawTopNativeGaugeJointCurve432
    change actualOldQuaternionRead432 (Φ e.1 s*(rawTopOriginalCenter432 G rad (V (Acurve s)) e.1*Q s*
      (rawTopOriginalCenter432 G rad (V (Acurve s)) (advance e.1 e.2))⁻¹)*(Φ (advance e.1 e.2) s)⁻¹)=_
    rw [hs e.1,hs (advance e.1 e.2)]
    simp only [l,rightF,ctr,mul_inv_rev,mul_assoc]
  have hFD:HasDerivAt (F ∘ Pcurve) (fderiv ℝ F 0 (rawTopOriginalRtot432 N M G *ᵥ q)) 0:=by
    have hh:=hF.differentiableAt (by simp)
    rw [←hpc0] at hh
    simpa only [hpc0] using hh.hasFDerivAt.comp_hasDerivAt 0 hpcd
  have hFD0:fderiv ℝ F 0 (rawTopOriginalRtot432 N M G *ᵥ q)=0:=
    hFD.deriv.symm.trans (hE.deriv_eq.trans hprod)
  have hsc:HasDerivAt (fun s:ℝ=>s • (rawTopOriginalRtot432 N M G *ᵥ q)) (rawTopOriginalRtot432 N M G *ᵥ q) 0:=by
    simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const (rawTopOriginalRtot432 N M G *ᵥ q))
  have hh:=hF.differentiableAt (by simp)
  have hs0:(0:ℝ) • (rawTopOriginalRtot432 N M G *ᵥ q)=0:=zero_smul _ _
  rw [←hs0] at hh
  have hfin:=hh.hasFDerivAt.comp_hasDerivAt 0 hsc
  simpa only [Function.comp_def,hs0,hFD0,F] using hfin.deriv

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointBondGaugeDerivative432
