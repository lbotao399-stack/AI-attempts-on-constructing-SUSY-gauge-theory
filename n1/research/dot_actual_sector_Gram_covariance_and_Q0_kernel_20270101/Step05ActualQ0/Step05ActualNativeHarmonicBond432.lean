import Step05ActualNativeCenteredBondDerivative432
import Step05ActualNativeJointBondLinear432
import Step05ActualNativeClosedCochain432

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

theorem rawTopNativeConstantLine432 {n:ℕ}[NeZero n](h:Fin 4→ℝ)(x:Site n)(j:Fin 4)(k:ℕ):
    sumSigned (fun (l:Link n)=>h l.2) x (List.replicate k (.inl j))=(k:ℝ)*h j:=by
  induction k generalizing x with
  | zero=>simp [sumSigned]
  | succ k ih=>
    simp only [List.replicate_succ,sumSigned,stepVal,ih,Nat.cast_succ]
    ring

theorem rawTopNativeHarmonicBond432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (p:Y)(H:Fin 4→Fin 3→ℝ)(hFine:∀l:Link N.val,∀c:Fin 3,p (.inl (l,c))=H l.2 c)
    (e:Link M.val)(c:Fin 3):
    rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p=
      p (.inr (e.1,c))-p (.inr (advance e.1 e.2,c))+(step.L:ℝ)*H e.2 c:=by
  let v:=fun x:Link N.val×Fin 3=>p (.inl x)
  let χ:=fun y:Site M.val=>fun c:Fin 3=>p (.inr (y,c))
  let Φ:=fun y (s:ℝ)=>actualFrameExpGroup (s • χ y)
  let Q:=fun s:ℝ=>rawTopOriginalCenteredBond432 G rad (V (s • v)) a b hδQ e
  have heq:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a):=
    he.mono fun a ha y=>(ha y).1
  have hs:ContDiffAt ℝ ⊤ (fun s:ℝ=>s • v) 0:=by fun_prop
  have hs0:(0:ℝ) • v=0:=zero_smul _ _
  have ht:Tendsto (fun s:ℝ=>s • v) (𝓝 0) (𝓝 0):=by simpa [hs0] using hs.continuousAt.tendsto
  have hc0:∀y,rawTopOriginalCenter432 G rad U0 y=1:=by
    intro y
    have hh:=heq.self_of_nhds y
    simpa [actualOldPhysicalInsertedFieldZero432,hψ0,actualOldFrameExpZero432] using hh
  have hΦ0:∀y,Φ y 0=1:=by intro y; simp [Φ,actualOldFrameExpZero432]
  have hQ0:Q 0=1:=by
    unfold Q rawTopOriginalCenteredBond432
    rw [hs0,actualOldPhysicalInsertedFieldZero432]
    simp [hc0,actualOldNativeRawPredictorFlatValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ]
  have hΦ:∀y i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (Φ y s) i j) 0:=fun y i j=>
    rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j
  let ctr:=fun y (s:ℝ)=>actualFrameExpGroup (ψ y (s • v))
  have hcv:∀y,ContDiffAt ℝ ⊤ (fun s:ℝ=>ψ y (s • v)) 0:=by
    intro y
    have hh:=hψ y
    rw [←hs0] at hh
    exact hh.comp (0:ℝ) hs
  have hc:∀y i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (ctr y s) i j) 0:=fun y i j=>
    rawTopGroupExpEntrySmoothAt432 0 _ (hcv y) i j
  let R:=fun s:ℝ=>rawPredictor432 G (V (s • v)) a b hδQ e
  have hR:∀i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (R s) i j) 0:=by
    intro i j
    have hh:=actualOldNativeRawPredictorFlatSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ i j
    rw [←hs0] at hh
    exact hh.comp (0:ℝ) hs
  have hQ:∀i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (Q s) i j) 0:=by
    intro i j
    have hh:=rawTopGroupProductEntrySmoothAt432 0 (fun s=>ctr e.1 s*R s) (fun s=>(ctr (advance e.1 e.2) s)⁻¹)
      (rawTopGroupProductEntrySmoothAt432 0 _ _ (hc e.1) hR)
      (rawTopGroupInverseEntrySmoothAt432 0 _ (hc (advance e.1 e.2))) i j
    apply hh.congr_of_eventuallyEq
    filter_upwards [ht.eventually heq] with s h
    unfold Q rawTopOriginalCenteredBond432
    rw [h e.1,h (advance e.1 e.2)]
  have hΦd:∀y,deriv (fun s=>actualOldQuaternionRead432 (Φ y s)) 0=χ y:=by
    intro y
    unfold Φ
    rw [actualOldQuaternionReadExpDerivative432 _ (by fun_prop) (by simp)]
    simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const (χ y)).deriv
  have hQd:deriv (fun s=>actualOldQuaternionRead432 (Q s)) 0=(fun c=>(step.L:ℝ)*H e.2 c):=by
    unfold Q
    rw [rawTopNativeCenteredPredictorDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v rad ψ hψ0 hψ he hδ hsmall hQpos a b hδQ e hMember]
    have hv:∀c:Fin 3,(fun l=>v (l,c))=(fun l:Link N.val=>H l.2 c):=by
      intro c
      funext l
      exact hFine l c
    have hl (d:Fin step.J→(Fin 4→Fin step.L)):(fun c:Fin 3=>sumSigned (fun l=>v (l,c)) ((G).site e.1 (T.member d)) (List.replicate step.L (.inl e.2)))=(fun c=>(step.L:ℝ)*H e.2 c):=by
      funext c
      rw [hv c]
      exact rawTopNativeConstantLine432 (fun j=>H j c) ((G).site e.1 (T.member d)) e.2 step.L
    simp_rw [hl]
    simp only [Finset.sum_const,Finset.card_univ]
    have hh:(Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    funext c
    simp only [Pi.smul_apply,smul_eq_mul,nsmul_eq_mul]
    field_simp
    simp only [Pi.mul_apply,Pi.natCast_apply]
    ring
  have hprod:deriv (fun s=>actualOldQuaternionRead432 (Φ e.1 s*Q s*(Φ (advance e.1 e.2) s)⁻¹)) 0=
      χ e.1+(fun c=>(step.L:ℝ)*H e.2 c)-χ (advance e.1 e.2):=by
    rw [actualOldQuaternionReadDerivativeProd432 _ _ (by simp [hΦ0,hQ0]) (by simp [hΦ0])
      (rawTopGroupProductEntrySmoothAt432 0 _ _ (hΦ e.1) hQ) (rawTopGroupInverseEntrySmoothAt432 0 _ (hΦ _)),
      actualOldQuaternionReadDerivativeProd432 _ _ (hΦ0 e.1) hQ0 (hΦ e.1) hQ,
      actualOldQuaternionReadDerivativeInv432 _ (hΦ0 _) (hΦ _),hΦd,hΦd,hQd]
    abel
  have hrad (s:ℝ):rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e=
      Φ e.1 s*Q s*(Φ (advance e.1 e.2) s)⁻¹:=rfl
  rw [←rawTopNativeJointBondLinearRadial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ heq hδ hsmall hQpos]
  have hdp:∀d:Fin 3,DifferentiableAt ℝ (fun s=>actualOldQuaternionRead432 (Φ e.1 s*Q s*(Φ (advance e.1 e.2) s)⁻¹) d) 0:=by
    intro d
    have hh:=rawTopGroupProductEntrySmoothAt432 0 (fun s=>Φ e.1 s*Q s) (fun s=>(Φ (advance e.1 e.2) s)⁻¹)
      (rawTopGroupProductEntrySmoothAt432 0 _ _ (hΦ e.1) hQ) (rawTopGroupInverseEntrySmoothAt432 0 _ (hΦ _))
    fin_cases d
    · exact (Complex.imCLM.contDiff.contDiffAt.comp _ (hh 0 1)).differentiableAt (by simp)
    · exact (Complex.reCLM.contDiff.contDiffAt.comp _ (hh 0 1)).differentiableAt (by simp)
    · exact (Complex.imCLM.contDiff.contDiffAt.comp _ (hh 0 0)).differentiableAt (by simp)
  have hd:=congrFun hprod c
  rw [deriv_pi hdp] at hd
  change deriv (fun s=>actualOldQuaternionRead432 (Φ e.1 s*Q s*(Φ (advance e.1 e.2) s)⁻¹) c) 0=_ at hd
  simp_rw [hrad]
  rw [hd]
  simp only [χ,Pi.add_apply,Pi.sub_apply]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeHarmonicBond432
