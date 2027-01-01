import Step05ActualNativeKernelCurl432
import Step05ActualNativeHarmonicBond432
import Step05ActualNativeHarmonicMeanZero432
import Step05ActualNativeJointBondGaugeDerivative432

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

theorem rawTopNativeJointBondLinearGaugeZero432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (q:RawTopOriginalGaugeSite432 N→ℝ)(e:Link M.val)(c:Fin 3):
    rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c
      (rawTopOriginalRtot432 N M G *ᵥ q)=0:=by
  let p:=rawTopOriginalRtot432 N M G *ᵥ q
  have heq:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a):=
    he.mono fun a ha y=>(ha y).1
  have h:=rawTopNativeJointBondGaugeDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall hQpos a b hδQ q e
  have hp:ContDiffAt ℝ ⊤ (fun s:ℝ=>s • p) 0:=by fun_prop
  have hp0:(0:ℝ) • p=0:=zero_smul _ _
  have hDiff:∀d:Fin 3,DifferentiableAt ℝ (fun s:ℝ=>actualOldQuaternionRead432
      (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e) d) 0:=by
    intro d
    have hentry:∀i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental
        (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e) i j) 0:=by
      intro i j
      have hh:=rawTopNativeJointBondFieldSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ heq hδ hsmall hQpos e i j
      rw [←hp0] at hh
      exact hh.comp (0:ℝ) hp
    fin_cases d
    · exact (Complex.imCLM.contDiff.contDiffAt.comp _ (hentry 0 1)).differentiableAt (by simp)
    · exact (Complex.reCLM.contDiff.contDiffAt.comp _ (hentry 0 1)).differentiableAt (by simp)
    · exact (Complex.imCLM.contDiff.contDiffAt.comp _ (hentry 0 0)).differentiableAt (by simp)
  have hh:=congrFun h c
  change deriv (fun s:ℝ=>actualOldQuaternionRead432
    (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e)) 0 c=0 at hh
  rw [deriv_pi hDiff] at hh
  change deriv (fun s:ℝ=>actualOldQuaternionRead432
    (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e) c) 0=0 at hh
  rw [rawTopNativeJointBondLinearRadial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ heq hδ hsmall hQpos] at hh
  exact hh

theorem rawTopNativeJointqKernelGauge432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (p:Y)(hzero:p⬝ᵥ((rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut)*ᵥp)=0):
    ∃q:RawTopOriginalGaugeSite432 N→ℝ,rawTopOriginalRtot432 N M G *ᵥ q=p:=by
  obtain ⟨hcurl,hbond⟩:=rawTopNativeKernelCurlAndBond432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd hκ hcap p hzero
  let f:=fun c:Fin 3=>fun l:Link N.val=>p (.inl (l,c))
  let q:=fun x:RawTopOriginalGaugeSite432 N=>rawTopNativeCurlPrimitive432 (f x.2) x.1
  let H:=fun j c=>rawTopNativeCurlMean432 (f c) j
  let w:=p-rawTopOriginalRtot432 N M G *ᵥ q
  let χ:=fun y c=>w (.inr (y,c))
  have hFine:∀l:Link N.val,∀c:Fin 3,w (.inl (l,c))=H l.2 c:=by
    intro l c
    have hh:=rawTopNativeClosedCochain432 (f c) (fun x i j=>hcurl x i j c) l.1 l.2
    change p (.inl (l,c))=q (l.1,c)-q (advance l.1 l.2,c)+H l.2 c at hh
    unfold w
    rw [Pi.sub_apply,rawTopNativeRtotFineAction432]
    linarith
  have hwb:∀e c,rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c w=0:=by
    intro e c
    unfold w
    rw [map_sub,hbond,rawTopNativeJointBondLinearGaugeZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos]
    ring
  have hHarm:∀c:Fin 3,∀y:Site M.val,∀j:Fin 4,χ y c-χ (advance y j) c+(step.L:ℝ)*H j c=0:=by
    intro c y j
    have hh:=rawTopNativeHarmonicBond432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos hMember w H hFine (y,j) c
    rw [hwb] at hh
    exact hh.symm
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hH:∀j c,H j c=0:=fun j c=>(rawTopNativeHarmonicMeanZero432 _ hL (fun y=>χ y c)
    (fun j=>H j c) (hHarm c)).1 j
  have hχ:∀x y c,χ x c=χ y c:=fun x y c=>(rawTopNativeHarmonicMeanZero432 _ hL (fun y=>χ y c)
    (fun j=>H j c) (hHarm c)).2 x y
  let y0:Site M.val:=Classical.choice inferInstance
  let q1:=fun x:RawTopOriginalGaugeSite432 N=>q x-χ y0 x.2
  refine ⟨q1,?_⟩
  funext i
  cases i with
  | inl l=>
    rw [rawTopNativeRtotFineAction432]
    have hh:=hFine l.1 l.2
    rw [hH] at hh
    unfold w at hh
    rw [Pi.sub_apply,rawTopNativeRtotFineAction432] at hh
    simp only [q1]
    linarith
  | inr z=>
    rcases z with ⟨y,c⟩
    rw [rawTopNativeRtotFrameAction432]
    have hh:χ y c=p (.inr (y,c))+rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c:=by
      unfold χ w
      rw [Pi.sub_apply,rawTopNativeRtotFrameAction432]
      ring
    have hAvg:rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q1 y c=
      rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c-χ y0 c:=by
      unfold rawTopNativeGaugeAverage432 q1
      simp only [Prod.snd]
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hd:(Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
      field_simp
    rw [hAvg,←hχ y y0 c]
    linarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointBondLinearGaugeZero432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointqKernelGauge432
