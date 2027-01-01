import Step05ActualNativeConnectorDerivative432
import Step05ActualNativeCenterGeneralDerivative432
import Step05ActualNativeJointBondField432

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

theorem rawTopNativePushMean432 {D B E:Type}[Fintype D][Fintype B][AddCommMonoid E][Module ℝ E]
    (decode:D→B)(f:B→E):
    ∑b:B,actualOldBoxPushWeight432 decode b • f b=
      (Fintype.card D:ℝ)⁻¹ • ∑d:D,f (decode d):=by
  classical
  unfold actualOldBoxPushWeight432 actualOldUniformReference432
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have h:∑b:B,(if decode d=b then (Fintype.card D:ℝ)⁻¹ else 0) • f b=
      (Fintype.card D:ℝ)⁻¹ • f (decode d):=by
    simp [ite_smul,eq_comm]
  exact h

theorem rawTopNativeCenteredPredictorDerivative432(v:A)(rad:ℝ)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(e:Link M.val)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d):
    deriv (fun s:ℝ=>actualOldQuaternionRead432 (rawTopOriginalCenteredBond432 G rad (V (s • v)) a b hδQ e)) 0=
      (Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹ •
      ∑d:Fin step.J→(Fin 4→Fin step.L),
        (fun c=>sumSigned (fun l=>v (l,c)) ((G).site e.1 (T.member d)) (List.replicate step.L (.inl e.2))):=by
  let yL:=e.1
  let yR:=advance e.1 e.2
  let ctr:=fun y (s:ℝ)=>actualFrameExpGroup (ψ y (s • v))
  let Q:=fun s:ℝ=>rawPredictor432 G (V (s • v)) a b hδQ e
  have hs:ContDiffAt ℝ ⊤ (fun s:ℝ=>s • v) 0:=by fun_prop
  have hs0:(0:ℝ) • v=0:=zero_smul _ _
  have ht:Tendsto (fun s:ℝ=>s • v) (𝓝 0) (𝓝 0):=by simpa [hs0] using hs.continuousAt.tendsto
  have hc0:∀y,ctr y 0=1:=by intro y; simp [ctr,hs0,hψ0,actualOldFrameExpZero432]
  have hQ0:Q 0=1:=by
    simp only [Q,hs0,actualOldPhysicalInsertedFieldZero432]
    exact actualOldNativeRawPredictorFlatValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ
  have hcv:∀y,ContDiffAt ℝ ⊤ (fun s:ℝ=>ψ y (s • v)) 0:=by
    intro y
    have hh:=hψ y
    rw [←hs0] at hh
    exact hh.comp (0:ℝ) hs
  have hc:∀y i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (ctr y s) i j) 0:=fun y i j=>
    rawTopGroupExpEntrySmoothAt432 0 _ (hcv y) i j
  have hQ:∀i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (Q s) i j) 0:=by
    intro i j
    have hh:=actualOldNativeRawPredictorFlatSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ i j
    rw [←hs0] at hh
    exact hh.comp (0:ℝ) hs
  have hcd:∀y,deriv (fun s=>actualOldQuaternionRead432 (ctr y s)) 0=
      -(Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹ •
        ∑d:Fin step.J→(Fin 4→Fin step.L),
          rawTopNativeRootedReadDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v y (T.member d):=by
    intro y
    unfold ctr
    rw [actualOldQuaternionReadExpDerivative432 _ (hcv y) (by simp [hs0,hψ0]),
      rawTopNativeCenterGeneralDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v rad ψ hψ0 hψ he hδ hsmall y]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    unfold rawTopOriginalCenterSample432
    change deriv (fun s=>actualOldQuaternionRead432 (rawRootedMin432 G (V (s • v)) y (member (y,0) (decode (y,0) d)))) 0=_
    rw [hMember]
    rfl
  have hQd:deriv (fun s=>actualOldQuaternionRead432 (Q s)) 0=
      (Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹ •
      ∑d:Fin step.J→(Fin 4→Fin step.L),
        (rawTopNativeRootedReadDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v yL (T.member d)+
        (fun c=>sumSigned (fun l=>v (l,c)) ((G).site yL (T.member d)) (List.replicate step.L (.inl e.2)))-
        rawTopNativeRootedReadDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v yR (T.member d)):=by
    unfold Q
    rw [rawTopNativeRawPredictorDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v a e b hδ hsmall hQpos hδQ]
    simp_rw [rawTopNativeConnectorReadDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v a e _ hδ hsmall]
    simp only [rawBondWeight432]
    rw [rawTopNativePushMean432]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    unfold actualOldNativeRawSharedSiteGeometry432
    simp only [hMember]
    rfl
  have hEq:(fun s:ℝ=>actualOldQuaternionRead432 (rawTopOriginalCenteredBond432 G rad (V (s • v)) a b hδQ e))=ᶠ[𝓝 0]
      (fun s=>actualOldQuaternionRead432 (ctr yL s*Q s*(ctr yR s)⁻¹)):=by
    filter_upwards [ht.eventually he] with s h
    unfold rawTopOriginalCenteredBond432
    rw [(h e.1).1,(h (advance e.1 e.2)).1]
  rw [hEq.deriv_eq,actualOldQuaternionReadDerivativeProd432 _ _ (by simp [hc0,hQ0]) (by simp [hc0])
    (rawTopGroupProductEntrySmoothAt432 0 _ _ (hc yL) hQ) (rawTopGroupInverseEntrySmoothAt432 0 _ (hc yR)),
    actualOldQuaternionReadDerivativeProd432 _ _ (hc0 yL) hQ0 (hc yL) hQ,
    actualOldQuaternionReadDerivativeInv432 _ (hc0 yR) (hc yR),hcd,hcd,hQd]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,smul_sub,smul_add,neg_smul]
  abel

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePushMean432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCenteredPredictorDerivative432
