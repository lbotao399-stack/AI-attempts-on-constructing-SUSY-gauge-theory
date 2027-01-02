import Step05ActualNativeActualRootedFlatInputJet432
import Step05ActualNativeFixedConnectorFactor432
import Step05ActualNativeRawConnectorFlatSmooth432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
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

def rawTopNativeActualConnectorPriceConst432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432):ℝ:=
  Classical.choose rawTopNativeFixedConnectorPrice432 *
    (rawTopNativeActualRootedPriceConst432 ψ h0 hψ+Classical.choose rawTopNativeUniformPathJetFour432)

theorem rawTopNativeActualConnectorUniformPrice432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(P:ℕ)
    (hLift:∀i j,|T.lift i j|≤(P:ℤ))(a:Site M.val→TagA)(e:Link M.val)(b:TagB):
    let U0:Config N.val:=fun _=>1
    let V:=actualOldPhysicalInsertedField432 U0
    let f:=fun t:A=>fundamental (rawConnector432 G (V t) a e b)
    1≤rawTopNativeActualConnectorPriceConst432 ψ h0 hψ∧ContDiffAt ℝ ⊤ f 0∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f 0‖≤
      (rawTopNativeActualConnectorPriceConst432 ψ h0 hψ*(1+P+step.L:ℝ))^k:=by
  intro U0 V f
  let yL:=e.1
  let yR:=advance e.1 e.2
  let xL:=(G).sampleLeft e b
  let xR:=(G).sampleRight e b
  let F:=fun t:A=>fundamental (rawRootedMin432 G (V t) yL xL)
  let R:=fun t:A=>fundamental (rawRootedMin432 G (V t) yR xR)
  let ds:=rawTopNativePathDescriptors432 ((G).site yL xL) (List.replicate (G).L (.inl e.2))
  let W:=fun t:RawTopPhysicalPotential432 N.val=>fundamental (rawTopNativeDescriptorProduct432 ds t)
  let mid:=W∘rawTopNativeFlatInputRead432 N
  let g:=fun t:A=>(F t,(mid t,R t))
  let C:=Classical.choose rawTopNativeFixedConnectorPrice432
  let B:=rawTopNativeActualRootedPriceConst432 ψ h0 hψ
  let E:=Classical.choose rawTopNativeUniformPathJetFour432
  obtain ⟨hC,hCap⟩:=Classical.choose_spec rawTopNativeFixedConnectorPrice432
  obtain ⟨hE,hEcap⟩:=Classical.choose_spec rawTopNativeUniformPathJetFour432
  have hF:=rawTopNativeActualRootedFlatInputJet432 (hNM:=hNM) T axialDecode member decode δF δQ Cn yL ψ h0 hψ hUniq hδ hsmall P hLift xL
  have hR:=rawTopNativeActualRootedFlatInputJet432 (hNM:=hNM) T axialDecode member decode δF δQ Cn yR ψ h0 hψ hUniq hδ hsmall P hLift xR
  have hB:1≤B:=hF.1
  have hFs:ContDiffAt ℝ ⊤ F 0:=hF.2.1
  have hRs:ContDiffAt ℝ ⊤ R 0:=hR.2.1
  have hWs:ContDiffAt ℝ ⊤ W 0:=(rawTopNativeActualWordSmoothTop432 ds).contDiffAt
  have hMs:ContDiffAt ℝ ⊤ mid 0:=by
    have hh:=hWs
    rw [←map_zero (rawTopNativeFlatInputRead432 N)] at hh
    exact hh.comp _ (rawTopNativeFlatInputRead432 N).contDiff.contDiffAt
  have hg:ContDiffAt ℝ ⊤ g 0:=hFs.prodMk (hMs.prodMk hRs)
  have hF0:F 0=1:=by
    unfold F V
    rw [actualOldPhysicalInsertedFieldZero432,actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn yL hδ hsmall]
    exact fund_one
  have hR0:R 0=1:=by
    unfold R V
    rw [actualOldPhysicalInsertedFieldZero432,actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn yR hδ hsmall]
    exact fund_one
  have hM0:mid 0=1:=by
    unfold mid W
    rw [Function.comp_apply,map_zero,rawTopNativePathDescriptorProduct432]
    rw [show rawTopPhysicalRealFrame432 (0:RawTopPhysicalPotential432 N.val) 1=U0 from by funext l;simp only [rawTopPhysicalRealFrame432,Pi.zero_apply,mul_zero,one_mul,U0];exact actualOldFrameExpZero432]
    rw [rawTopSignedTransportFlat432]
    exact fund_one
  have hg0:g 0=(1,(1,1)):=by simp [g,hF0,hR0,hM0]
  let D:ℝ:=(B+E)*(1+P+step.L:ℝ)
  have hD:1≤D:=by unfold D;nlinarith
  have hBC:B*(1+P:ℝ)≤D:=by unfold D;nlinarith
  have hlen:ds.length=step.L:=by unfold ds;rw [rawTopNativePathDescriptorLength432,List.length_replicate];rfl
  have hEC:(ds.length:ℝ)*E≤D:=by rw [hlen];unfold D;nlinarith
  have hG(k:ℕ)(hk1:1≤k)(hk4:k≤4):‖iteratedFDeriv ℝ k g 0‖≤D^k:=by
    have hFk:‖iteratedFDeriv ℝ k F 0‖≤D^k:=(hF.2.2 k hk1 hk4).trans (pow_le_pow_left₀ (by positivity) hBC _)
    have hRk:‖iteratedFDeriv ℝ k R 0‖≤D^k:=(hR.2.2 k hk1 hk4).trans (pow_le_pow_left₀ (by positivity) hBC _)
    have hMk:‖iteratedFDeriv ℝ k mid 0‖≤D^k:=(rawTopNativeLocalLinearJetNorm432 (rawTopNativeFlatInputRead432 N)
      (rawTopNativeFlatInputReadNorm432 N) W k (hWs.of_le (by simp))).trans
      ((hEcap N.val ds k hk4).trans (pow_le_pow_left₀ (by positivity) hEC _))
    exact rawTopNativeLocalProdJetCap432 F (fun t=>(mid t,R t)) 0 k _ (by positivity)
      (hFs.of_le (by simp)) ((hMs.prodMk hRs).of_le (by simp)) hFk
      (rawTopNativeLocalProdJetCap432 mid R 0 k _ (by positivity) (hMs.of_le (by simp)) (hRs.of_le (by simp)) hMk hRk)
  have hev:∀ᶠ t in 𝓝 (0:A),∀y:Site M.val,rawSiteOK432 G (V t) y:=by
    apply eventually_all.2
    intro y
    have hopen:IsOpen {u:Config N.val|rawSiteOK432 G u y}:=
      actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
    exact (actualOldPhysicalInsertedFieldContinuous432 U0).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (by simpa [V,actualOldPhysicalInsertedFieldZero432] using actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ))
  have he:f=ᶠ[𝓝 0] (rawTopNativeFixedConnectorFactor432∘g):=by
    filter_upwards [hev] with t ht
    unfold f g mid W
    simp only [Function.comp_apply]
    rw [rawTopNativePathDescriptorProduct432]
    have hU:rawTopPhysicalRealFrame432 (rawTopNativeFlatInputRead432 N t) 1=V t:=by
      funext l
      simp [rawTopPhysicalRealFrame432,actualOldPhysicalInsertedField432,rawTopNativeFlatInputRead432,U0,V]
    rw [hU,rawTopNativeFixedConnectorExact432]
    unfold rawConnector432 rawSelectedFrame432
    simp [ht,ds,yL,yR,xL,xR]
  have hconst:rawTopNativeActualConnectorPriceConst432 ψ h0 hψ=C*(B+E):=rfl
  refine ⟨by rw [hconst];nlinarith, (rawTopNativeFixedConnectorSmooth432.contDiffAt.comp 0 hg).congr_of_eventuallyEq he,?_⟩
  intro k hk hk4
  rw [(he.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds,hconst]
  exact (hCap A g 0 hg0 hg D hD hG k hk hk4).trans_eq (by unfold D;ring)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualConnectorUniformPrice432
