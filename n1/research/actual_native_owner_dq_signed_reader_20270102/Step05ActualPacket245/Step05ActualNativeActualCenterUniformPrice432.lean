import Step05ActualNativeActualRootedFlatInputJet432
import Step05ActualNativeFixedSampleCenterUniformPrice432
import Step05ActualNativeRawRootedFlat432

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
local notation "Input" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "D"=>Fin step.J→(Fin 4→Fin step.L)
local notation "S"=>D→(Fin 3→ℝ)

theorem rawTopNativeActualCenterUniformPrice432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(P:ℕ)
    (hLift:∀i j,|T.lift i j|≤(P:ℤ))(φ:S→(Fin 3→ℝ))(hφ0:φ 0=0)
    (hφ:ContDiffAt ℝ ⊤ φ 0) (rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v)):
    let U0:Config N.val:=fun _=>1
    let V:=actualOldPhysicalInsertedField432 U0
    let f:=fun a:Input=>fundamental (rawTopOriginalCenter432 G rad (V a) y)
    let B:=rawTopNativeFixedCenterPriceConst432 φ hφ*rawTopNativeActualRootedPriceConst432 ψ h0 hψ
    1≤B∧f 0=1∧ContDiffAt ℝ ⊤ f 0∧∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f 0‖≤(B*(1+P:ℝ))^k:=by
  intro U0 V f B
  let i:=fun d:D=>rawTopOriginalCenterSample432 G y d
  have hR(d:D):=rawTopNativeActualRootedFlatInputJet432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y ψ h0 hψ hUniq hδ hsmall P hLift (i d)
  have hC:=rawTopNativeFixedSampleCenterUniformPrice432 (A:=ActualFrameInput N.val) G φ hφ0 hφ rad hUnique
  have hB0:1≤rawTopNativeActualRootedPriceConst432 ψ h0 hψ:=(hR (Classical.choice inferInstance)).1
  have hB:1≤rawTopNativeActualRootedPriceConst432 ψ h0 hψ*(1+P:ℝ):=by nlinarith
  have hFlat(d:D):rawRootedMin432 G (V 0) y (i d)=1:=by
    unfold V
    rw [actualOldPhysicalInsertedFieldZero432]
    exact actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall _
  have h:=hC.2 V 0 y hFlat (fun d=>(hR d).2.1) _ hB (fun d=>(hR d).2.2)
  refine ⟨by unfold B;nlinarith [hC.1],h.1,h.2.1,?_⟩
  intro k hk hk4
  exact (h.2.2 k hk hk4).trans_eq (by unfold B;ring)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCenterUniformPrice432
