import Step05ActualNativeFixedBasedRootedPhysical432
import Step05ActualNativeBasedRootedUniformJet432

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

/-! The actual original rooted group, not merely its smooth model,
has its before-period flat jet price from the same fixed physical
based ambient IFT branch and original registered ordered paths. -/
def rawTopNativeActualRootedPriceConst432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432):ℝ:=
  Classical.choose (rawTopNativeBasedRootedUniformJet432 ψ h0 hψ)

theorem rawTopNativeActualRootedUniformPrice432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(P:ℕ)
    (hLift:∀i j,|T.lift i j|≤(P:ℤ))(i:I):
    let X:=RawTopPhysicalPotential432 N.val
    let f:=fun a:X=>fundamental (rawRootedMin432 G (rawTopPhysicalRealFrame432 a 1) y i)
    1≤rawTopNativeActualRootedPriceConst432 ψ h0 hψ∧ContDiffAt ℝ ⊤ f 0∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f 0‖≤(rawTopNativeActualRootedPriceConst432 ψ h0 hψ*(1+P:ℝ))^k:=by
  intro X f
  let B:=rawTopNativeActualRootedPriceConst432 ψ h0 hψ
  obtain ⟨hB,hJet⟩:=Classical.choose_spec (rawTopNativeBasedRootedUniformJet432 ψ h0 hψ)
  let z:=fun a:X=>ψ (rawTopNativeActualBasedBank432 r T.lift σ a)
  let W:=fun a:X=>rawTopNativeFixedRootedFrameFactor432
        (rawTopNativeFrameMemberCLM432 T.r0 (z a),rawTopNativeFrameMemberCLM432 i (z a),
         fundamental (rawTopNativeDescriptorProduct432
           (rawTopNativePathDescriptors432 r (actualOrderedLiftRoute σ (T.lift i))) a))
  have h:=hJet N.val r T.lift σ P hLift T.r0 i
  have he:f=ᶠ[𝓝 0] W:=by
    filter_upwards [rawTopNativeActualFixedBasedRootedPhysical432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y ψ hUniq hδ hsmall] with a ha
    unfold f W
    rw [ha i,rawTopNativeFixedRootedFrameFactorExact432,rawTopNativePathDescriptorProduct432]
    rfl
  refine ⟨hB,h.1.congr_of_eventuallyEq he,?_⟩
  intro k hk hk4
  rw [(he.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds]
  exact h.2 k hk hk4

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualRootedUniformPrice432
