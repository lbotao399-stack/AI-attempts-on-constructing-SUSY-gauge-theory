import Step05ActualNativeActualRootedUniformPrice432
import Step05ActualNativeLocalOccurrencePullback432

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

def rawTopNativeFlatInputRead432(N:ℕ+):ActualFrameInput N.val→L[ℝ]RawTopPhysicalPotential432 N.val:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun a e c=>a (e,c)
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }

theorem rawTopNativeFlatInputReadNorm432(N:ℕ+):‖rawTopNativeFlatInputRead432 N‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro e
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro c
  exact norm_le_pi_norm a (e,c)

theorem rawTopNativeActualRootedFlatInputJet432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(P:ℕ)
    (hLift:∀i j,|T.lift i j|≤(P:ℤ))(i:I):
    let U0:Config N.val:=fun _=>1
    let f:=fun a:A=>fundamental (rawRootedMin432 G (actualOldPhysicalInsertedField432 U0 a) y i)
    1≤rawTopNativeActualRootedPriceConst432 ψ h0 hψ∧ContDiffAt ℝ ⊤ f 0∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f 0‖≤(rawTopNativeActualRootedPriceConst432 ψ h0 hψ*(1+P:ℝ))^k:=by
  intro U0 f
  let F:=fun a:RawTopPhysicalPotential432 N.val=>fundamental (rawRootedMin432 G (rawTopPhysicalRealFrame432 a 1) y i)
  have h:=rawTopNativeActualRootedUniformPrice432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y ψ h0 hψ hUniq hδ hsmall P hLift i
  have he:f=F∘rawTopNativeFlatInputRead432 N:=by
    funext a
    unfold f F
    simp only [Function.comp_apply]
    congr 2
    funext e
    simp [rawTopPhysicalRealFrame432,actualOldPhysicalInsertedField432,rawTopNativeFlatInputRead432,U0]
  rw [he]
  have hF:ContDiffAt ℝ ⊤ F 0:=h.2.1
  have hS:ContDiffAt ℝ ⊤ (F∘rawTopNativeFlatInputRead432 N) 0:=by
    have hh:=hF
    rw [←map_zero (rawTopNativeFlatInputRead432 N)] at hh
    exact hh.comp _ (rawTopNativeFlatInputRead432 N).contDiff.contDiffAt
  refine ⟨h.1,hS,?_⟩
  intro k hk hk4
  exact (rawTopNativeLocalLinearJetNorm432 (rawTopNativeFlatInputRead432 N) (rawTopNativeFlatInputReadNorm432 N)
    F k (hF.of_le (by simp))).trans (h.2.2 k hk hk4)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFlatInputReadNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualRootedFlatInputJet432
