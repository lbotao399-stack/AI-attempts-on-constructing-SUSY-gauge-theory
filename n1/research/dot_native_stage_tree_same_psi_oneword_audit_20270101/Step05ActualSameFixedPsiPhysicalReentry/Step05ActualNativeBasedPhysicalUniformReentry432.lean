import Step05ActualNativeBasedFixedUniformBranch432
import ActualOldNativeJointSameBorelFlatIFTGiven432
import Step05ActualNativeRawRootedPhysicalSmooth432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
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

/-! Same fixed finite ambient actual ψ can be transported through any
actual period and physical inserted field. The native field CLM only
relabels the three real colors per stored link. -/
include axialDecode member decode δQ Cn in
theorem rawTopNativeActualBasedPhysicalUniformReentry432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    let U0:Config N.val:=fun _=>1
    let X:=RawTopPhysicalPotential432 N.val
    ∀ᶠ a:X in 𝓝 0, ψ (rawTopNativeActualBasedBank432 r T.lift σ a)=
      actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (rawTopPhysicalRealFrame432 a 1) y:=by
  intro U0 X
  let C:X→L[ℝ]A:=LinearMap.toContinuousLinearMap {
    toFun:=fun a p=>a p.1 p.2
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }
  let F:X→Config N.val:=fun a=>rawTopPhysicalRealFrame432 a 1
  have he:F=(actualOldPhysicalInsertedField432 U0)∘C:=by
    funext a e
    simp [F,C,U0,rawTopPhysicalRealFrame432,actualOldPhysicalInsertedField432]
  have hc:Continuous F:=by rw [he];exact (actualOldPhysicalInsertedFieldContinuous432 U0).comp C.continuous
  have h0:F 0=U0:=by
    rw [he,Function.comp_apply,map_zero]
    exact actualOldPhysicalInsertedFieldZero432 U0
  have ht:Tendsto F (𝓝 (0:X)) (𝓝 U0):=by rw [←h0];exact hc.continuousAt
  have h:=actualOldNativeJointSameBorelFlatIFTGiven432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ hsmall ψ hUniq
  filter_upwards [ht.eventually h] with a ha
  exact ha

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualBasedPhysicalUniformReentry432
