import ActualOldNativeRawSiteOKUniformMinRelationUnique432
import ActualOldNativeRawReverseLikelihoodBorel432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativePathJetPrice851
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal
noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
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
theorem actualOldNativeRawUniformPredictorLikelihoodBorel432
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
    (hδF:0≤δF)(hThreshold:δF≤actualOldNativeUniformDeltaF432):
    Measurable (fun U:Config N.val=>rawPredictor432 G U a b hδQ) ∧
    (∀l:Site M.val×Option (Fin 4),Measurable (fun U:Config N.val=>actualOldNativeRawReverseLikelihood432 G U a b l)):=by
  let hUnique:=actualOldNativeRawSiteOKUniformMinRelationUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδF hThreshold
  exact ⟨rawPredictorMeasurable432 G hUnique a b hδQ,
    fun l=>actualOldNativeRawReverseLikelihoodBorel432 G hUnique a b l⟩
#print axioms actualOldNativeRawUniformPredictorLikelihoodBorel432
end
end Step17Source.Occupied.Marked
