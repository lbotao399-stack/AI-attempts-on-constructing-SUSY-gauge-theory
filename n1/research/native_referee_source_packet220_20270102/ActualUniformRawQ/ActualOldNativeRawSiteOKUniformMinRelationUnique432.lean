import ActualOldNativeRawUniformMinCoherent432
import ActualOldReverseRawPredictorMinimizerMeasurable432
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
/-- Actual original threshold chosen uniformly before finite patch
cardinality and period. The same scheduled δF is explicitly below it;
no fitted local Hessian or rooted minimizer callback. -/
theorem actualOldNativeRawSiteOKUniformMinRelationUnique432
    (hδF:0≤δF)(hThreshold:δF≤actualOldNativeUniformDeltaF432):
    ∀(y:Site M.val)(U:Config N.val),rawSiteOK432 G U y→
      ∀f:I→SU2,(U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y:=by
  obtain ⟨hρ,hε,hspec,hcap⟩:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hspec δF hδF hThreshold
  intro y U hok f hf
  exact actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U y hδF actualOldNativeUniformRho432 hερ hsmall hBρ hBπ (hcap I)
    hok f (rawRootedMin432 G U y) hf.1 (rawRootedMinRoot432 G U y)
      hf.2 (rawRootedMinCost432 G U y)
#print axioms actualOldNativeRawSiteOKUniformMinRelationUnique432
end
end Step17Source.Occupied.Marked
