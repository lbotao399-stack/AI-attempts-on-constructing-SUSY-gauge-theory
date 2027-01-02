import ActualOldNativeRawBasedMinUnique432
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
theorem actualOldNativeRawSiteOKMinRelationUnique432
    (hδF:0≤δF)(hsmall:actualOldCompactWeakLogBound432 I δF<Real.pi)
    (s:Set (FrameVec I))(hs:Convex ℝ s)
    (hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldCompactWeakLogBound432 I δF)→z∈s)
    (hH:∀(y:Site M.val)(U:Config N.val),rawSiteOK432 G U y→
      ∀z∈s,‖actualFrameJacobian U
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) 0 z-frameH0‖≤(1/2:ℝ)):
    ∀(y:Site M.val)(U:Config N.val),rawSiteOK432 G U y→
      ∀f:I→SU2,(U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y:=by
  intro y U hok f hf
  have hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)≤δF:=by
    intro i j o
    rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y i j o (T.order y)]
    exact (hok i j o (T.order y)).le
  exact actualOldNativeSharedRawRootedMinUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U y (T.order y) δF hδF hW hsmall s hs hbox (hH y U hok)
      f (rawRootedMin432 G U y) hf.1 (rawRootedMinRoot432 G U y)
      hf.2 (rawRootedMinCost432 G U y)
#print axioms actualOldNativeRawSiteOKMinRelationUnique432
end
end Step17Source.Occupied.Marked
