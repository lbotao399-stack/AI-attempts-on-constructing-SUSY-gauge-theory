import Step05ActualNativeTwoStageActualPredictorModel432
import Step05ActualNativeTwoStageBankLocal432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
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

local notation "Y"=>A×A
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I


/-! Exact original model locality: both actual based tables and
preliminary paths, all actual weighted straight draws, no support
from a synthetic ideal predictor. -/
def rawTopNativeTwoStageReadAgree432(p q:Y)(d:RawTopNativePhysicalDescriptor432 N.val):Prop:=
  ∀c:Fin 3,p.1 (d.1,c)=q.1 (d.1,c)∧p.2 (d.1,c)=q.2 (d.1,c)

theorem rawTopNativeTwoStageRootedLocal432(ψ:F→Z)(U0:Config N.val)(y:Site M.val)(i:I)(p q:Y)
    (hBank:∀j k:I,∀o:FrameOrder,∀d∈rawTopNativeBasedPairDescriptors432
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) j k o,
        rawTopNativeTwoStageReadAgree432 p q d)
    (hPath:∀d∈rawTopNativePathDescriptors432 (fineCenter step.L step.hL hNM y)
      (actualOrderedLiftRoute (T.order y) (T.lift i)),rawTopNativeTwoStageReadAgree432 p q d):
    rawTopNativeTwoStageModelRooted432 (hNM:=hNM) T ψ U0 y i p=
      rawTopNativeTwoStageModelRooted432 (hNM:=hNM) T ψ U0 y i q:=by
  have hLog:rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψ U0 y p=
      rawTopNativeTwoStageModelLog432 (hNM:=hNM) T ψ U0 y q:=by
    unfold rawTopNativeTwoStageModelLog432
    rw [rawTopNativeTwoStageBasedBankLocal432 U0 _ _ _ p q hBank]
  unfold rawTopNativeTwoStageModelRooted432
  rw [hLog,rawTopNativeTwoStageWordLocal432 U0 _ p q hPath]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageRootedLocal432
