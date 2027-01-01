import Step05ActualNativeTwoStageLocalPairSmooth432
import Step05ActualNativeCopiedFineMarkMixedPath432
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
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "Y"=>A×A
local notation "Bank"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I

/-! True local selected model smoothness at independently selected
physical endpoint branches. No quantitative fixed-I compact radius
is needed, only genuine local IFT germ at the actual bank. -/
theorem rawTopNativeSparseBankBaseRead432(U0:Config N.val)(y:Site M.val)(b:ActualFrameInput N.val):
    (rawTopNativeTwoStageActualBasedBank432 U0 (fineCenter step.L step.hL hNM y) T.lift (T.order y)∘
      rawTopNativeCopiedFineMarkPullback432 (m:=M.val) step.L b) 0=
      actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U0:=by
  rw [Function.comp_apply,map_zero]
  funext i j o x y
  unfold rawTopNativeTwoStageActualBasedBank432 actualOldNativePhysicalBasedBank432
  simp only [Prod.fst_zero,Prod.snd_zero,actualOldPhysicalInsertedFieldZero432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSparseBankBaseRead432
