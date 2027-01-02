import Step05ActualNativeX0LiteralEntry432
import Step05ActualNativeFineCenterLifted432
import Step05ActualNativeCrossPeriodCanonicalFrameResponse432

/-! Literal original X0 fine-column frame response rebind to actual lifted canonical coordinate, preserving same selected center and pair roster. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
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

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ


theorem rawTopNativeActualFineBasisFrameResponse432(y0:LiftVector)(q:RawTopNativeLiftedJetSlot432)(i:I)(c:Fin 3):
    rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      (fun ec=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=N.val) q) ec.1 ec.2)
      (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0) i c=
      rawTopNativeCanonicalLiftFrameResponse432 N.val (fun j=>(step.L:ℤ)*y0 j) T.lift q i c:=by
  unfold rawTopNativeFlatFrameResponse432 rawTopNativeCanonicalLiftFrameResponse432
  have hs:(G).site (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0)=
      (fun j=>rawTopNativePeriodizeLiftSite432 (n:=N.val)
        (rawTopNativeLiftedPathEnd432 (fun v=>(step.L:ℤ)*y0 v) (canonicalRoute (T.lift j)))):=by
    funext j
    change endSigned (fineCenter step.L step.hL hNM (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0))
      (canonicalRoute (T.lift j))=_
    rw [rawTopNativeFineCenterLifted432 (hNM:=hNM),rawTopNativePeriodizedPathEnd432]
  rw [hs]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineBasisFrameResponse432
