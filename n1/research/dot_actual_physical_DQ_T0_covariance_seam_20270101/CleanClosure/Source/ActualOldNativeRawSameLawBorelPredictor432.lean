import ActualOldNativeRawSameLawBorelFrameDirect432
import ActualOldNativeRawSameLawBorelBondCore432
/-! Literal original raw bond branch: exact normalizedGroupRead
in the physical quaternion coordinates of the same actual
connector average, and same tagged connector on failure. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
open Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section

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
variable (a:Site M.val→TagA)
theorem actualOldNativeRawPredictorFromUniqueBorel432(b:Link M.val→TagB)(hδ:(G).δQ≤1)
    (hUnique:∀y (U:Config N.val),rawSiteOK432 G U y→
      ∀h k:I→SU2,h T.r0=1→k T.r0=1→
      (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
        totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→
      (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
        totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→h=k):
    Measurable (fun U:Config N.val=>rawPredictor432 G U a b hδ):=
  actualOldNativeRawPredictorBorel432 G a
    (fun y i=>actualOldNativeRawSelectedFrameBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a y i (hUnique y))
    b hδ

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPredictorFromUniqueBorel432
