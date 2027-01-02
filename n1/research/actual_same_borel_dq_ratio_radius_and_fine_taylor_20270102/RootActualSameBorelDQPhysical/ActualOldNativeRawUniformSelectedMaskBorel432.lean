import ActualOldNativeRawPredictorUniformBorel432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
open Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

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
theorem actualOldNativeRawSelectedFrameUniformBorel432(y:Site M.val)(i:I)
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    Measurable (fun U:Config N.val=>rawSelectedFrame432 G U a y i):=by
  have hs:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hF hFsmall
  apply actualOldNativeRawSelectedFrameBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a y i
  intro U hOK h k hr kr hh hk
  exact actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y
    hF actualOldNativeRawBorelUniformRadius432 hερ hsmall hBρ hBπ (hs.2.2.2 I) hOK h k hr kr hh hk

theorem actualOldNativeRawBondOKUniformBorel432(e:Link M.val)
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    MeasurableSet {U:Config N.val|rawBondOK432 G U a e}:=
  actualOldNativeRawBondOKBorel432 G a (fun y i=>actualOldNativeRawSelectedFrameUniformBorel432
    (hNM:=hNM) T axialDecode member decode δF δQ Cn a y i hF hFsmall) e

theorem actualOldNativeRawSelectedMaskUniformBorel432(e:Link M.val)
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    MeasurableSet {U:Config N.val|rawSiteOK432 G U e.1∧
      rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e}:=by
  exact (actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e.1).measurableSet.inter
    ((actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (advance e.1 e.2)).measurableSet.inter
      (actualOldNativeRawBondOKUniformBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e hF hFsmall))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSelectedMaskUniformBorel432
