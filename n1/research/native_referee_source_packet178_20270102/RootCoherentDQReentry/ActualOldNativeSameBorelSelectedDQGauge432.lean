import ActualOldNativeSameBorelSelectedDQReentry432
import ActualOldNativeRawSelectedDQBorel432
import ActualOldDirectDQColorGaugeFromPhysical432
import ActualOldPhysicalBorelFrameBank432
import ActualOldNativeChosenLogBasedMin432
import ActualOldPhysicalReferenceGermDerivativeRebind432
import ActualOldNativeRawPhysicalPathEq432


/-! Actual historical raw predictor and direct physical DQ have
the same derivative on their genuine selected smooth success
branch. The actual inserted field, global chosen h/c compact
minima, uniform before-L threshold, original decoder table and
both successful masks are retained. No arbitrary DQ callback,
external H inverse, or continuity of minimizer selection. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 2000000
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable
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
variable (U:Config N.val)(q:ActualOldDirectCol432 N)
local notation "b" => actualOldDirectFrameInput432 N q
local notation "Ut" => fun t:ℝ=>actualOldPhysicalInsertedField432 U (t • b)
local notation "Wt" => fun y:Site M.val=>actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)

local notation "Tsel" => actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U
local notation "D" => fun e=>actualFirstSharedSiteBondRecord432 N M step.L step.J (Tsel) step.hL hNM e

theorem actualOldNativeSameBorelSelectedDQGauge432
    (g:Site N.val→SU2)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)
    (c:Fin 3)(hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    actualOldDirectReferenceDQValue432 N U ((D) e) c q=
      ∑d:Fin 3,adjColor ((g ((D) e).rootL)⁻¹) c d*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
          (actualOldProtectedRecordGauge432 N g ((D) e))
          (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) d:=by
  let B:=actualOldNativeSameBorelFrameBank432 (hNM:=hNM) T
  have hHL:=actualOldNativeChosenLogUniformH432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U e.1
    hδ hsmall hL ((B e.1).h U) ((B e.1).c ((B e.1).h U)) ((B e.1).hmin U) ((B e.1).cmin ((B e.1).h U))
  have hHR:=actualOldNativeChosenLogUniformH432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U (advance e.1 e.2)
    hδ hsmall hR ((B (advance e.1 e.2)).h U) ((B (advance e.1 e.2)).c ((B (advance e.1 e.2)).h U))
    ((B (advance e.1 e.2)).hmin U) ((B (advance e.1 e.2)).cmin ((B (advance e.1 e.2)).h U))
  have hSame:=actualOldNativeSameBorelSelectedDQReentry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U q a β hδQ e hδ hsmall hL hR hBond hmember
  have hn:actualOldDirectReferencePredictorMatrix432 N U ((D) e)≠0:=by
    rw [←hSame.1]
    exact actualOldNativeFundamentalNonzero432 _
  exact actualOldDirectReferenceDQGaugeFromPhysical432 N g U ((D) e) q c hHL.2.2.1 hHR.2.2.1
    (actualOldDirectProtectedMeanPositive432 N U ((D) e) (actualOldDirectFrameInput432 N q) hn)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelSelectedDQGauge432
