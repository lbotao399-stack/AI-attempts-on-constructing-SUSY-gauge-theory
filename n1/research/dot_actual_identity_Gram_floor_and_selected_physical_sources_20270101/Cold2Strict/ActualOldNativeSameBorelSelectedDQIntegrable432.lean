import ActualOldNativeSameBorelSelectedDQFixedBound432
import Mathlib.MeasureTheory.Integral.IntegrableOn

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter MeasureTheory
set_option maxHeartbeats 2000000
noncomputable section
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
variable (q:ActualOldDirectCol432 N)
local notation "b" => actualOldDirectFrameInput432 N q
local notation "Wt" => fun y:Site M.val=>actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)

local notation "Tsel" => actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T
local notation "D" => fun U e=>actualFirstSharedSiteBondRecord432 N M step.L step.J (Tsel U) step.hL hNM e
variable (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ<1)(e:Link M.val)(color:Fin 3)

include β in
theorem actualOldNativeSameBorelSelectedDQIntegrable432
    (hδQ:δQ<1)(hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    {X:Type*}[MeasurableSpace X](μ:Measure X)[IsFiniteMeasure μ]
    (U:X→Config N.val)(hU:Measurable U):
    Integrable (fun x=>if rawSiteOK432 G (U x) e.1∧rawSiteOK432 G (U x) (advance e.1 e.2)∧rawBondOK432 G (U x) a e
      then actualOldDirectReferenceDQValue432 N (U x) (D (U x) e) color q else 0) μ:=by
  let f:Config N.val→ℝ:=fun U0=>if rawSiteOK432 G U0 e.1∧rawSiteOK432 G U0 (advance e.1 e.2)∧rawBondOK432 G U0 a e
    then actualOldDirectReferenceDQValue432 N U0 (D U0 e) color q else 0
  have hf:Measurable f:=actualOldNativeSameBorelSelectedPhysicalDQBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    q a e color β hδQ.le hδ hsmall hmember
  obtain ⟨B,hB,hbound⟩:=actualOldNativeSameBorelSelectedDQFixedBound432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q a hδQ e color hδ hsmall hmember
  change Integrable (f ∘ U) μ
  apply Integrable.of_bound (hf.comp hU).aestronglyMeasurable B
  exact ae_of_all μ (fun x=>by simpa only [Function.comp_apply,Real.norm_eq_abs] using hbound (U x))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelSelectedDQIntegrable432
