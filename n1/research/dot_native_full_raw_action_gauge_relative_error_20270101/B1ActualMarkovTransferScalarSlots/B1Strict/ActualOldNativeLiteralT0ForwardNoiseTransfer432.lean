import ActualOldNativeLiteralT0ForwardNoiseMarkov432
import Mathlib.Probability.Kernel.Composition.MeasureComp
/-! Actual shared original finite forward block density is jointly
Borel in physical U and V. Each original tag weight is the true
site/bond probability and each compact noise kernel uses exactly
the same actual selected raw predictor. No independently fitted law. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairReferenceMeasurable851
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {N M:ℕ+}
local instance b1FixedQFwdTransferN1:NeZero N.val:=⟨N.ne_zero⟩
local instance b1FixedQFwdTransferM1:NeZero M.val:=⟨M.ne_zero⟩
local instance b1OldLinkTransferProbability432:IsProbabilityMeasure (linkMeasure M.val):=by
  unfold linkMeasure
  infer_instance
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance b1FixedQFwdTransferNonemptyB1:Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance b1FixedQFwdTransferNonemptyDraw1:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩

/-- The actual original physical forward block Markov action
preserves total mass of any given incoming measure. It does not
prove that the interacting incoming measure is itself normalized. -/
theorem actualOldNativeLiteralT0ForwardNoiseMassPreserved432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))(hδQ:δQ≤1)(β:ℝ)
    (hF:0≤δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hCn:4*(actualOldNativeT0Side432 step.L step.J:ℝ)≤Cn)
    (μ:Measure (Config N.val)):
    let K:=actualOldNativeLiteralT0ForwardNoiseMarkov432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β
    (K ∘ₘ μ) Set.univ=μ Set.univ:=by
  intro K
  letI:IsMarkovKernel K:=actualOldNativeLiteralT0ForwardNoiseIsMarkov432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β hF hFs hCn
  exact Measure.comp_apply_univ

theorem actualOldNativeLiteralT0ForwardNoiseTransfer432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))(hδQ:δQ≤1)(β:ℝ)
    (hF:0≤δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hCn:4*(actualOldNativeT0Side432 step.L step.J:ℝ)≤Cn)
    (μ:Measure (Config N.val))(s:Set (Config M.val))(hs:MeasurableSet s):
    let K:=actualOldNativeLiteralT0ForwardNoiseMarkov432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β
    (K ∘ₘ μ) s=∫⁻ U,∫⁻ V in s,ENNReal.ofReal
      (actualOldNativeLiteralT0ForwardNoiseKernel432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U V)
      ∂linkMeasure M.val ∂μ:=by
  intro K
  rw [Measure.bind_apply hs K.aemeasurable]
  apply lintegral_congr
  intro U
  rw [actualOldNativeLiteralT0ForwardNoiseMarkovApply432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U hF hFs]
  exact withDensity_apply _ hs
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0ForwardNoiseMassPreserved432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0ForwardNoiseTransfer432
