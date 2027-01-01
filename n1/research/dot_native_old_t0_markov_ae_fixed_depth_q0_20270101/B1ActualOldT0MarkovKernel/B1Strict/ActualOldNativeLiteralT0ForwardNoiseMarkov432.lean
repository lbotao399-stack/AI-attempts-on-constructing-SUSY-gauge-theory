import ActualOldNativeLiteralT0ForwardNoiseKernelBorel432
import Mathlib.Probability.Kernel.WithDensity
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
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {N M:ℕ+}
local instance b1FixedQFwdMarkovN1:NeZero N.val:=⟨N.ne_zero⟩
local instance b1FixedQFwdMarkovM1:NeZero M.val:=⟨M.ne_zero⟩
local instance b1FixedQOldLinkProbability432:IsProbabilityMeasure (linkMeasure M.val):=by
  unfold linkMeasure
  infer_instance
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance b1FixedQFwdMarkovNonemptyB1:Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance b1FixedQFwdMarkovNonemptyDraw1:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩

/-- The actual old original conditional coarse probability kernel,
using the native original link product Haar and literal shared tag sum. -/
def actualOldNativeLiteralT0ForwardNoiseMarkov432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))(hδQ:δQ≤1)(β:ℝ):Kernel (Config N.val) (Config M.val):=
  (Kernel.const (Config N.val) (linkMeasure M.val)).withDensity
    (fun U V=>ENNReal.ofReal
      (actualOldNativeLiteralT0ForwardNoiseKernel432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U V))

theorem actualOldNativeLiteralT0ForwardNoiseMarkovApply432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))(hδQ:δQ≤1)(β:ℝ)(U:Config N.val)
    (hF:0≤δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432):
    actualOldNativeLiteralT0ForwardNoiseMarkov432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U=
      (linkMeasure M.val).withDensity (fun V=>ENNReal.ofReal
        (actualOldNativeLiteralT0ForwardNoiseKernel432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U V)):=by
  unfold actualOldNativeLiteralT0ForwardNoiseMarkov432
  have hM:Measurable (Function.uncurry (fun (U:Config N.val)(V:Config M.val)=>ENNReal.ofReal
        (actualOldNativeLiteralT0ForwardNoiseKernel432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U V))):=
    ENNReal.measurable_ofReal.comp
      (actualOldNativeLiteralT0ForwardNoiseKernelBorel432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β hF hFs)
  rw [Kernel.withDensity_apply _ hM,Kernel.const_apply]

theorem actualOldNativeLiteralT0ForwardNoiseIsMarkov432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))(hδQ:δQ≤1)(β:ℝ)
    (hF:0≤δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hCn:4*(actualOldNativeT0Side432 step.L step.J:ℝ)≤Cn):
    IsMarkovKernel (actualOldNativeLiteralT0ForwardNoiseMarkov432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β):=by
  constructor
  intro U
  rw [actualOldNativeLiteralT0ForwardNoiseMarkovApply432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U hF hFs]
  exact actualOldNativeLiteralT0ForwardNoiseProbability432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U hCn
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0ForwardNoiseMarkovApply432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0ForwardNoiseIsMarkov432
