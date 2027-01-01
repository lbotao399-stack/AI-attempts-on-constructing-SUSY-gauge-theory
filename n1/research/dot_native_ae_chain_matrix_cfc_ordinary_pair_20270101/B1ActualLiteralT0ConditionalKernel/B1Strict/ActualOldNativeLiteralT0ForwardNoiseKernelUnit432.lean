import ActualOldNativeForwardNoiseConditionalGeneric432
import ActualOldNativeLiteralT0JointTagLaw432
/-! Original literal T0 fixed-input forward block noise law, actual
shared tag probabilities and same original Q. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameCompletedProjector851
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {N M:ℕ+}
local instance b1FixedQFwdN1:NeZero N.val:=⟨N.ne_zero⟩
local instance b1FixedQFwdM1:NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance b1FixedQFwdNonemptyB1:Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance b1FixedQFwdNonemptyDraw1:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩

def actualOldNativeLiteralT0ForwardNoiseKernel432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))
    (hδQ:δQ≤1)(β:ℝ)(U:Config N.val)(V:Config M.val):ℝ:=
  actualOldNativeForwardNoiseConditionalDensity432
    (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn)
    hδQ β step.κ U V
#check actualOldNativeLiteralT0ForwardNoiseKernel432

theorem actualOldNativeLiteralT0ForwardNoiseKernelNonneg432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))
    (hδQ:δQ≤1)(β:ℝ)(U:Config N.val)(V:Config M.val):
    0≤actualOldNativeLiteralT0ForwardNoiseKernel432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U V:=
  actualOldNativeForwardNoiseConditionalNonneg432
    (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn)
    hδQ β step.κ U V

theorem actualOldNativeLiteralT0ForwardNoiseKernelUnit432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))
    (hδQ:δQ≤1)(β:ℝ)(U:Config N.val)(hCn:4*(actualOldNativeT0Side432 step.L step.J:ℝ)≤Cn):
    let K:=actualOldNativeLiteralT0ForwardNoiseKernel432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U
    Integrable K (linkMeasure M.val)∧(∫V:Config M.val,K V ∂linkMeasure M.val)=1:=
  actualOldNativeForwardNoiseConditionalUnit432
    (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn)
    hδQ β step.κ U
    (actualOldNativeLiteralT0JointTagUnit432 (step:=step) (hNM:=hNM) δF δQ Cn order zz U hCn)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0ForwardNoiseKernel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0ForwardNoiseKernelNonneg432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0ForwardNoiseKernelUnit432
