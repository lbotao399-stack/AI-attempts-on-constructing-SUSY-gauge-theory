import ActualOldNativeT0RectEquivalence432
import ActualOldNativeLiteralT0RawGeometry432
import ActualOldNativeRawReverseLikelihoodKeys432
/-! The literal complete T0 raw geometry discharges the full actual
Eq10.5 prerequisites with registered rectangle lift, exact bond member
and actual original full native product support. -/
noncomputable section
set_option maxHeartbeats 300000
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}

theorem actualOldNativeLiteralT0CoarseBoxMember432
    (order:Site M.val→FrameOrder)(zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))
    (e:Link M.val)(d:ActualFirstVariableOffsetChoice step.L step.J):
    (actualOldNativeT0BondDecode432 step.L step.J d).val=(actualOldNativeLiteralT0432 step.L step.J hNM order zz).member d:=rfl

theorem actualOldNativeLiteralT0CoarseBoxLift432
    (order:Site M.val→FrameOrder)(zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))
    (i:ActualOldNativeT0Label432 step.L step.J):
    actualOldFramePatchOffset432 (actualOldNativeT0Side432 step.L step.J) (actualOldNativeT0LiteralRectEquiv432 step.L step.J i)=
      (actualOldNativeLiteralT0432 step.L step.J hNM order zz).lift i:=actualOldNativeT0RectLift432 step.L step.J i

variable (order:Site M.val→FrameOrder)(zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))
variable (δF δQ Cn:ℝ)
local instance : Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩

theorem actualOldNativeLiteralT0CoarseBoxEligible432
    (U:Config N.val)(a:Site M.val→ActualOldNativeT0AxialTag432 step.L step.J)(b:Link M.val→ActualOldNativeT0BondTag432 step.L step.J)
    (hN:(∏l:ActualOldNativeReverseLikelihoodKey432 M.val,
      actualOldNativeRawReverseLikelihoodKey432 (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) U a b l)≠0)
    (y:Site M.val)(hFail:¬ rawSiteOK432 (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) U y):
    rawSiteEligible432 (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) U y (a y):=
  actualOldNativeRawLikelihoodKeyFullProductEligible432 (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) U a b hN y hFail
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0CoarseBoxMember432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0CoarseBoxLift432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0CoarseBoxEligible432
