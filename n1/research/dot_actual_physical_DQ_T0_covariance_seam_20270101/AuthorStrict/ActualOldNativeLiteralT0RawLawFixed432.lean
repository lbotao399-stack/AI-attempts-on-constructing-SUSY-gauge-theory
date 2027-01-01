import ActualOldNativeLiteralT0PhysicalMean432
/-! The literal raw T0 law has fixed geometric labels and draw weights:
chosen physical frame logs and selected frame order do not re-sample the
raw law. This equality holds definitionally on the exact geometry. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J

theorem actualOldNativeLiteralT0RawGeometryFixed432
    (o1 o2:Site M.val→FrameOrder)(z1 z2:Site M.val→FrameVec I)(δF δQ Cn:ℝ):
    actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) o1 z1 δF δQ Cn=
      actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) o2 z2 δF δQ Cn:=rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0RawGeometryFixed432
