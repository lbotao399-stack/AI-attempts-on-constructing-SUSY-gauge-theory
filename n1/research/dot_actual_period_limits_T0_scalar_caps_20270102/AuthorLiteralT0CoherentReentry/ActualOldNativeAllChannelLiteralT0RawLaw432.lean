import ActualOldNativeAllChannelLiteralT0432
import ActualOldNativeLiteralT0RawLawFixed432
/-! The all-H literal T0 geometry keeps the exact original native raw
tag law fixed. Only the physical frame order/log is changed, neither
the samples nor draw weights. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
set_option maxHeartbeats 200000
local notation "H"=>ActualOldNativeAffineChannel432
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "AA"=>ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB"=>ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(h:H)
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order

theorem actualOldNativeAllChannelLiteralT0RawLaw432(δF δQ Cn:ℝ):
    actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h)
      (fun (_:Site M.val) (a:AA)=>a) (fun (_:Link M.val) (b:BB)=>b.val)
      (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn=
    actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order 0 δF δQ Cn:=by
  exact actualOldNativeLiteralT0RawGeometryFixed432 (step:=step) (hNM:=hNM)
    (actualOldNativeAllChannelLiteralOrder432 order h) order 0 0 δF δQ Cn
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelLiteralT0RawLaw432
