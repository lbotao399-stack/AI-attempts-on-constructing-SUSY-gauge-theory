import ActualFirstLiteralTaggedGeometry432
import ActualFirstRawMeasuredSignedHardMIDTangent432

/-! The literal §7.1 complete lifted roster and actual variable-offset
tag push is supplied rather than an arbitrary hMember callback. The
actual hard root map is still separate in this canonical graph. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
variable {N M:ℕ+}{step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "IP" => ActualOldNativeT0Label432 step.L step.J
local notation "TA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "TB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local instance : Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
variable (order:Site M.val→FrameOrder)(z:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))
local notation "P" => actualOldNativeLiteralT0432 (N:=N) (M:=M) step.L step.J hNM order z
local notation "G" => actualFirstLiteralTaggedGeometry432 (step:=step) (hNM:=hNM) order z
local notation "A0" => ActualFrameInput (N*2).val

theorem actualFirstLiteralTaggedMeasuredSignedHard432(δF δQ Cn:ℝ)
    (a:Site M.val→TA)(b:Link M.val→TB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (r:Site N.val→Site (N*2).val)(h:ActualOldNativeSignedPhysicalChannel432)(A:A0)(i j:Fin 2):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
    let T:=actualFirstCompactSignedInput432 h (actualFirstCompactNativeMIDScalarTangent432 N r A)
    HasDerivAt (fun t:ℝ=>fundamental (rawPredictor432 (G δF δQ Cn)
      (actualOldNativeSignedPhysicalField432 h (actualFirstCompactNativeMIDField432 N r A t))
      a b hδQ e) i j)
      (actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>T (l,c))) i j) 0:=by
  exact actualFirstRawMeasuredSignedHardMIDTangentDirect432 (hNM:=hNM) P
    (fun _ (a:TA)=>a) (fun _ (t:TB)=>t.val) (fun _ d=>actualOldNativeT0BondDecode432 step.L step.J d)
    δF δQ Cn a b hδQ hδ hQ e (fun _=>rfl) r h A i j

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstLiteralTaggedMeasuredSignedHard432
