import ActualOldNativeRawPhysicalMeanEndpoints432
import ActualOldNativeLiteralT0Tags432
/-! Exact canonical literal centered table, complete axial and distinct
bond alternatives. This removes the decoder member premise for the literal
T0 table; it does not identify an unrelated supplied table with T0. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualFrameRowMinimizer851
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty B:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(z:Site M.val→FrameVec I)
local notation "T" => actualOldNativeLiteralT0432 step.L step.J hNM order z
def actualOldNativeLiteralT0RawGeometry432 (zz:Site M.val→FrameVec I) (δF δQ Cn:ℝ):
    RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=I) (Order:=FrameOrder)
      (TagA:=A) (TagB:=B) (Box:=Fin 4→Fin step.L)
      (Edge:=ActualOldRawPatchEdge432 (actualOldNativeLiteralT0432 step.L step.J hNM order zz).lift) (Face:=ActualOldRawPatchFace432 (actualOldNativeLiteralT0432 step.L step.J hNM order zz).lift) step.J:=
  actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (actualOldNativeLiteralT0432 step.L step.J hNM order zz)
    (fun (_:Site M.val) (a:A)=>a) (fun (_:Link M.val) (b:B)=>b.val)
    (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
end
end Step17Source.Occupied.Marked
#print Step17Source.Occupied.Marked.actualOldNativeLiteralT0RawGeometry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0RawGeometry432
