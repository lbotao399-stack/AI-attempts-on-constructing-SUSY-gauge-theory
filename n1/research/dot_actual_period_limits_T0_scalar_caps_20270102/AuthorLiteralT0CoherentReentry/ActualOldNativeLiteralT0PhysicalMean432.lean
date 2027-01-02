import ActualOldNativeLiteralT0RawGeometry432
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
variable (order:Site M.val→FrameOrder)
variable (δF δQ Cn:ℝ)
theorem actualOldNativeLiteralT0RawDecodeMember432(zz:Site M.val→FrameVec I)(e:Link M.val)(d:ActualFirstVariableOffsetChoice step.L step.J):
    (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn).sampleLeft e ((actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn).decode e d)=(actualOldNativeLiteralT0432 step.L step.J hNM order zz).member d ∧
    (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn).sampleRight e ((actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn).decode e d)=(actualOldNativeLiteralT0432 step.L step.J hNM order zz).member d:=⟨rfl,rfl⟩

theorem actualOldNativeLiteralT0PhysicalNormalizedMean432
    (zz:Site M.val→FrameVec I)
    (U:Config N.val)(a:Site M.val→A)(b:Link M.val→B)(e:Link M.val)
    (hminL:∀(q:I→SU2),totalCost (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) (actualOldNativeLiteralT0432 step.L step.J hNM order zz).lift ((actualOldNativeLiteralT0432 step.L step.J hNM order zz).order e.1))) (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun c=>(actualOldNativeLiteralT0432 step.L step.J hNM order zz).z e.1 (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) (actualOldNativeLiteralT0432 step.L step.J hNM order zz).lift ((actualOldNativeLiteralT0432 step.L step.J hNM order zz).order e.1))) (fun _=>1/24) q)
    (hminR:∀(q:I→SU2),totalCost (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) (actualOldNativeLiteralT0432 step.L step.J hNM order zz).lift ((actualOldNativeLiteralT0432 step.L step.J hNM order zz).order (advance e.1 e.2)))) (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun c=>(actualOldNativeLiteralT0432 step.L step.J hNM order zz).z (advance e.1 e.2) (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) (actualOldNativeLiteralT0432 step.L step.J hNM order zz).lift ((actualOldNativeLiteralT0432 step.L step.J hNM order zz).order (advance e.1 e.2)))) (fun _=>1/24) q)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(hδQ:(actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn).δQ≤1)
    (hL:rawSiteOK432 (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn) U e.1)(hR:rawSiteOK432 (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn) U (advance e.1 e.2))
    (hBond:rawBondOK432 (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn) U a e):
    fundamental (rawPredictor432 (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn) U a b hδQ e)=
      actualOldDirectReferencePredictorMatrix432 N U (actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeLiteralT0432 step.L step.J hNM order zz) step.hL hNM e):=by
  exact actualOldNativeRawPhysicalNormalizedMeanEndpoints432 (hNM:=hNM) (actualOldNativeLiteralT0432 step.L step.J hNM order zz)
    (fun (_:Site M.val) (a:A)=>a) (fun (_:Link M.val) (b:B)=>b.val)
    (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J)
    δF δQ Cn a U e hminL hminR hδF hF b hδQ (fun _=>rfl) hL hR hBond
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0RawDecodeMember432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0PhysicalNormalizedMean432
