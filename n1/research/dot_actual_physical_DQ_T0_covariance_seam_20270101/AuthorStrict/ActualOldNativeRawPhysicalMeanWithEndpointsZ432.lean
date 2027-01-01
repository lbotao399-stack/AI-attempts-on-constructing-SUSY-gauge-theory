import ActualOldNativeRawPhysicalMeanContinuous432
import ActualOldNativeRawPhysicalMeanEndpoints432
import ActualOldNativeRawSiteOKAlongInsertion432
/-! Physical successful bond event persists on the genuine raw path
whenever the same literal based minimum logs form a continuous local
branch. Original decoder/member and successful site mask are preserved;
no arbitrary raw connector continuity premise. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualFrameRowMinimizer851
open Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 500000
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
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


theorem actualOldNativeRawPhysicalMeanWithEndpointsZ432
    (U:Config N.val)(a:Site M.val→TagA)(e:Link M.val)(Z:Site M.val→FrameVec I)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hminL:∀(q:I→SU2),
      totalCost (actualOldOrderedCompactBasedPair432 U
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1))) (fun _=>1/24)
        (fun i=>actualFrameExpGroup (fun c=>Z e.1 (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1))) (fun _=>1/24) q)
    (hminR:∀(q:I→SU2),
      totalCost (actualOldOrderedCompactBasedPair432 U
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)))) (fun _=>1/24)
        (fun i=>actualFrameExpGroup (fun c=>Z (advance e.1 e.2) (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)))) (fun _=>1/24) q)
    (hm:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2)):
    rawBondAverage432 G U a e=
      actualOldNativePhysicalQuaternionAverage432 N U
        {(actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM e) with
          zL:=Z e.1,zR:=Z (advance e.1 e.2)}:=by
  let T':ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I):={T with z:=Z}
  exact actualOldNativeRawPhysicalMeanEndpoints432 (hNM:=hNM) T' axialDecode member decode δF δQ Cn a U e hminL hminR hδF hF hm hL hR
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPhysicalMeanWithEndpointsZ432
