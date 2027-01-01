import ActualOldNativeExistingT0RawDecode432
import ActualOldNativeLiteralT0Registration432
/-! Transport the literal T0 tags through an actual existing complete
centered table label equivalence. The registered decoder is not imposed
on an arbitrary unregistered historical tag bank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualFrameRowMinimizer851
noncomputable section
set_option maxHeartbeats 1000000
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (hInj:Function.Injective T.lift)
variable (hBound:∀u k,|T.lift u k|≤((actualOldNativeT0Radius432 step.L step.J):ℤ))
variable (hCover:∀z:LiftVector,(∀k,|z k|≤((actualOldNativeT0Radius432 step.L step.J):ℤ))→∃u,T.lift u=z)
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B" => ActualOldNativeT0BondTag432 step.L step.J
local notation "E" => actualOldNativeT0ExistingLabelEquiv432 step.L step.J T hInj hBound hCover
local instance : Nonempty B:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
include hInj hBound hCover
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeExistingT0RawGeometry432 (hNM:=hNM) T hInj hBound hCover δF δQ Cn

theorem actualOldNativeExistingT0PhysicalNormalizedMean432
    (U:Config N.val)(a:Site M.val→A)(b:Link M.val→B)(e:Link M.val)
    (hminL:∀(q:I→SU2),totalCost (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1))) (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun c=>T.z e.1 (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1))) (fun _=>1/24) q)
    (hminR:∀(q:I→SU2),totalCost (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)))) (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun c=>T.z (advance e.1 e.2) (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)))) (fun _=>1/24) q)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(hδQ:(G).δQ≤1)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e):
    fundamental (rawPredictor432 G U a b hδQ e)=
      actualOldDirectReferencePredictorMatrix432 N U (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM e):=by
  exact actualOldNativeRawPhysicalNormalizedMeanEndpoints432 (hNM:=hNM) T
    (fun (_:Site M.val) (a:A)=>((E).symm a.1,a.2)) (fun (_:Link M.val) (b:B)=>(E).symm b.val)
    (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J)
    δF δQ Cn a U e hminL hminR hδF hF b hδQ (fun d=>(actualOldNativeExistingT0RawDecodeMember432 (hNM:=hNM) T hInj hBound hCover δF δQ Cn e d).1) hL hR hBond
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeExistingT0PhysicalNormalizedMean432
