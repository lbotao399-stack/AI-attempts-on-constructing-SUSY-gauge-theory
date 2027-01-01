import ActualOldNativeRawPhysicalMeanWithEndpointsZ432
import ActualOldNativeRawPhysicalMeanAt432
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

theorem actualOldNativeRawBondOKEventuallyInsertedEndpoints432
    (U:Config N.val)(b:ActualFrameInput N.val)(a:Site M.val→TagA)(e:Link M.val)
    (Z:ℝ→Site M.val→FrameVec I)(hZL:ContinuousAt (fun t=>Z t e.1) 0)
    (hZR:ContinuousAt (fun t=>Z t (advance e.1 e.2)) 0)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hminL:∀ᶠ t in nhds (0:ℝ),∀(q:I→SU2),
      totalCost (actualOldOrderedCompactBasedPair432 (actualOldPhysicalInsertedField432 U (t • b))
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1))) (fun _=>1/24)
        (fun i=>actualFrameExpGroup (fun c=>Z t e.1 (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 (actualOldPhysicalInsertedField432 U (t • b))
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1))) (fun _=>1/24) q)
    (hminR:∀ᶠ t in nhds (0:ℝ),∀(q:I→SU2),
      totalCost (actualOldOrderedCompactBasedPair432 (actualOldPhysicalInsertedField432 U (t • b))
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)))) (fun _=>1/24)
        (fun i=>actualFrameExpGroup (fun c=>Z t (advance e.1 e.2) (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 (actualOldPhysicalInsertedField432 U (t • b))
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)))) (fun _=>1/24) q)
    (hm:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e):
    ∀ᶠ t in nhds (0:ℝ),rawBondOK432 G (actualOldPhysicalInsertedField432 U (t • b)) a e:=by
  let Ut:=fun t:ℝ=>actualOldPhysicalInsertedField432 U (t • b)
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM e
  let M0:=fun t:ℝ=>actualOldNativePhysicalQuaternionAverage432 N (Ut t)
    {D with zL:=Z t e.1,zR:=Z t (advance e.1 e.2)}
  have hUt:Continuous Ut:=actualOldPhysicalInsertedCurveContinuous432 U b
  have hUt0:Ut 0=U:=by simp [Ut,actualOldPhysicalInsertedFieldZero432]
  have hM:ContinuousAt M0 0:=
    actualOldNativePhysicalQuaternionAverageContinuousAt432 N 0 D Ut
      (fun t=>Z t e.1) (fun t=>Z t (advance e.1 e.2))
      hUt.continuousAt hZL hZR
  have hLeft:=actualOldNativeRawSiteOKEventuallyInserted432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U b e.1 hL
  have hRight:=actualOldNativeRawSiteOKEventuallyInserted432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U b (advance e.1 e.2) hR
  have hE:∀ᶠ t in nhds (0:ℝ),rawBondAverage432 G (Ut t) a e=M0 t:=by
    filter_upwards [hminL,hminR,hLeft,hRight] with t hminLt hminRt hLt hRt
    exact actualOldNativeRawPhysicalMeanWithEndpointsZ432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (Ut t) a e (Z t) hδF hF hminLt hminRt hm hLt hRt
  have hE0:=hE.self_of_nhds
  have hB0:1-‖M0 0‖<δQ:=by
    rw [←hE0,hUt0]
    exact hBond
  have hnorm:ContinuousAt (fun t=>1-‖M0 t‖) (0:ℝ):=continuousAt_const.sub hM.norm
  have hB:∀ᶠ t in nhds (0:ℝ),1-‖M0 t‖<δQ:=
    hnorm.eventually_lt continuousAt_const hB0
  filter_upwards [hE,hB] with t hEt hBt
  unfold rawBondOK432
  rw [hEt]
  exact hBt
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBondOKEventuallyInsertedEndpoints432
