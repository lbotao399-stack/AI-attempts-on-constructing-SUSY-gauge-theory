import ActualOldNativeRootedLinearMapsRebound432
import ActualOldProtectedDQCompleteReadZeroRebound432
import ActualOldDirectDQColorGaugeRebound432
import ActualOldNativeRawRootedSineRecord432
import ActualOldFramePathMatrixGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}[NeZero N.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{step:ActualOrdinaryHistoryStep}
/-- The same literal physical one-hot column is zero after its actual
local color rotation at every other stored link. -/
theorem actualOldNativeAnnularRotatedColumnOutside432(g:Site N.val→SU2)
    (q:ActualOldDirectCol432 N)(f:Link N.val)(hf:f≠q.1)(c:Fin 3):
    actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,c)=0:=by
  unfold actualOldFrameInputGauge432 actualOldRootColorRotate432
  apply Finset.sum_eq_zero
  intro k _
  have hne:(f,k)≠q:=fun h=>hf (congrArg Prod.fst h)
  simp [actualOldDirectFrameInput432,hne]

theorem actualOldNativeAnnularDQFlatSupport432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J)
    (U:Config N.val)(g:Site N.val→SU2)(q:ActualOldDirectCol432 N)(c:Fin 3)
    (E:Finset (Link N.val))(hq:q.1∉E)
    (hComplete:actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis⊆E)
    (hS:∀d:ActualFirstVariableOffsetChoice step.L step.J,∀f∈actualRouteReads
      ((actualOrderedFrameTable D.rootL D.lift D.σL).site (D.member d))
      (List.replicate step.L (.inl D.axis)),f∈E):
    actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
      (actualOldProtectedRecordGauge432 N g D)
      (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) c=
    actualFirstRecordRootedBondLinear432 D (fun f=>actualOldFrameInputGauge432 g
      (actualOldDirectFrameInput432 N q) (f,c)):=by
  have hz:∀f∈E,∀k,actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,k)=0:=
    fun f hf k=>actualOldNativeAnnularRotatedColumnOutside432 g q f
      (fun he=>hq (he ▸ hf)) k
  have hd:=actualOldDirectProtectedCompleteReadZero432 N (actualOldJetGaugeField432 g U)
    (actualOldProtectedRecordGauge432 N g D) (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q))
    (fun f hf k=>hz f (hComplete hf) k)
  have h0:actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
      (actualOldProtectedRecordGauge432 N g D)
      (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) c=0:=by
    unfold actualOldDirectProtectedColor432
    rw [hd,zero_mul]
    simp [colorCoeff,traceReal,Matrix.trace]
  rw [h0]
  have hL:=actualOldRootedRecordCompleteLinearReadEq432 (step:=step) D
    (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,c)) 0
    (fun i j o f hf=>hz f (hComplete (Finset.mem_union_left _
      (Finset.mem_union_left _ (actualAllOrderPairLinkMem D.rootL D.lift i j o f hf)))) c)
    (fun i j o f hf=>hz f (hComplete (Finset.mem_union_left _
      (Finset.mem_union_right _ (actualAllOrderPairLinkMem D.rootR D.lift i j o f hf)))) c)
    (fun d f hf=>hz f (hS d f hf) c)
  rw [hL]
  rw [←actualOldRecordRootedLinearMapApply432,map_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRotatedColumnOutside432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularDQFlatSupport432
