import ActualProtectedRecordRootedLinearCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {L J:ℕ}
/-- Original complete ordered pair response, so selected preliminary
order does not affect this linear rooted mean. -/
def actualOldNativeRootedFrameAverage432
    (x:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)(r0:I)
    (member:ActualFirstVariableOffsetChoice L J→I)(A:Cochain N.val):ℝ:=
  let W:=actualOrderedFrameTable x lift σ
  ∑d:ActualFirstVariableOffsetChoice L J,(1:ℝ)/(L:ℝ)^(4*J)*
    (frameResponse W.site W.pair W.weight A (member d)-
      frameResponse W.site W.pair W.weight A r0)
theorem actualOldNativeRootedFrameAverageOrder432
    (x:Site N.val)(lift:I→LiftVector)(σ σ':FrameOrder)(r0:I)
    (member:ActualFirstVariableOffsetChoice L J→I)(A:Cochain N.val):
    actualOldNativeRootedFrameAverage432 x lift σ r0 member A=
      actualOldNativeRootedFrameAverage432 x lift σ' r0 member A:=rfl
/-- Original record's literal straight occurrence mean. -/
def actualOldNativeRecordStraight432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:Cochain N.val):ℝ:=
  ∑d:ActualFirstVariableOffsetChoice L J,(1:ℝ)/(L:ℝ)^(4*J)*
    sumSigned A (actualFirstRecordLeftSite432 D (D.member d))
      (List.replicate L (.inl D.axis))
theorem actualOldNativeRecordRootCorrection432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:Cochain N.val):
    actualFirstRecordRootedBondLinear432 D A=actualOldNativeRecordStraight432 D A+
      actualOldNativeRootedFrameAverage432 D.rootL D.lift D.σL D.r0 D.member A-
      actualOldNativeRootedFrameAverage432 D.rootR D.lift D.σR D.r0 D.member A:=by
  unfold actualFirstRecordRootedBondLinear432 rootedBond actualOldNativeRecordStraight432
    actualOldNativeRootedFrameAverage432 actualFirstRecordLeftSite432
  simp only [actualOrderedFrameTable]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootedFrameAverageOrder432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRecordRootCorrection432
