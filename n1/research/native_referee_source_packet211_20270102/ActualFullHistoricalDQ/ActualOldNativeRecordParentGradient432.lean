import ActualProtectedRecordRootedLinearCore432
import ActualOldNativeFineCenterStraight432
noncomputable section

namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaPlaquette851
open scoped BigOperators
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {L J:ℕ}
/-- Same actual D record, explicit fine-center registration, no fitted K1. -/
theorem actualFirstRecordRootedBondParentGradient432 {m:ℕ}[NeZero m](hL:0<L)
    (hn:N.val=L*m)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (y:Site m)(hrootL:D.rootL=fineCenter L hL hn y)
    (hrootR:D.rootR=fineCenter L hL hn (advance y D.axis))
    (φ:Site m→ℝ):
    actualFirstRecordRootedBondLinear432 D
      (gradient (fun x=>φ (physicalParent (m:=m) L x)))=gradient φ (y,D.axis):=by
  rw [actualFirstRecordRootedBondGradient432 hL D]
  rw [hrootL,hrootR]
  rw [fineCenterParent,fineCenterParent]
  rfl


/-- The true original D.rootSpacing supplies the right root once
the actual left root is registered; no second geometry premise. -/
theorem actualFirstRecordRootedBondPhysicalParentGradient432 {m:ℕ}[NeZero m](hL:0<L)
    (hn:N.val=L*m)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (y:Site m)(hrootL:D.rootL=fineCenter L hL hn y)(φ:Site m→ℝ):
    actualFirstRecordRootedBondLinear432 D
      (gradient (fun x=>φ (physicalParent (m:=m) L x)))=gradient φ (y,D.axis):=by
  have hr:=D.rootSpacing
  rw [hrootL,actualOldNativeFineCenterStraight432 L hL hn y D.axis] at hr
  exact actualFirstRecordRootedBondParentGradient432 hL hn D y hrootL hr.symm φ
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordRootedBondParentGradient432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordRootedBondPhysicalParentGradient432
