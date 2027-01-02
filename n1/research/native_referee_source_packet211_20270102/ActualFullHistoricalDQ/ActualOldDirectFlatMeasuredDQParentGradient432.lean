import ActualOldDirectFlatMeasuredDQFull432
import ActualOldNativeRecordParentGradient432
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
noncomputable section
variable (N:ℕ+) {m:ℕ}[NeZero m] {I:Type}[Fintype I][Nonempty I][DecidableEq I] {L J:ℕ}
/-- Same full original measured DQ row on the simultaneous
physical parent gradient. Both root centers come from actual D. -/
theorem actualOldDirectFlatMeasuredDQParentGradient432(hL:0<L)(hn:N.val=L*m)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hzL:D.zL=0)(hzR:D.zR=0)
    (y:Site m)(hrootL:D.rootL=fineCenter L hL hn y)(φ:Site m→ℝ)(c₀ c:Fin 3):
    (∑q:ActualOldDirectCol432 N,actualOldDirectReferenceDQValue432 N (fun _=>1) D c q*
      (if q.2=c₀ then gradient (fun x=>φ (physicalParent (m:=m) L x)) q.1 else 0))=
      if c=c₀ then gradient φ (y,D.axis) else 0:=by
  let A:ActualFrameInput N.val:=fun q=>if q.2=c₀ then gradient (fun x=>φ (physicalParent (m:=m) L x)) q.1 else 0
  change (∑q:ActualOldDirectCol432 N,actualOldDirectReferenceDQValue432 N (fun _=>1) D c q*A q)=_
  rw [actualOldDirectFlatMeasuredDQFull432 N hL D hzL hzR A c]
  dsimp only [A]
  by_cases hc:c=c₀
  · simp only [hc,if_true]
    exact actualFirstRecordRootedBondPhysicalParentGradient432 hL hn D y hrootL φ
  · simp only [hc,if_false]
    exact (actualFirstRecordRootedBondLM432 N D).map_zero
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectFlatMeasuredDQParentGradient432
