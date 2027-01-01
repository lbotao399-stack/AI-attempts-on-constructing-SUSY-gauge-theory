import ActualOldNativePhysicalInputInsertion432
import ActualOldNativeSignedAffineCoordinates432
/-! Exact external coarse V insertion on original copied field: only
crossing fine links read the actual coarse marked direction; interior
replica links remain identity. Signed copied positive/reversed stored
reads are still the same original physical coarse link (or inverse),
not an independently fitted signed direction. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualReplicaParent851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualFrameCompletedProjector851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def actualOldNativeCenteredReplicaFrameInput432(L:ℕ)(a:ActualFrameInput m):ActualFrameInput n:=
  fun q=>if crosses L q.1.1 q.1.2 then a ((physicalParent L q.1.1,q.1.2),q.2) else 0

theorem actualOldNativeCenteredReplicaInputInsertion432(L:ℕ)(V:Config m)(a:ActualFrameInput m):
    centeredReplica (n:=n) L (actualOldPhysicalInsertedField432 V a)=
      actualOldPhysicalInsertedField432 (centeredReplica (n:=n) L V)
        (actualOldNativeCenteredReplicaFrameInput432 (n:=n) L a):=by
  funext e
  by_cases he:crosses L e.1 e.2
  · simp [centeredReplica,actualOldPhysicalInsertedField432,actualOldNativeCenteredReplicaFrameInput432,he]
  · have hz:actualFrameExpGroup (fun _:Fin 3=>(0:ℝ))=1:=actualOldFrameExpGroupZero432
    simp [centeredReplica,actualOldPhysicalInsertedField432,actualOldNativeCenteredReplicaFrameInput432,he,hz]

theorem actualOldNativeCenteredReplicaInputInsertionSigned432(L:ℕ)(V:Config m)(a:ActualFrameInput m)
    (h:ActualOldNativeAffineChannel432)(e:Link n):
    actualOldNativeAffineSignedField432
      (centeredReplica (n:=n) L (actualOldPhysicalInsertedField432 V a)) h e=
      (if h.2 e.2 then actualOldPhysicalInsertedField432 (centeredReplica (n:=n) L V)
        (actualOldNativeCenteredReplicaFrameInput432 (n:=n) L a)
        (actualOldNativeAffineSignedStored432 h e)
      else (actualOldPhysicalInsertedField432 (centeredReplica (n:=n) L V)
        (actualOldNativeCenteredReplicaFrameInput432 (n:=n) L a)
        (actualOldNativeAffineSignedStored432 h e))⁻¹):=by
  rw [actualOldNativeCenteredReplicaInputInsertion432]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCenteredReplicaInputInsertion432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCenteredReplicaInputInsertionSigned432
