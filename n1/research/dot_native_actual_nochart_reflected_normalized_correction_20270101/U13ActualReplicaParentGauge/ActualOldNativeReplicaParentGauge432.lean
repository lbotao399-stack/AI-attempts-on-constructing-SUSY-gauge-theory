import ActualOldNativeAffineSignedWeakGauge432
/-! True original centered copied replica commutes an arbitrary
coarse cell gauge, with original physical parent on EACH fine
endpoint. Exact same signed channel and negative predecessor are
preserved. No global constant color or flat field assumption. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeReplicaParentGauge432(L:ℕ)(hNM:n=L*m)(V:Config m)(g:Site m→SU2):
    centeredReplica (n:=n) L (actualOldLocalGaugeField432 g V)=
      actualOldLocalGaugeField432 (fun x=>g (physicalParent (m:=m) L x)) (centeredReplica (n:=n) L V):=by
  funext e
  unfold actualOldLocalGaugeField432 centeredReplica
  dsimp only
  rw [physicalParentAdvance L hNM]
  by_cases h:crosses L e.1 e.2
  · simp [h]
  · simp [h]

theorem actualOldNativeSignedReplicaParentGauge432(L:ℕ)(hNM:n=L*m)(V:Config m)(g:Site m→SU2)
    (h:ActualOldNativeAffineChannel432):
    actualOldNativeAffineSignedField432 (centeredReplica (n:=n) L (actualOldLocalGaugeField432 g V)) h=
      actualOldLocalGaugeField432
        (fun x=>g (physicalParent (m:=m) L (actualOldNativeAffineSignedSite432 h x)))
        (actualOldNativeAffineSignedField432 (centeredReplica (n:=n) L V) h):=by
  rw [actualOldNativeReplicaParentGauge432 L hNM V g]
  funext e
  exact (actualOldNativeAffineSignedGaugeField432 h (centeredReplica (n:=n) L V)
    (fun x=>g (physicalParent (m:=m) L x)) e).symm
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeReplicaParentGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedReplicaParentGauge432
