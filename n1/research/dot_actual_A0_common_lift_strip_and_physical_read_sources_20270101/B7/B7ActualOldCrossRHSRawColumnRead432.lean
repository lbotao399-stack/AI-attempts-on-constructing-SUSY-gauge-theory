import B7ActualOldCrossRHSRepairRecordPhysicalRead432
import ActualOccupiedHeldPhysicalRepairPair432
import B7ActualOldRHSXiPhysicalReadAttachment432

/-! Exact direct old compatible raw column across two distinct
global outer samples. Only the actual queried rooted tree
routes, raw stored edge and TRUE crossing coarse reference
are needed; independent fine P1 reference is separate.
No same global forest or repaired raw-column substitution.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairClippedField851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable (U V:Config n)(F F':ActualAuxiliaryForestPaths n)

theorem actualOldCrossAuxiliaryFrameReadEq432(x:Site n)
    (hr:F.root x=F'.root x)(hp:F.route x=F'.route x)
    (h:∀e∈actualRouteReads (F.root x) (F.route x),U e=V e):
    actualAuxiliaryUndoFrame U F x=actualAuxiliaryUndoFrame V F' x:=by
  unfold actualAuxiliaryUndoFrame
  rw [←hr,←hp]
  congr 1
  exact actualTransportReads _ _ _ _ h

variable (L:ℕ)(Us Us':Config m)(d0:ℝ)(χ:ℝ→ℝ)

theorem actualOldCrossReplicaReferenceLinkEq432(e:Link n)
    (h:crosses L e.1 e.2→Us (physicalParent L e.1,e.2)=Us' (physicalParent L e.1,e.2)):
    centeredReplica L Us e=centeredReplica L Us' e:=by
  unfold centeredReplica
  split
  · exact h ‹_›
  · rfl

/-- This is the actual original X=Vcolumn raw clipping
numerical path read. Replacing U here by true independently
repaired Vstar yields the other compatible W/Vf read,
not an assertion that raw and repaired references coincide. -/
theorem actualOldCrossRawColumnReadEq432(e:Link n)
    (he:U e=V e)
    (hroot:∀x∈({e.1,advance e.1 e.2}:Finset (Site n)),F.root x=F'.root x)
    (hroute:∀x∈({e.1,advance e.1 e.2}:Finset (Site n)),F.route x=F'.route x)
    (hraw:∀x∈({e.1,advance e.1 e.2}:Finset (Site n)),
      ∀l∈actualRouteReads (F.root x) (F.route x),U l=V l)
    (hcoarse:crosses L e.1 e.2→Us (physicalParent L e.1,e.2)=Us' (physicalParent L e.1,e.2)):
    repairedFine L Us U (actualAuxiliaryUndoFrame U F) d0 χ e=
      repairedFine L Us' V (actualAuxiliaryUndoFrame V F') d0 χ e:=by
  have h1:=actualOldCrossAuxiliaryFrameReadEq432 U V F F' e.1
    (hroot _ (by simp)) (hroute _ (by simp)) (hraw _ (by simp))
  have h2:=actualOldCrossAuxiliaryFrameReadEq432 U V F F' (advance e.1 e.2)
    (hroot _ (by simp)) (hroute _ (by simp)) (hraw _ (by simp))
  have hc:=actualOldCrossReplicaReferenceLinkEq432 L Us Us' e hcoarse
  unfold repairedFine gaugeFrame clippedField
  rw [h1,h2,he,hc]

end
end Step17Source.Occupied.Marked
