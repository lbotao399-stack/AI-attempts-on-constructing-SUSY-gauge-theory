import ActualOccupiedHeldPhysicalRepairPair432
import OriginalActualRepairedRouteReadSupport851

/-! Old one-grid true corrected column X read callback:
raw edge and both actual auxiliary tree endpoint routes,
plus coarse selected reference owner closure only on the
literal centered crossing. Separate P1=Vstar reads actual
fine generated reference closure. Same fixed instruction
record and all negative candidate tests. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
  XuGap.ActualRepairReferenceGenerated851 XuGap.ActualRepairScheduleLocalReads851
  XuGap.ActualRepairedRouteReadSupport851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairClippedField851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldScheduledReference432 {Cell:Type}
    (U:Config n)(f:Site n→SU2)(C:CellComplex (n:=n)(Cell:=Cell))
    (a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ):Config n:=
  actualOccupiedReferenceField U f C a
    (scheduleFrames C (gaugeFrame f U) a R rank net K)

/-- Same selected ξ geometry and ordered net, possibly different
raw fields/frames, exact closure agreement. All earlier failed
candidate tests are included by the genuine schedule locality. -/
theorem actualOldScheduledReferenceLocal432 {Cell:Type}
    (U V:Config n)(f g:Site n→SU2)(C:CellComplex (n:=n)(Cell:=Cell))
    (a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ)(e:Link n)
    (h:ClosureAgree C U V (C.owns e))
    (hf:∀x∈frameReads (C.closure (C.owns e)),f x=g x):
    actualOldScheduledReference432 U f C a R rank net K e=
      actualOldScheduledReference432 V g C a R rank net K e:=by
  have hframe:ClosureAgree C (gaugeFrame f U) (gaugeFrame g V) (C.owns e):=by
    intro l hl
    unfold gaugeFrame
    rw [h l hl,hf _ (frameReadStart _ l hl),hf _ (frameReadEnd _ l hl)]
  have href:=generatedReferenceLocalAt C (gaugeFrame f U) (gaugeFrame g V)
    a R rank net K e hframe
  unfold actualOldScheduledReference432 actualOccupiedReferenceField
  change (f e.1)⁻¹*generatedReference C (gaugeFrame f U) a R rank net K e*
      ((f (advance e.1 e.2))⁻¹)⁻¹=
    (g e.1)⁻¹*generatedReference C (gaugeFrame g V) a R rank net K e*
      ((g (advance e.1 e.2))⁻¹)⁻¹
  rw [href,hf _ (frameReadStart _ e (C.ownedMem e)),hf _ (frameReadEnd _ e (C.ownedMem e))]

def actualOldColumnRawReads432(F:ActualAuxiliaryForestPaths n)(e:Link n):Finset (Link n):=
  insert e ((actualRouteReads (F.root e.1) (F.route e.1)).toFinset ∪
    (actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2))).toFinset)

def actualOldColumnCoarseReads432 {Cell:Type}(L:ℕ)
    (C:CellComplex (n:=m)(Cell:=Cell))(e:Link n):Finset (Link m):=
  if crosses L e.1 e.2 then C.closure (C.owns (physicalParent L e.1,e.2)) else ∅

theorem actualOldColumnLocal432 {Cell:Type}
    (L:ℕ)(V V':Config n)(U U':Config m)(f g:Site m→SU2)
    (C:CellComplex (n:=m)(Cell:=Cell))(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site m→SU2))(K:ℕ)
    (F:ActualAuxiliaryForestPaths n)(d0:ℝ)(χ:ℝ→ℝ)(e:Link n)
    (hV:∀l∈actualOldColumnRawReads432 F e,V l=V' l)
    (hU:∀l∈actualOldColumnCoarseReads432 L C e,U l=U' l)
    (hf:∀x∈frameReads (actualOldColumnCoarseReads432 L C e),f x=g x):
    repairedFine L (actualOldScheduledReference432 U f C a R rank net K) V
        (actualAuxiliaryUndoFrame V F) d0 χ e=
      repairedFine L (actualOldScheduledReference432 U' g C a R rank net K) V'
        (actualAuxiliaryUndoFrame V' F) d0 χ e:=by
  classical
  have hraw:V e=V' e:=hV e (by simp [actualOldColumnRawReads432])
  have hstart:actualAuxiliaryUndoFrame V F e.1=actualAuxiliaryUndoFrame V' F e.1:=by
    unfold actualAuxiliaryUndoFrame
    rw [actualTransportReads V V' _ _ (fun l hl=>hV l
      (by unfold actualOldColumnRawReads432; exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (List.mem_toFinset.mpr hl))))]
  have hend:actualAuxiliaryUndoFrame V F (advance e.1 e.2)=
      actualAuxiliaryUndoFrame V' F (advance e.1 e.2):=by
    unfold actualAuxiliaryUndoFrame
    rw [actualTransportReads V V' _ _ (fun l hl=>hV l
      (by unfold actualOldColumnRawReads432; exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (List.mem_toFinset.mpr hl))))]
  have hrep:(centeredReplica L (actualOldScheduledReference432 U f C a R rank net K):Config n) e=
      (centeredReplica L (actualOldScheduledReference432 U' g C a R rank net K):Config n) e:=by
    unfold centeredReplica
    by_cases hc:crosses L e.1 e.2
    · rw [if_pos hc,if_pos hc]
      apply actualOldScheduledReferenceLocal432
      · intro l hl
        exact hU l (by simpa [actualOldColumnCoarseReads432,hc] using hl)
      · intro x hx
        exact hf x (by simpa [actualOldColumnCoarseReads432,hc] using hx)
    · rw [if_neg hc,if_neg hc]
  unfold repairedFine gaugeFrame clippedField
  rw [hraw,hstart,hend,hrep]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldScheduledReferenceLocal432
#print axioms Step17Source.Occupied.Marked.actualOldColumnLocal432
