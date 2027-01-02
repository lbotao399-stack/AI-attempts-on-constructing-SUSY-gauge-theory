import ActualOldNativeScheduledAlignedPairCore432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
  XuGap.ActualRepairReferenceGenerated851 XuGap.ActualRepairScheduleLocalReads851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairClippedField851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Full actual repaired endpoint paths, raw frame paths, and the lower
closure of every repaired reference edge read by the aligned clip. -/
def actualOldNativeAlignedRawReads432 {Cell:Type}
    (F:ActualOldNativeAuxiliaryForestPaths432 n)
    (C:XuGap.ActualRepairReferenceCell851.CellComplex (n:=n) (Cell:=Cell))
    (e:Link n):Finset (Link n):=
  actualOldNativeColumnRawReads432 F e ∪
    (actualOldNativeColumnRawReads432 F e).biUnion (fun l=>C.closure (C.owns l))

theorem actualOldNativeAlignedReferenceLocal432 {FineCell CoarseCell:Type}
    (L:ℕ)(V V':Config n)(U U':Config m)(gf:Site n→SU2)(gc:Site m→SU2)
    (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n:=n) (Cell:=FineCell))
    (CC:XuGap.ActualRepairReferenceCell851.CellComplex (n:=m) (Cell:=CoarseCell))
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
    (netF:FineCell→List (Site n→SU2))(netC:CoarseCell→List (Site m→SU2))(KF KC:ℕ)
    (F:ActualOldNativeAuxiliaryForestPaths432 n)(d0:ℝ)(χ:ℝ→ℝ)(e:Link n)
    (hV:∀l∈actualOldNativeAlignedRawReads432 F CF e,V l=V' l)
    (hU:∀l∈actualOldNativeColumnCoarseReads432 L CC e,U l=U' l):
    let Vs:=actualOldNativeScheduledReference432 V gf CF aF RF rankF netF KF
    let Vs':=actualOldNativeScheduledReference432 V' gf CF aF RF rankF netF KF
    let Us:=actualOldNativeScheduledReference432 U gc CC aC RC rankC netC KC
    let Us':=actualOldNativeScheduledReference432 U' gc CC aC RC rankC netC KC
    actualOldNativeAlignedCompatibleFine432 L Us V Vs F d0 χ e=
      actualOldNativeAlignedCompatibleFine432 L Us' V' Vs' F d0 χ e:=by
  classical
  intro Vs Vs' Us Us'
  have hraw:∀l∈actualOldNativeColumnRawReads432 F e,V l=V' l:=fun l hl=>
    hV l (Finset.mem_union_left _ hl)
  have hrepair:∀l∈actualOldNativeColumnRawReads432 F e,Vs l=Vs' l:=by
    intro l hl
    apply actualOldNativeScheduledReferenceLocal432
    intro q hq
    exact hV q (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,hl,hq⟩))
  have hstartMem:∀l∈actualRouteReads (F.root e.1) (F.route e.1),l∈actualOldNativeColumnRawReads432 F e:=by
    intro l hl
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hl))
  have hendMem:∀l∈actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2)),l∈actualOldNativeColumnRawReads432 F e:=by
    intro l hl
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hl))
  have hs:actualOldNativeAuxiliaryUndoFrame432 V F e.1=actualOldNativeAuxiliaryUndoFrame432 V' F e.1:=by
    unfold actualOldNativeAuxiliaryUndoFrame432
    rw [actualTransportReads V V' _ _ (fun l hl=>hraw l (hstartMem l hl))]
  have he:actualOldNativeAuxiliaryUndoFrame432 V F (advance e.1 e.2)=actualOldNativeAuxiliaryUndoFrame432 V' F (advance e.1 e.2):=by
    unfold actualOldNativeAuxiliaryUndoFrame432
    rw [actualTransportReads V V' _ _ (fun l hl=>hraw l (hendMem l hl))]
  have hrs:actualOldNativeAuxiliaryUndoFrame432 Vs F e.1=actualOldNativeAuxiliaryUndoFrame432 Vs' F e.1:=by
    unfold actualOldNativeAuxiliaryUndoFrame432
    rw [actualTransportReads Vs Vs' _ _ (fun l hl=>hrepair l (hstartMem l hl))]
  have hre:actualOldNativeAuxiliaryUndoFrame432 Vs F (advance e.1 e.2)=actualOldNativeAuxiliaryUndoFrame432 Vs' F (advance e.1 e.2):=by
    unfold actualOldNativeAuxiliaryUndoFrame432
    rw [actualTransportReads Vs Vs' _ _ (fun l hl=>hrepair l (hendMem l hl))]
  have hr:Vs e=Vs' e:=hrepair e (by simp [actualOldNativeColumnRawReads432])
  have hrep:(centeredReplica L Us:Config n) e=(centeredReplica L Us':Config n) e:=by
    unfold centeredReplica
    by_cases hc:crosses L e.1 e.2
    · rw [if_pos hc,if_pos hc]
      apply actualOldNativeScheduledReferenceLocal432
      intro l hl
      exact hU l (by simpa [actualOldNativeColumnCoarseReads432,hc] using hl)
    · rw [if_neg hc,if_neg hc]
  unfold actualOldNativeAlignedCompatibleFine432 gaugeFrame clippedField
  simp only [hs,he,hrs,hre,hr,hrep]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAlignedReferenceLocal432
