import ActualOldPhysicalReadTokenCore432
import ActualOldNativeScheduledHeldPairReadSupport432
import ActualOldNativeHeldTreeReadUnified432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
  XuGap.ActualRepairScheduleLocalReads851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeGroupedPathPrice851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Exact full physical numerical links of a chosen complete role list.
Raw hits/guards remain separate, each clipped column includes its two
actual endpoint tree routes and raw edge, and incoming P1 retains the
entire selected repair owner closure. Site reads are not new Gaussian
coordinates. -/
def actualOldNativeFullRawRoleSet432 {FineCell:Type}
    (r:List (ActualOldPhysicalRead432 n m))(F:ActualOldNativeAuxiliaryForestPaths432 n)
    (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n := n) (Cell := FineCell))
    (guardRaw:Finset (Link n)):Finset (Link n):=
  (ActualOldPhysicalRead432.rawSet r∪guardRaw)∪
    ((ActualOldPhysicalRead432.columnSet r).biUnion (actualOldNativeColumnRawReads432 F))∪
    ((ActualOldPhysicalRead432.incomingSet r).biUnion (fun e=>CF.closure (CF.owns e)))

def actualOldNativeFullCoarseRoleSet432 {CoarseCell:Type}
    (r:List (ActualOldPhysicalRead432 n m))(L:ℕ)
    (CC:XuGap.ActualRepairReferenceCell851.CellComplex (n := m) (Cell := CoarseCell))
    (guardCoarse:Finset (Link m)):Finset (Link m):=
  guardCoarse∪((ActualOldPhysicalRead432.coarseSet r).biUnion (fun e=>CC.closure (CC.owns e)))∪
    ((ActualOldPhysicalRead432.columnSet r).biUnion (actualOldNativeColumnCoarseReads432 L CC))

variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
def actualOldNativeUsedRoleCoordinates432(w:Windows I (Link n×Fin 3))(S:Finset (Link n)):Finset I:=
  Finset.univ.filter (fun i=>(w.loc i).1∈S)

theorem actualOldNativeUsedRoleCoordinatesMem432(w:Windows I (Link n×Fin 3))(S:Finset (Link n))(i:I):
    i∈actualOldNativeUsedRoleCoordinates432 w S↔(w.loc i).1∈S:=by
  simp [actualOldNativeUsedRoleCoordinates432]

theorem actualOldNativeHeldRoleUsedAgreement432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(g:ℝ)
    (Ubar UF:Config n)(frozen:Link n→Bool)(S:Finset (Link n))
    (z:actualOldNativeUsedRoleCoordinates432 w S→ℝ)(u v:I→ℝ)(e:Link n)(he:e∈S):
    actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion (actualOldNativeUsedRoleCoordinates432 w S) z u) e=
    actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion (actualOldNativeUsedRoleCoordinates432 w S) z v) e:=by
  classical
  unfold actualHeldNativeField
  split
  · rfl
  · apply congrArg (fun q=>actualFrameExpGroup q * Ubar e)
    funext c
    unfold actualHeldCoordinate
    split
    · rename_i h
      have hi:Classical.choose h∈actualOldNativeUsedRoleCoordinates432 w S:=(actualOldNativeUsedRoleCoordinatesMem432 w S _).mpr (by rw [Classical.choose_spec h];exact he)
      simp [actualHeldCompletion,hi]
    · rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldRoleUsedAgreement432
