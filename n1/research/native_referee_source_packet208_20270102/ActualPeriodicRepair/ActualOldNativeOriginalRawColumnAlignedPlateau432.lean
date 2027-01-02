import ActualOldNativeOriginalCompactClipPlateau432
import ActualOldNativeScheduledPairBorel432
import OriginalActualNativeGroupedPathPrice851

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualRepairClippedField851 XuGap.ActualRepairCompatiblePair851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
 XuGap.ActualNativeGroupedPathPrice851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

/-- The actual raw S/Vcolumn clip is literally the raw stored link
whenever the original raw auxiliary undo field lies in the true
compact plateau around the actual repaired coarse replica. -/
theorem actualOldNativeRawColumnPlateau432
    (L:ℕ)(W:Config m)(U:Config n)(F:ActualOldNativeAuxiliaryForestPaths432 n)
    (d0:ℝ)(χ:ℝ→ℝ)(hd:0<d0)(hd1:d0<1)(hχ:∀s,s≤1→χ s=1)
    (e:Link n)
    (hclose:chord (gaugeFrame (fun y=>(actualOldNativeAuxiliaryUndoFrame432 U F y)⁻¹) U e*
      (centeredReplica L W e)⁻¹)≤d0):
    repairedFine L W U (actualOldNativeAuxiliaryUndoFrame432 U F) d0 χ e=U e:=by
  let g:=actualOldNativeAuxiliaryUndoFrame432 U F
  have h:=clippedFieldUnchanged (gaugeFrame (fun y=>(g y)⁻¹) U) (centeredReplica L W) d0 hd hd1 χ hχ e hclose
  unfold repairedFine gaugeFrame
  change g e.1*clippedField (gaugeFrame (fun y=>(g y)⁻¹) U)
    (centeredReplica L W) d0 χ e*(g (advance e.1 e.2))⁻¹=U e
  rw [h]
  unfold gaugeFrame
  group

/-- The corrected compatible Vf is exactly the same raw column
at a given read if the actual repaired reference agrees on that
stored read and both actual auxiliary transport paths (equivalently
the computed two endpoint undo factors). No equality on unrelated
repair cells is required. -/
theorem actualOldNativeAlignedFineRawColumnAt432
    (L:ℕ)(W:Config m)(U Vs:Config n)(F:ActualOldNativeAuxiliaryForestPaths432 n)
    (d0:ℝ)(χ:ℝ→ℝ)(e:Link n)
    (he:Vs e=U e)
    (hL:actualOldNativeAuxiliaryUndoFrame432 Vs F e.1=actualOldNativeAuxiliaryUndoFrame432 U F e.1)
    (hR:actualOldNativeAuxiliaryUndoFrame432 Vs F (advance e.1 e.2)=
      actualOldNativeAuxiliaryUndoFrame432 U F (advance e.1 e.2)):
    actualOldNativeAlignedCompatibleFine432 L W U Vs F d0 χ e=
      repairedFine L W U (actualOldNativeAuxiliaryUndoFrame432 U F) d0 χ e:=by
  unfold actualOldNativeAlignedCompatibleFine432 repairedFine gaugeFrame clippedField
  simp only [hL,hR,he]

/-- The two endpoint frame equalities are populated by the literal
complete stored route reads from the actual auxiliary forest. -/
theorem actualOldNativeAlignedFineRawColumnOnReads432
    (L:ℕ)(W:Config m)(U Vs:Config n)(F:ActualOldNativeAuxiliaryForestPaths432 n)
    (d0:ℝ)(χ:ℝ→ℝ)(e:Link n)
    (he:Vs e=U e)
    (hL:∀l∈actualRouteReads (F.root e.1) (F.route e.1),Vs l=U l)
    (hR:∀l∈actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2)),Vs l=U l):
    actualOldNativeAlignedCompatibleFine432 L W U Vs F d0 χ e=
      repairedFine L W U (actualOldNativeAuxiliaryUndoFrame432 U F) d0 χ e:=by
  apply actualOldNativeAlignedFineRawColumnAt432 L W U Vs F d0 χ e he
  · unfold actualOldNativeAuxiliaryUndoFrame432
    rw [actualTransportReads Vs U (F.root e.1) (F.route e.1) hL]
  · unfold actualOldNativeAuxiliaryUndoFrame432
    rw [actualTransportReads Vs U (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2)) hR]

#print axioms actualOldNativeAlignedFineRawColumnOnReads432
#print axioms actualOldNativeRawColumnPlateau432
#print axioms actualOldNativeAlignedFineRawColumnAt432
end
end Step17Source.Occupied.Marked
