import ActualOldOrdinaryOriginalRepairReference432
import ActualOldOrdinaryOriginalCompatibleRepairLocal432
/-! Actual held reference and raw column clipping coincide on a
literal good read with both original auxiliary tree routes passing
under same actual Repair1 owner tests (same Haar frame). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairReferenceCell851
set_option maxHeartbeats 1500000
variable {N M:ℕ}[NeZero N][NeZero M]{Cell:Type}

theorem actualOldOrdinaryOriginalCompatibleRepairPassing432(L:ℕ)(Ustar:Config M)(V:Config N)
    (C:CellComplex (n := N) (Cell := Cell))(a:ℝ)(fits : Cell → Site N → SU2)(frame:Site N→SU2)
    (F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)(d0:ℝ)(χ:ℝ→ℝ)(l:Link N)
    (hLink:passes C (gaugeFrame frame V) (C.owns l) a)
    (hTail:∀e∈actualRouteReads (F.root l.1) (F.route l.1),passes C (gaugeFrame frame V) (C.owns e) a)
    (hHead:∀e∈actualRouteReads (F.root (advance l.1 l.2)) (F.route (advance l.1 l.2)),passes C (gaugeFrame frame V) (C.owns e) a):
    let Vstar:=actualOldOrdinaryOriginalReferenceUndo432 C V a fits frame
    repairedFine L Ustar V (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F) d0 χ l=
    repairedFine L Ustar Vstar (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 Vstar F) d0 χ l:=by
  have h(e:Link N)(he:passes C (gaugeFrame frame V) (C.owns e) a):V e=actualOldOrdinaryOriginalReferenceUndo432 C V a fits frame e:=
    (actualOldOrdinaryOriginalReferenceUndoPassing432 C V a fits frame (C.owns e) he e (C.ownedMem e)).symm
  exact actualOldOrdinaryOriginalCompatibleRepairLocal432 L Ustar V _ F d0 χ l (h l hLink)
    (fun e he=>h e (hTail e he)) (fun e he=>h e (hHead e he))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompatibleRepairPassing432
