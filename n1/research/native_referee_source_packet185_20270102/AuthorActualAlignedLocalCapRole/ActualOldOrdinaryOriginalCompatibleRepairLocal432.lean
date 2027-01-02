import OriginalActualRepairCompatiblePairRebound851
import OriginalActualNativeGroupedPathPrice851
/-! Literal two different auxiliary tree undo frames in old
ActualOccupiedHeldPhysicalRepairPair432. On a genuinely unchanged
reference link and both actual endpoint forest routes, the raw and
reference clipping fields coincide; no global equality inferred. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeSignedPathStokes948
set_option maxHeartbeats 1500000
variable {N M:ℕ}[NeZero N][NeZero M]
structure ActualOldOrdinaryOriginalAuxiliaryForest432(N:ℕ)[NeZero N] where
  root:Site N→Site N
  route:Site N→List Step
  endpoint:∀x,endSigned (root x) (route x)=x
  rootPath : ∀ x, root x = x → route x = []
  bound:ℕ
  length_bound:∀x,(route x).length≤bound

def actualOldOrdinaryOriginalAuxiliaryUndoFrame432(V:Config N)(F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)(x:Site N):SU2:=
  (signedTransport V (F.root x) (F.route x))⁻¹

theorem actualOldOrdinaryOriginalAuxiliaryUndoFrameRoot432(V:Config N)(F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)
    (x:Site N)(hx:F.root x=x):actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F x=1:=by
  simp [actualOldOrdinaryOriginalAuxiliaryUndoFrame432,F.rootPath x hx,signedTransport]

theorem actualOldOrdinaryOriginalAuxiliaryUndoFrameSame432(V Vstar:Config N)(F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)
    (x:Site N)(h:∀l∈actualRouteReads (F.root x) (F.route x),V l=Vstar l):
    actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F x=actualOldOrdinaryOriginalAuxiliaryUndoFrame432 Vstar F x:=by
  unfold actualOldOrdinaryOriginalAuxiliaryUndoFrame432
  rw [actualTransportReads V Vstar _ _ h]

theorem actualOldOrdinaryOriginalCompatibleRepairLocal432(L:ℕ)(Ustar:Config M)(V Vstar:Config N)
    (F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)(d0:ℝ)(χ:ℝ→ℝ)(l:Link N)
    (hLink:V l=Vstar l)
    (hTail:∀e∈actualRouteReads (F.root l.1) (F.route l.1),V e=Vstar e)
    (hHead:∀e∈actualRouteReads (F.root (advance l.1 l.2)) (F.route (advance l.1 l.2)),V e=Vstar e):
    repairedFine L Ustar V (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F) d0 χ l=
    repairedFine L Ustar Vstar (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 Vstar F) d0 χ l:=by
  have ht:=actualOldOrdinaryOriginalAuxiliaryUndoFrameSame432 V Vstar F l.1 hTail
  have hh:=actualOldOrdinaryOriginalAuxiliaryUndoFrameSame432 V Vstar F (advance l.1 l.2) hHead
  unfold repairedFine XuGap.ActualRepairClippedField851.clippedField gaugeFrame
  dsimp only []
  rw [ht,hh,hLink]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAuxiliaryUndoFrameRoot432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAuxiliaryUndoFrameSame432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompatibleRepairLocal432
