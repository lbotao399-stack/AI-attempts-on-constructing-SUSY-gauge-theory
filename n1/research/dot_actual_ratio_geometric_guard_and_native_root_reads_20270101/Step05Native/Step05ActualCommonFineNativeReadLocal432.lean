import OriginalActualCommonTreeGauge851
import OriginalActualNativeGroupedPathPrice851

/-! Numerical read locality of the existing compiled native
commonFine. Its actual first auxiliary-forest adapter is
actualAuxiliaryCommonForest, with identical root and route.
No separate X input or physical law. -/
noncomputable section
namespace XuGap.ActualCommonTreeGauge851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeGroupedPathPrice851 ActualRepairedGaugeFrame851
  ActualRepairClippedField851 ActualReplicaPlaquette851 ActualReplicaParent851
variable {n m:ℕ}[NeZero n][NeZero m]

def commonFineUndoReads432(F:CommonForest n)(e:Link n):List (Link n):=
  actualRouteReads (F.root e.1) (F.route e.1)++
  actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2))

def commonFineClippedReads432(F:CommonForest n)(e:Link n):List (Link n):=
  e::commonFineUndoReads432 F e

def commonFineCoarseRead432(L:ℕ)(e:Link n):Option (Link m):=
  if crosses L e.1 e.2 then some (physicalParent L e.1,e.2) else none

theorem commonFineReadLocal432(L:ℕ)(F:CommonForest n)
    (V V' Vs Vs':Config n)(Us Us':Config m)(d0:ℝ)(χ:ℝ→ℝ)(e:Link n)
    (hV:∀l∈commonFineUndoReads432 F e,V l=V' l)
    (hVs:∀l∈commonFineClippedReads432 F e,Vs l=Vs' l)
    (hUs:∀l,(commonFineCoarseRead432 (m:=m) L e)=some l→Us l=Us' l):
    commonFine L Us V Vs F d0 χ e=commonFine L Us' V' Vs' F d0 χ e:=by
  rw [commonFine_exact,commonFine_exact]
  have hVx:undoTree V F e.1=undoTree V' F e.1:=by
    unfold undoTree
    rw [actualTransportReads V V' _ _ (fun l hl=>hV l
      (by simp [commonFineUndoReads432,hl]))]
  have hVy:undoTree V F (advance e.1 e.2)=undoTree V' F (advance e.1 e.2):=by
    unfold undoTree
    rw [actualTransportReads V V' _ _ (fun l hl=>hV l
      (by simp [commonFineUndoReads432,hl]))]
  have hVsx:undoTree Vs F e.1=undoTree Vs' F e.1:=by
    unfold undoTree
    rw [actualTransportReads Vs Vs' _ _ (fun l hl=>hVs l
      (by simp [commonFineClippedReads432,commonFineUndoReads432,hl]))]
  have hVsy:undoTree Vs F (advance e.1 e.2)=undoTree Vs' F (advance e.1 e.2):=by
    unfold undoTree
    rw [actualTransportReads Vs Vs' _ _ (fun l hl=>hVs l
      (by simp [commonFineClippedReads432,commonFineUndoReads432,hl]))]
  have he:Vs e=Vs' e:=hVs _ (by simp [commonFineClippedReads432])
  have hrep:(centeredReplica L Us:Config n) e=centeredReplica L Us' e:=by
    unfold centeredReplica
    by_cases hc:crosses L e.1 e.2
    · rw [if_pos hc,if_pos hc]
      exact hUs _ (by simp [commonFineCoarseRead432,hc])
    · rw [if_neg hc,if_neg hc]
  unfold gaugeFrame clippedField
  dsimp only
  rw [hVx,hVy,hVsx,hVsy,he,hrep]

end XuGap.ActualCommonTreeGauge851
#print axioms XuGap.ActualCommonTreeGauge851.commonFineReadLocal432

