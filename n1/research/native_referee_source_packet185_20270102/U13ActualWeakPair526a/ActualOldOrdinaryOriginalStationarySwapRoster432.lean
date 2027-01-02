import ActualOldOrdinaryOriginalPureSwapChain432
import ActualFirstNativeLinearPathEditGap432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeAdditiveAxialCurl851
variable {N:ℕ}[NeZero N]
set_option maxHeartbeats 500000

structure ActualOldOrdinaryStationarySwapHit432 where
  stem:List Step
  s:Step
  t:Step

def actualOldOrdinaryStationarySwapHitValue432 (A:Cochain N)(x:Site N)(h:ActualOldOrdinaryStationarySwapHit432):ℝ:=
  actualLinearSignedSquare432 A (endSigned x h.stem) h.s h.t

def actualOldOrdinaryStationaryEditHits432 {p q:List Step}:Edit p q→List ActualOldOrdinaryStationarySwapHit432
  | .swap a _ s t=>[⟨a,s,t⟩]
  | .cancel _ _ _=>[]
  | .insert _ _ _=>[]
def actualOldOrdinaryStationaryChainHits432 {p q:List Step}:Chain p q→List ActualOldOrdinaryStationarySwapHit432
  | .nil _=>[]
  | .cons e t=>actualOldOrdinaryStationaryEditHits432 e++actualOldOrdinaryStationaryChainHits432 t

theorem actualOldOrdinaryStationaryEditHitsEval432(A:Cochain N)(x:Site N){p q:List Step}(e:Edit p q):
  sumSigned A x p-sumSigned A x q=((actualOldOrdinaryStationaryEditHits432 e).map (actualOldOrdinaryStationarySwapHitValue432 A x)).sum:=by
  cases e with
  | swap a b s t=>simpa [actualOldOrdinaryStationaryEditHits432,actualOldOrdinaryStationarySwapHitValue432] using actualLinearSwapPath432 A x a b s t
  | cancel a b s=>rw [actualLinearCancelPath432];simp [actualOldOrdinaryStationaryEditHits432]
  | insert a b s=>rw [actualLinearCancelPath432];simp [actualOldOrdinaryStationaryEditHits432]

theorem actualOldOrdinaryStationaryChainHitsEval432(A:Cochain N)(x:Site N){p q:List Step}(t:Chain p q):
  sumSigned A x p-sumSigned A x q=((actualOldOrdinaryStationaryChainHits432 t).map (actualOldOrdinaryStationarySwapHitValue432 A x)).sum:=by
  induction t with
  | nil p=>simp [actualOldOrdinaryStationaryChainHits432]
  | @cons p q r e t ih=>
    simp only [actualOldOrdinaryStationaryChainHits432,List.map_append,List.sum_append,←actualOldOrdinaryStationaryEditHitsEval432 A x e,←ih]
    ring

theorem actualOldOrdinaryStationaryChainHitsCount432 {p q:List Step}(t:Chain p q):
  (actualOldOrdinaryStationaryChainHits432 t).length=chainSwaps t:=by
  induction t with
  | nil p=>rfl
  | cons e t ih=>cases e <;> simp [actualOldOrdinaryStationaryChainHits432,actualOldOrdinaryStationaryEditHits432,chainSwaps,editSwaps,ih,Nat.add_comm]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryEditHitsEval432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryChainHitsEval432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryChainHitsCount432
