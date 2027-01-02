import ActualOldOrdinaryOriginalShiftedRepair432
/-! The common actual shifted column chart as a native functional
configuration. Its tuple field is literally the same physical W
used in the outgoing compatible coarse word; actual plaquettes
are translates of the same repaired fine plaquettes. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000
variable {N:ℕ}[NeZero N]
def actualOldOrdinaryOriginalShiftConfig432(b:Fin 4→ZMod N)(U:Config N):Config N:=
  fun e=>U (fromNativeSite (toNativeSite e.1-b),e.2)

theorem actualOldOrdinaryOriginalShiftConfigTuple432(b:Fin 4→ZMod N)(U:Config N):
    actualOldOrdinaryOriginalTupleField432 (actualOldOrdinaryOriginalShiftConfig432 b U)=
      actualOldOrdinaryOriginalShiftField432 N b (actualOldOrdinaryOriginalTupleField432 U):=by
  funext e
  have h:toNativeSite (fromNativeSite e.1)=e.1:=by funext i;exact fromNativeSiteCoord e.1 i
  simp [actualOldOrdinaryOriginalTupleField432,actualOldOrdinaryOriginalTupleStored432,
    actualOldOrdinaryOriginalShiftConfig432,actualOldOrdinaryOriginalShiftField432,h]

theorem actualOldOrdinaryOriginalShiftAdvance432(b:Fin 4→ZMod N)(x:Site N)(i:Fin 4):
    fromNativeSite (toNativeSite (advance x i)-b)=advance (fromNativeSite (toNativeSite x-b)) i:=by
  have h:Function.Injective (fun x:Site N=>toNativeSite x):=by
    intro x y h
    change toNativeSite x=toNativeSite y at h
    rw [←actualOldOrdinaryOriginalTupleFromTo432 x,←actualOldOrdinaryOriginalTupleFromTo432 y,h]
  apply h
  change toNativeSite (fromNativeSite (toNativeSite (advance x i)-b))=
    toNativeSite (advance (fromNativeSite (toNativeSite x-b)) i)
  have hF(v:Fin 4→ZMod N):toNativeSite (fromNativeSite v)=v:=by funext j;exact fromNativeSiteCoord v j
  rw [hF]
  have h1:=actualOldOrdinaryOriginalTupleStep432 x (.inl i)
  have h2:=actualOldOrdinaryOriginalTupleStep432 (fromNativeSite (toNativeSite x-b)) (.inl i)
  simp only [stepEnd] at h1 h2
  rw [←h1,←h2,hF]
  simp only [actualOldOrdinaryOriginalStepEnd432]
  abel

theorem actualOldOrdinaryOriginalShiftPlaquette432(b:Fin 4→ZMod N)(U:Config N)(x:Site N)(i j:Fin 4):
    plaquetteGroup (actualOldOrdinaryOriginalShiftConfig432 b U) x i j=
      plaquetteGroup U (fromNativeSite (toNativeSite x-b)) i j:=by
  unfold plaquetteGroup actualOldOrdinaryOriginalShiftConfig432
  rw [actualOldOrdinaryOriginalShiftAdvance432,actualOldOrdinaryOriginalShiftAdvance432]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalShiftConfigTuple432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalShiftAdvance432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalShiftPlaquette432
