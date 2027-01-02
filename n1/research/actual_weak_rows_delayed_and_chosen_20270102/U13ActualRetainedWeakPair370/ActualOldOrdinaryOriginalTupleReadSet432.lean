import ActualOldOrdinaryOriginalTuplePath432
/-! Exact original registered tuple read roster E converts to the
function-ZMod old end path guard. Membership iff, not an enlargement.
The original weak relative chord on tuple E therefore populates
the same old actual guard with no second weak callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {N:ℕ}[NeZero N]

def actualOldOrdinaryOriginalFunctionStored432(e:Link N):((Fin 4→ZMod N)×Fin 4):=
  (toNativeSite e.1,e.2)

def actualOldOrdinaryOriginalFunctionReadSet432(E:Finset (Link N)):Finset ((Fin 4→ZMod N)×Fin 4):=
  E.image actualOldOrdinaryOriginalFunctionStored432

theorem actualOldOrdinaryOriginalFunctionTupleFrom432(e:Link N):
    actualOldOrdinaryOriginalTupleStored432 (actualOldOrdinaryOriginalFunctionStored432 e)=e:=by
  rcases e with ⟨x,i⟩
  simp [actualOldOrdinaryOriginalFunctionStored432,actualOldOrdinaryOriginalTupleStored432,
    actualOldOrdinaryOriginalTupleFromTo432]

theorem actualOldOrdinaryOriginalTupleFunctionFrom432(e:(Fin 4→ZMod N)×Fin 4):
    actualOldOrdinaryOriginalFunctionStored432 (actualOldOrdinaryOriginalTupleStored432 e)=e:=by
  rcases e with ⟨x,i⟩
  unfold actualOldOrdinaryOriginalFunctionStored432 actualOldOrdinaryOriginalTupleStored432
  apply Prod.ext
  · funext j
    exact fromNativeSiteCoord x j
  · rfl

theorem actualOldOrdinaryOriginalFunctionReadSetMem432(E:Finset (Link N))(e:(Fin 4→ZMod N)×Fin 4):
    e∈actualOldOrdinaryOriginalFunctionReadSet432 E↔actualOldOrdinaryOriginalTupleStored432 e∈E:=by
  unfold actualOldOrdinaryOriginalFunctionReadSet432
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v,hv,he⟩
    rw [←he,actualOldOrdinaryOriginalFunctionTupleFrom432]
    exact hv
  · intro h
    exact ⟨actualOldOrdinaryOriginalTupleStored432 e,h,actualOldOrdinaryOriginalTupleFunctionFrom432 e⟩

theorem actualOldOrdinaryOriginalReadGuardTuple432(E:Finset (Link N))(x:Site N)(p:List Step):
    (∀e∈actualOldOrdinaryOriginalReadList432 N (toNativeSite x) p,
      e∈actualOldOrdinaryOriginalFunctionReadSet432 E)↔
    (∀e∈actualRouteReads x p,e∈E):=by
  rw [←actualOldOrdinaryOriginalTupleReadList432 x p]
  constructor
  · intro h e he
    obtain ⟨v,hv,he⟩:=List.mem_map.mp he
    rw [←he]
    exact (actualOldOrdinaryOriginalFunctionReadSetMem432 E v).mp (h v hv)
  · intro h e he
    apply (actualOldOrdinaryOriginalFunctionReadSetMem432 E e).mpr
    exact h _ (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem actualOldOrdinaryOriginalReadSetRelative432(E:Finset (Link N))(A B:Config N)(δ:ℝ)
    (hE:∀e∈E,actualOldNativeRelativeChord432 (A e) (B e)≤δ):
    ∀e∈actualOldOrdinaryOriginalFunctionReadSet432 E,
      actualOldNativeRelativeChord432 (actualOldOrdinaryOriginalTupleField432 A e)
        (actualOldOrdinaryOriginalTupleField432 B e)≤δ:=by
  intro e he
  exact hE _ ((actualOldOrdinaryOriginalFunctionReadSetMem432 E e).mp he)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFunctionTupleFrom432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTupleFunctionFrom432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFunctionReadSetMem432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalReadGuardTuple432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalReadSetRelative432
