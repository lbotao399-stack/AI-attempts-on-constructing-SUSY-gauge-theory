import ActualOldNativeWeakPhysicalGeometry432
import ActualOldNativeFineCenterStraightCore432
import OriginalActualRepairPathCompatibility851
import OriginalActualNativeAdditiveAxialCurl851

/-! Exact positive stored read roster of the actual coarse square,
including the lower predecessor under reversed directions. True
fine-centre distances of both endpoints use the original L-step
root-to-root path, not a shortest-period rewrite. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaStraight851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeAdditiveAxialCurl851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site

theorem actualOldNativePhysicalPlaquetteStoredReads432 {n:ℕ}[NeZero n]
    (x:RawSite n)(i j:Fin 4):
    actualRouteReads x (physicalPlaquetteRoute i j)=
      [(x,i),(advance x i,j),(advance x j,i),(x,j)]:=by
  have h1:retreat (advance (advance x i) j) i=advance x j:=by
    rw [advance_comm,retreat_advance]
  have h2:retreat (advance x j) j=x:=retreat_advance _ _
  simp [physicalPlaquetteRoute,actualRouteReads,stepStoredLink,stepEnd,h1,h2]

theorem actualOldNativeFineCenterAdvanceRadius432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:RawSite M.val)(i:Fin 4):
    nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM x))
      (toNativeSite (fineCenter step.L step.hL hNM (advance x i)))≤step.L:=by
  rw [←fineCenterStraightEnd step.L step.hL hNM x i]
  unfold straightEnd
  simpa using actualOldNativeWeakEndpointRadius432
    (fineCenter step.L step.hL hNM x) (List.replicate step.L (.inl i))

theorem actualOldNativeFineCenterSelfRadius432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:RawSite M.val):
    nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM x))
      (toNativeSite (fineCenter step.L step.hL hNM x))≤0:=by
  simpa [endSigned] using actualOldNativeWeakEndpointRadius432
    (fineCenter step.L step.hL hNM x) ([]:List Step)

theorem actualOldNativeFineCenterDoubleAdvanceRadius432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:RawSite M.val)(i j:Fin 4):
    nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM x))
      (toNativeSite (fineCenter step.L step.hL hNM (advance (advance x i) j)))≤2*step.L:=by
  have h1:=actualOldNativeFineCenterAdvanceRadius432 step hNM x i
  have h2:=actualOldNativeFineCenterAdvanceRadius432 step hNM (advance x i) j
  exact (actualOldNativeWeakSupTriangle432
    (toNativeSite (fineCenter step.L step.hL hNM x))
    (toNativeSite (fineCenter step.L step.hL hNM (advance x i)))
    (toNativeSite (fineCenter step.L step.hL hNM (advance (advance x i) j)))).trans
    ((add_le_add h1 h2).trans (by omega))

theorem actualOldNativeFineCentersOfPlaquetteEndpoints432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:RawSite M.val)(i j:Fin 4)
    (e:Link M.val)(he:e∈actualRouteReads x (physicalPlaquetteRoute i j))
    (y:RawSite M.val)(hy:y=e.1∨y=advance e.1 e.2):
    nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM x))
      (toNativeSite (fineCenter step.L step.hL hNM y))≤2*step.L:=by
  rw [actualOldNativePhysicalPlaquetteStoredReads432] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h <;> subst e <;> rcases hy with h|h <;> subst y
  · exact (actualOldNativeFineCenterSelfRadius432 step hNM x).trans (Nat.zero_le _)
  · exact (actualOldNativeFineCenterAdvanceRadius432 step hNM x i).trans (by omega)
  · exact (actualOldNativeFineCenterAdvanceRadius432 step hNM x i).trans (by omega)
  · exact actualOldNativeFineCenterDoubleAdvanceRadius432 step hNM x i j
  · exact (actualOldNativeFineCenterAdvanceRadius432 step hNM x j).trans (by omega)
  · exact actualOldNativeFineCenterDoubleAdvanceRadius432 step hNM x j i
  · exact (actualOldNativeFineCenterSelfRadius432 step hNM x).trans (Nat.zero_le _)
  · exact (actualOldNativeFineCenterAdvanceRadius432 step hNM x j).trans (by omega)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPlaquetteStoredReads432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineCentersOfPlaquetteEndpoints432
