import ActualOldPhysicalReadClosureCore432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeGroupedPathPrice851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n) (Cell:=FineCell))
variable (CC:CellComplex (n:=m) (Cell:=CoarseCell))(L:ℕ)
variable (rs:List (ActualOldPhysicalRead432 n m))(guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))
theorem actualOldNativeRawTokenFullMem432(e:Link n)(h:(.raw e:ActualOldPhysicalRead432 n m)∈rs):
    e∈ActualOldPhysicalRead432.fullRawSet rs F CF guardRaw:=by
  have hr:e∈ActualOldPhysicalRead432.rawSet rs:=by
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.raw e,h,rfl⟩
  unfold ActualOldPhysicalRead432.fullRawSet actualOldCompleteRawReadUnion432
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hr))

theorem actualOldNativeIncomingTokenFullClosure432(e:Link n)(h:(.incoming e:ActualOldPhysicalRead432 n m)∈rs):
    CF.closure (CF.owns e)⊆ActualOldPhysicalRead432.fullRawSet rs F CF guardRaw:=by
  have hr:e∈ActualOldPhysicalRead432.incomingSet rs:=by
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.incoming e,h,rfl⟩
  intro l hl
  unfold ActualOldPhysicalRead432.fullRawSet actualOldCompleteRawReadUnion432
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,hr,hl⟩)

theorem actualOldNativeColumnTokenFullRaw432(e:Link n)(h:(.column e:ActualOldPhysicalRead432 n m)∈rs):
    actualOldColumnRawReads432 F e⊆ActualOldPhysicalRead432.fullRawSet rs F CF guardRaw:=by
  have hr:e∈ActualOldPhysicalRead432.columnSet rs:=by
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.column e,h,rfl⟩
  intro l hl
  unfold ActualOldPhysicalRead432.fullRawSet actualOldCompleteRawReadUnion432
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,hr,hl⟩))

theorem actualOldNativeCoarseTokenFullClosure432(e:Link m)(h:(.coarse e:ActualOldPhysicalRead432 n m)∈rs):
    CC.closure (CC.owns e)⊆ActualOldPhysicalRead432.fullCoarseSet rs L CC guardCoarse:=by
  have hr:e∈ActualOldPhysicalRead432.coarseSet rs:=by
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.coarse e,h,rfl⟩
  intro l hl
  unfold ActualOldPhysicalRead432.fullCoarseSet
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,hr,hl⟩))

theorem actualOldNativeColumnTokenFullCoarse432(e:Link n)(h:(.column e:ActualOldPhysicalRead432 n m)∈rs):
    actualOldColumnCoarseReads432 L CC e⊆ActualOldPhysicalRead432.fullCoarseSet rs L CC guardCoarse:=by
  have hr:e∈ActualOldPhysicalRead432.columnSet rs:=by
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.column e,h,rfl⟩
  intro l hl
  unfold ActualOldPhysicalRead432.fullCoarseSet
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,hr,hl⟩)

def actualOldNativeAlignedFineReadTokens432(e:Link n):List (ActualOldPhysicalRead432 n m):=
  .column e :: .incoming e ::
    ((actualRouteReads (F.root e.1) (F.route e.1)).map .incoming ++
      (actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2))).map .incoming)

theorem actualOldNativeAlignedFineTokenColumn432(e:Link n):
    (.column e:ActualOldPhysicalRead432 n m)∈actualOldNativeAlignedFineReadTokens432 (m:=m) F e:=by
  simp [actualOldNativeAlignedFineReadTokens432]

theorem actualOldNativeAlignedFineTokenIncoming432(e l:Link n)(hl:l∈actualOldColumnRawReads432 F e):
    (.incoming l:ActualOldPhysicalRead432 n m)∈actualOldNativeAlignedFineReadTokens432 (m:=m) F e:=by
  unfold actualOldColumnRawReads432 at hl
  rcases Finset.mem_insert.mp hl with h|h
  · subst l
    simp [actualOldNativeAlignedFineReadTokens432]
  · rcases Finset.mem_union.mp h with h|h
    · have h':l∈actualRouteReads (F.root e.1) (F.route e.1):=List.mem_toFinset.mp h
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨l,h',rfl⟩))))
    · have h':l∈actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2)):=List.mem_toFinset.mp h
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨l,h',rfl⟩))))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawTokenFullMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeIncomingTokenFullClosure432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColumnTokenFullRaw432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseTokenFullClosure432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColumnTokenFullCoarse432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAlignedFineTokenColumn432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAlignedFineTokenIncoming432
