import ActualOldPhysicalReadToken432
import ActualOldLaterStructuralComponentMask432

/-! A common declared complete selected-component read support
gives one physical raw/coarse closure for every allowed actual
assignment. Prior reads, current graph/trace, complete Duhamel
and all structural negative tests belong to that declaration.
Do not replace the ordinary used covariance by a precision block. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.Sprint19
open Step17Source.Occupied.HardTwo
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : DecidableEq (ActualOldPhysicalRead432 n m):=Classical.decEq _

private theorem actualOldReadFilterMono432 {A B:Type}[DecidableEq B]
    (f:A→Option B)(r q:List A)(h:∀x∈r,x∈q):
    (r.filterMap f).toFinset⊆(q.filterMap f).toFinset:=by
  intro b hb
  obtain ⟨a,ha,hf⟩:=List.mem_filterMap.mp (List.mem_toFinset.mp hb)
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨a,h a ha,hf⟩)

private theorem actualOldBiUnionLeftMono432 {A B:Type}[DecidableEq A][DecidableEq B]
    (r q:Finset A)(f:A→Finset B)(h:r⊆q):r.biUnion f⊆q.biUnion f:=by
  intro b hb
  obtain ⟨a,ha,hf⟩:=Finset.mem_biUnion.mp hb
  exact Finset.mem_biUnion.mpr ⟨a,h ha,hf⟩

/-- Complete raw closure monotone in the actual read tokens and
separate explicit raw guard/numerical-row reads. Column reads
expand to the original raw edge and both endpoints' tree paths;
incoming reads to the true previous fine repair closure. -/
theorem actualOldPhysicalReadFullRawMono432 {FineCell:Type}
    (r q:List (ActualOldPhysicalRead432 n m))
    (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n)(Cell:=FineCell))
    (g g':Finset (Link n))(h:∀x∈r,x∈q)(hg:g⊆g'):
    ActualOldPhysicalRead432.fullRawSet r F CF g⊆
      ActualOldPhysicalRead432.fullRawSet q F CF g':=by
  unfold ActualOldPhysicalRead432.fullRawSet actualOldCompleteRawReadUnion432
  apply Finset.union_subset_union
  · apply Finset.union_subset_union
    · exact Finset.union_subset_union (actualOldReadFilterMono432 _ r q h) hg
    · exact actualOldBiUnionLeftMono432 _ _ _ (actualOldReadFilterMono432 _ r q h)
  · exact actualOldBiUnionLeftMono432 _ _ _ (actualOldReadFilterMono432 _ r q h)

/-- Genuine raw coarse closure, including each used coarse
scheduled reference and literal raw-X crossing. It is kept
held in the same fine used Gaussian, not separately sampled. -/
theorem actualOldPhysicalReadFullCoarseMono432 {CoarseCell:Type}
    (r q:List (ActualOldPhysicalRead432 n m))
    (L:ℕ)(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (g g':Finset (Link m))(h:∀x∈r,x∈q)(hg:g⊆g'):
    ActualOldPhysicalRead432.fullCoarseSet r L CC g⊆
      ActualOldPhysicalRead432.fullCoarseSet q L CC g':=by
  unfold ActualOldPhysicalRead432.fullCoarseSet
  apply Finset.union_subset_union
  · apply Finset.union_subset_union
    · exact hg
    · exact actualOldBiUnionLeftMono432 _ _ _ (actualOldReadFilterMono432 _ r q h)
  · exact actualOldBiUnionLeftMono432 _ _ _ (actualOldReadFilterMono432 _ r q h)

/-- Use the one legitimate declared common complete selected
read record. All allowed term reads already match this target
by the actual structural component mask; no all-global-d union. -/
def actualOldSelectedDeclaredRaw432 {FineCell:Type}
    (target:Finset (ActualOldPhysicalRead432 n m))
    (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n)(Cell:=FineCell))
    (guardRaw:Finset (Link n)):Finset (Link n):=
  ActualOldPhysicalRead432.fullRawSet target.toList F CF guardRaw

theorem actualOldSelectedDeclaredRaw_contains432 {FineCell:Type}
    (term:List (ActualOldPhysicalRead432 n m))(target:Finset (ActualOldPhysicalRead432 n m))
    (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n)(Cell:=FineCell))
    (guard guardRaw:Finset (Link n))
    (h:∀x∈term,x∈target)(hg:guard⊆guardRaw):
    ActualOldPhysicalRead432.fullRawSet term F CF guard⊆
      actualOldSelectedDeclaredRaw432 target F CF guardRaw:=
  actualOldPhysicalReadFullRawMono432 term target.toList F CF guard guardRaw
    (fun x hx=>Finset.mem_toList.mpr (h x hx)) hg

variable {I:Type}[Fintype I][DecidableEq I]

theorem actualOldComponentCoordinates_mono432
    (w:Windows I (Link n×Fin 3))(S S':Finset (Link n))(Z Z':Finset I)
    (hS:S⊆S')(hZ:Z⊆Z'):
    actualOldComponentCoordinates432 w S Z⊆actualOldComponentCoordinates432 w S' Z':=by
  unfold actualOldComponentCoordinates432
  apply Finset.union_subset_union
  · intro i hi
    exact (actualOldUsedCoordinates_mem432 w S' i).mpr
      (hS ((actualOldUsedCoordinates_mem432 w S i).mp hi))
  · exact hZ

end
end Step17Source.Occupied.Marked
