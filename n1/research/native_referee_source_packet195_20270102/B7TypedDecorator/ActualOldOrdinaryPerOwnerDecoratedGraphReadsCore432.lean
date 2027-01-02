import ActualOldPhysicalReadTokenCore432
import ActualOldOrdinarySupportRecordCore432

/- Exact original per-owner ordinary physical read decorator; actual full raw/coarse closures remain the original supplied read records. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOrdinaryProjectedComponentWindow851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldPhysicalLinkEndpoints432 {k:ℕ}[NeZero k](S:Finset (Link k)):Finset (Site k):=
  S.biUnion (fun e=>{e.1,advance e.1 e.2})

theorem actualOldPhysicalLinkEndpoint_mem432 {k:ℕ}[NeZero k]
    (S:Finset (Link k))(e:Link k)(he:e∈S):
    e.1∈actualOldPhysicalLinkEndpoints432 S∧advance e.1 e.2∈actualOldPhysicalLinkEndpoints432 S:=by
  exact ⟨Finset.mem_biUnion.mpr ⟨e,he,by simp⟩,
    Finset.mem_biUnion.mpr ⟨e,he,by simp⟩⟩

/-- Structural metadata comes from actual original chosen role
and complete open/send/accept and repair reads. The full raw
link closure and physical coarse closure are exact registered
actual source (including componentwise selected instruction
and both endpoint tree paths). -/
def actualOldOrdinaryDecorateOwnerRead432
    (B:ActualOrdinaryDecoratedRead n m)(r:List (ActualOldPhysicalRead432 n m))
    (raw:Finset (Link n))(coarse:Finset (Link m)):
    ActualOrdinaryDecoratedRead n m:=
  { B with
      slots := B.slots ∪ ActualOldPhysicalRead432.fineSiteSet r
      repairReads := B.repairReads ∪ actualOldPhysicalLinkEndpoints432 raw
      outputSupport := B.outputSupport ∪
        ((ActualOldPhysicalRead432.coarseSiteSet r ∪ actualOldPhysicalLinkEndpoints432 coarse).image toNativeSite) }

theorem actualOldOrdinaryDecorateOwnerFineEndpoint432
    (B:ActualOrdinaryDecoratedRead n m)(r:List (ActualOldPhysicalRead432 n m))
    (raw:Finset (Link n))(coarse:Finset (Link m))(e:Link n)(he:e∈raw):
    e.1∈ordinaryFineCompleteSupport (actualOldOrdinaryDecorateOwnerRead432 B r raw coarse)∧
    advance e.1 e.2∈ordinaryFineCompleteSupport (actualOldOrdinaryDecorateOwnerRead432 B r raw coarse):=by
  obtain ⟨h1,h2⟩:=actualOldPhysicalLinkEndpoint_mem432 raw e he
  exact ⟨by simp [ordinaryFineCompleteSupport,actualOldOrdinaryDecorateOwnerRead432,h1],
    by simp [ordinaryFineCompleteSupport,actualOldOrdinaryDecorateOwnerRead432,h2]⟩

theorem actualOldOrdinaryDecorateOwnerCoarseEndpoint432
    (B:ActualOrdinaryDecoratedRead n m)(r:List (ActualOldPhysicalRead432 n m))
    (raw:Finset (Link n))(coarse:Finset (Link m))(L:ℕ)(e:Link m)(he:e∈coarse):
    toNativeSite e.1∈ordinaryOutputCompleteSupport L
      (actualOldOrdinaryDecorateOwnerRead432 B r raw coarse)∧
    toNativeSite (advance e.1 e.2)∈ordinaryOutputCompleteSupport L
      (actualOldOrdinaryDecorateOwnerRead432 B r raw coarse):=by
  obtain ⟨h1,h2⟩:=actualOldPhysicalLinkEndpoint_mem432 coarse e he
  constructor
  · unfold ordinaryOutputCompleteSupport
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1,Finset.mem_union_right _ h1,rfl⟩))
  · unfold ordinaryOutputCompleteSupport
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨advance e.1 e.2,Finset.mem_union_right _ h2,rfl⟩))

theorem actualOldOrdinaryDecorateOwnerFineSite432
    (B:ActualOrdinaryDecoratedRead n m)(r:List (ActualOldPhysicalRead432 n m))
    (raw:Finset (Link n))(coarse:Finset (Link m))(x:Site n)(hx:(.fineSite x)∈r):
    x∈ordinaryFineCompleteSupport (actualOldOrdinaryDecorateOwnerRead432 B r raw coarse):=by
  have hh:x∈ActualOldPhysicalRead432.fineSiteSet r:=by
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.fineSite x,hx,rfl⟩
  simp [ordinaryFineCompleteSupport,actualOldOrdinaryDecorateOwnerRead432,hh]

theorem actualOldOrdinaryDecorateOwnerCoarseSite432
    (B:ActualOrdinaryDecoratedRead n m)(r:List (ActualOldPhysicalRead432 n m))
    (raw:Finset (Link n))(coarse:Finset (Link m))(L:ℕ)(x:Site m)(hx:(.coarseSite x)∈r):
    toNativeSite x∈ordinaryOutputCompleteSupport L (actualOldOrdinaryDecorateOwnerRead432 B r raw coarse):=by
  have hh:x∈ActualOldPhysicalRead432.coarseSiteSet r:=by
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.coarseSite x,hx,rfl⟩
  unfold ordinaryOutputCompleteSupport
  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_union_left _ hh,rfl⟩))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalLinkEndpoint_mem432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryDecorateOwnerFineEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryDecorateOwnerCoarseEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryDecorateOwnerFineSite432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryDecorateOwnerCoarseSite432
