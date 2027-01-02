import ActualOldOrdinarySupportRecordCore432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
set_option maxHeartbeats 200000
variable {n m:ℕ}[NeZero n][NeZero m]{Owner Other:Type}
def actualOldNativeOwnerOutputInsert432(hull:Owner→Finset (NativeSite m))(d:ActualOrdinaryDecoratedRead n m)(k:Owner⊕Other):ActualOrdinaryDecoratedRead n m:=
  Sum.elim (fun o=>{d with outputSupport:=d.outputSupport∪hull o}) (fun _=>d) k
theorem actualOldNativeOwnerOutputInsertLeft432(L:ℕ)(hull:Owner→Finset (NativeSite m))(d:ActualOrdinaryDecoratedRead n m)(o:Owner):
    ordinaryOutputCompleteSupport L (actualOldNativeOwnerOutputInsert432 (Other:=Other) hull d (.inl o))=
      ordinaryOutputCompleteSupport L d∪hull o:=by
  unfold ordinaryOutputCompleteSupport
  change ((ordinaryFineCompleteSupport d).image (nativeCenteredParent (m:=m) L) ∪ (d.outputSupport∪hull o))=_
  rw [Finset.union_assoc]
theorem actualOldNativeOwnerOutputInsertRight432(L:ℕ)(hull:Owner→Finset (NativeSite m))(d:ActualOrdinaryDecoratedRead n m)(o:Other):
    ordinaryOutputCompleteSupport L (actualOldNativeOwnerOutputInsert432 hull d (.inr o))=ordinaryOutputCompleteSupport L d:=rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerOutputInsertLeft432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerOutputInsertRight432
