import ActualOldNativeOwnerOutputInsert432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
set_option maxHeartbeats 200000
variable {n m:ℕ}[NeZero n][NeZero m]{Seed Rest:Type}
  [DecidableEq Seed][DecidableEq Rest]
def actualOldNativeSelectedBankReadInsert432
    (B : Finset (Seed ⊕ Rest))
    (hull : Seed → Finset (NativeSite m))
    (read0 : {i : Seed ⊕ Rest // i ∈ B} → ActualOrdinaryDecoratedRead n m)
    (i : {i : Seed ⊕ Rest // i ∈ B}):ActualOrdinaryDecoratedRead n m:=
  actualOldNativeOwnerOutputInsert432 (Other:=Rest) hull (read0 i) i.val

theorem actualOldNativeSelectedBankReadInsertLeft432
    (B : Finset (Seed ⊕ Rest))
    (hull : Seed → Finset (NativeSite m))
    (read0 : {i : Seed ⊕ Rest // i ∈ B} → ActualOrdinaryDecoratedRead n m)
    (L : ℕ) (i : {i : Seed ⊕ Rest // i ∈ B})(o:Seed)(hi:i.val=Sum.inl o):
    ordinaryOutputCompleteSupport L (actualOldNativeSelectedBankReadInsert432 B hull read0 i)=
      ordinaryOutputCompleteSupport L (read0 i)∪hull o:=by
  unfold actualOldNativeSelectedBankReadInsert432
  rw [hi]
  exact actualOldNativeOwnerOutputInsertLeft432 (Other:=Rest) L hull (read0 i) o

theorem actualOldNativeSelectedBankReadInsertRight432
    (B : Finset (Seed ⊕ Rest))
    (hull : Seed → Finset (NativeSite m))
    (read0 : {i : Seed ⊕ Rest // i ∈ B} → ActualOrdinaryDecoratedRead n m)
    (L : ℕ) (i : {i : Seed ⊕ Rest // i ∈ B})(j:Rest)(hi:i.val=Sum.inr j):
    ordinaryOutputCompleteSupport L (actualOldNativeSelectedBankReadInsert432 B hull read0 i)=
      ordinaryOutputCompleteSupport L (read0 i):=by
  unfold actualOldNativeSelectedBankReadInsert432
  rw [hi]
  exact actualOldNativeOwnerOutputInsertRight432 L hull (read0 i) j

theorem actualOldNativeSelectedBankReadInsertSubset432
    (B : Finset (Seed ⊕ Rest))
    (hull : Seed → Finset (NativeSite m))
    (read0 : {i : Seed ⊕ Rest // i ∈ B} → ActualOrdinaryDecoratedRead n m)
    (L : ℕ) (i : {i : Seed ⊕ Rest // i ∈ B}):
    ordinaryOutputCompleteSupport L (read0 i)⊆
      ordinaryOutputCompleteSupport L (actualOldNativeSelectedBankReadInsert432 B hull read0 i):=by
  classical
  cases h:i.val with
  | inl o=>
    rw [actualOldNativeSelectedBankReadInsertLeft432 B hull read0 L i o h]
    exact Finset.subset_union_left
  | inr j=>
    rw [actualOldNativeSelectedBankReadInsertRight432 B hull read0 L i j h]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedBankReadInsertLeft432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedBankReadInsertRight432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedBankReadInsertSubset432
