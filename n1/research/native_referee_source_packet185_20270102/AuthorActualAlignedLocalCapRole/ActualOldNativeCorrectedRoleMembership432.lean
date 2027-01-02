import ActualOldNativeCorrectedPhysicalRoleSets432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeCorrectedRawMem432 {FineCell:Type}
    (r:List (ActualOldCorrectedPhysicalRead432 n m))(F:ActualOldNativeAuxiliaryForestPaths432 n)
    (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n:=n) (Cell:=FineCell))
    (guards:Finset (Link n))(e:Link n)(he:Sum.inl (.raw e)∈r):
    e∈actualOldNativeCorrectedRawRoleSet432 r F CF guards:=by
  have hm:e∈ActualOldPhysicalRead432.rawSet (actualOldNativeCorrectedOldRoles432 r):=by
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.raw e,actualOldNativeCorrectedOldMem432 r (.raw e) he,rfl⟩
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
theorem actualOldNativeCorrectedColumnMem432 {FineCell:Type}
    (r:List (ActualOldCorrectedPhysicalRead432 n m))(F:ActualOldNativeAuxiliaryForestPaths432 n)
    (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n:=n) (Cell:=FineCell))
    (guards:Finset (Link n))(e:Link n)(he:Sum.inl (.column e)∈r)
    (l:Link n)(hl:l∈actualOldNativeColumnRawReads432 F e):
    l∈actualOldNativeCorrectedRawRoleSet432 r F CF guards:=by
  have hm:e∈ActualOldPhysicalRead432.columnSet (actualOldNativeCorrectedOldRoles432 r):=by
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.column e,actualOldNativeCorrectedOldMem432 r (.column e) he,rfl⟩
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,hm,hl⟩)))
theorem actualOldNativeCorrectedIncomingMem432 {FineCell:Type}
    (r:List (ActualOldCorrectedPhysicalRead432 n m))(F:ActualOldNativeAuxiliaryForestPaths432 n)
    (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n:=n) (Cell:=FineCell))
    (guards:Finset (Link n))(e:Link n)(he:Sum.inl (.incoming e)∈r)
    (l:Link n)(hl:l∈CF.closure (CF.owns e)):
    l∈actualOldNativeCorrectedRawRoleSet432 r F CF guards:=by
  have hm:e∈ActualOldPhysicalRead432.incomingSet (actualOldNativeCorrectedOldRoles432 r):=by
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.incoming e,actualOldNativeCorrectedOldMem432 r (.incoming e) he,rfl⟩
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,hm,hl⟩))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectedRawMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectedColumnMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectedIncomingMem432
