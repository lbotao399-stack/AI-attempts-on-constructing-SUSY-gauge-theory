import ActualOldNativePhysicalUsedRoleCore432
import ActualOldNativeAlignedReferenceLocal432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Distinct aligned P0 physical read role. The original six roles and
their full physical dependencies are preserved, not relabelled. -/
abbrev ActualOldCorrectedPhysicalRead432 (n m:ℕ)[NeZero n][NeZero m]:Type:=
  ActualOldPhysicalRead432 n m ⊕ Link n

def actualOldNativeCorrectedOldRoles432 (r:List (ActualOldCorrectedPhysicalRead432 n m)):
    List (ActualOldPhysicalRead432 n m):=
  r.filterMap fun x=>match x with | .inl a=>some a | .inr _=>none

def actualOldNativeCorrectedAlignedReads432 (r:List (ActualOldCorrectedPhysicalRead432 n m)):
    Finset (Link n):=
  (r.filterMap fun x=>match x with | .inl _=>none | .inr e=>some e).toFinset

def actualOldNativeCorrectedRawRoleSet432 {FineCell:Type}
    (r:List (ActualOldCorrectedPhysicalRead432 n m))(F:ActualOldNativeAuxiliaryForestPaths432 n)
    (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n:=n) (Cell:=FineCell))
    (guardRaw:Finset (Link n)):Finset (Link n):=
  actualOldNativeFullRawRoleSet432 (actualOldNativeCorrectedOldRoles432 r) F CF guardRaw ∪
    (actualOldNativeCorrectedAlignedReads432 r).biUnion (actualOldNativeAlignedRawReads432 F CF)

def actualOldNativeCorrectedCoarseRoleSet432 {CoarseCell:Type}
    (r:List (ActualOldCorrectedPhysicalRead432 n m))(L:ℕ)
    (CC:XuGap.ActualRepairReferenceCell851.CellComplex (n:=m) (Cell:=CoarseCell))
    (guardCoarse:Finset (Link m)):Finset (Link m):=
  actualOldNativeFullCoarseRoleSet432 (actualOldNativeCorrectedOldRoles432 r) L CC guardCoarse ∪
    (actualOldNativeCorrectedAlignedReads432 r).biUnion (actualOldNativeColumnCoarseReads432 L CC)

theorem actualOldNativeCorrectedAlignedMem432 (r:List (ActualOldCorrectedPhysicalRead432 n m))
    (e:Link n)(he:Sum.inr e∈r):e∈actualOldNativeCorrectedAlignedReads432 r:=by
  classical
  unfold actualOldNativeCorrectedAlignedReads432
  apply List.mem_toFinset.mpr
  exact List.mem_filterMap.mpr ⟨Sum.inr e,he,rfl⟩

theorem actualOldNativeCorrectedOldMem432 (r:List (ActualOldCorrectedPhysicalRead432 n m))
    (e:ActualOldPhysicalRead432 n m)(he:Sum.inl e∈r):e∈actualOldNativeCorrectedOldRoles432 r:=by
  unfold actualOldNativeCorrectedOldRoles432
  exact List.mem_filterMap.mpr ⟨Sum.inl e,he,rfl⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectedAlignedMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectedOldMem432
