import ActualOldCompleteMergedKPathAssignment432

/-! The actual final K key for each selected initial owner is
provided by the original attached-occurrence grouping. Build
its member set as a fiber of that same finite grouping map,
rather than accepting an arbitrary superset of selected owners.
The original final key list/ordering and actual complete reads
are retained, not reconstructed from numerical coefficients. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable {E S K:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)

/-- This is the original actual final K component map, on
the genuine selected initial owner occurrence subtype. It
is not a choice of unrelated independently drawn K fields. -/
structure ActualOldFinalKOwnerGrouping432 where
  keys:List K
  nodup:keys.Nodup
  ownerKey: {A:D.Owner432 // A∈R.owners}→K
  keyMem: ∀A,ownerKey A∈keys
  reads:K→List (OldPhysicalRead (N:=N)(M:=M))

variable (G:ActualOldFinalKOwnerGrouping432 (K:=K) D R)

def actualOldFinalKMemberFiber432(i:K):Finset D.Owner432:=
  (R.owners.toFinset.attach.filter
    (fun A=>G.ownerKey ⟨A.val,List.mem_toFinset.mp A.property⟩=i)).image Subtype.val

theorem actualOldFinalKMemberFiberMem432(i:K)(A:D.Owner432):
    A∈actualOldFinalKMemberFiber432 D R G i↔
      ∃ha:A∈R.owners,G.ownerKey ⟨A,ha⟩=i:=by
  classical
  unfold actualOldFinalKMemberFiber432
  constructor
  · intro h
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp h
    have hk: G.ownerKey ⟨a.val,List.mem_toFinset.mp a.property⟩=i:=
      (Finset.mem_filter.mp ha).2
    subst A
    exact ⟨List.mem_toFinset.mp a.property,hk⟩
  · rintro ⟨ha,h⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨A,List.mem_toFinset.mpr ha⟩,?_ ,rfl⟩
    exact Finset.mem_filter.mpr ⟨by simp,h⟩

def actualOldFinalKBranchFromGrouping432:
    ActualOldFinalMergedKBranchData432 (K:=K) D R where
  roster:={
    keys:=G.keys
    nodup:=G.nodup
    members:=actualOldFinalKMemberFiber432 D R G
    disjoint:=by
      intro i hi j hj hne
      apply Finset.disjoint_left.mpr
      intro A ha hb
      obtain ⟨hia,hA⟩:=(actualOldFinalKMemberFiberMem432 D R G i A).mp ha
      obtain ⟨hja,hB⟩:=(actualOldFinalKMemberFiberMem432 D R G j A).mp hb
      exact hne (hA.symm.trans hB)}
  covers:=by
    intro A hA
    refine ⟨G.ownerKey ⟨A,hA⟩,G.keyMem ⟨A,hA⟩,?_⟩
    exact (actualOldFinalKMemberFiberMem432 D R G _ _).mpr ⟨hA,rfl⟩
  reads:=G.reads

theorem actualOldFinalKMemberUnionExact432(A:D.Owner432):
    (∃i∈G.keys,A∈actualOldFinalKMemberFiber432 D R G i)↔A∈R.owners:=by
  constructor
  · rintro ⟨i,hi,hA⟩
    exact ((actualOldFinalKMemberFiberMem432 D R G i A).mp hA).choose
  · intro hA
    refine ⟨G.ownerKey ⟨A,hA⟩,G.keyMem ⟨A,hA⟩,?_⟩
    exact (actualOldFinalKMemberFiberMem432 D R G _ _).mpr ⟨hA,rfl⟩

end
end Step17Source.Occupied.Marked
