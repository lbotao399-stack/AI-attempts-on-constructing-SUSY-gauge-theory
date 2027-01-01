import ActualOldRatioUnitBasisRoster432

/-! The literal basis provenance list is a true enumeration
without repeated list positions. Direct induction on its original
univ.toList.flatMap construction, not dedup of physical labels.
Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Roster"=>actualOldInheritedProvenanceRoster432 (N:=N)

private theorem flatMap_cons_nodup432{X:Type}(L:List X)(T:List(List X))
    (hL:L.Nodup)(hT:T.Nodup):
    (L.flatMap fun x=>T.map (List.cons x)).Nodup:=by
  induction L with
  | nil=>simp
  | cons x xs ih=>
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hT.map (fun a b he=>(List.cons.inj he).2),ih hL.tail,?_⟩
    intro a ha hb
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp ha
    obtain ⟨z,hz,hh⟩:=List.mem_flatMap.mp hb
    obtain ⟨u,hu,he⟩:=List.mem_map.mp hh
    exact hL.notMem ((List.cons.inj he).1 ▸ hz)

theorem actualOldRatioProvenanceRosterNodup432(n:ℕ):(Roster n).Nodup:=by
  classical
  induction n with
  | zero=>simp [actualOldInheritedProvenanceRoster432]
  | succ n ih=>
    unfold actualOldInheritedProvenanceRoster432
    exact flatMap_cons_nodup432 (Finset.univ:Finset(Basis×Basis)).toList
      (Roster n) Finset.nodup_toList ih

end
end Step17Source.Occupied.Marked
