import XuGap.NativePairTorusCount947
namespace XuGap.NativePairSafeGeometry947
noncomputable section
open XuGap.NativePairTorusCount947

/-- Integer shortest-coordinate clearance of the literal safePair rule.
This uses the actual ZMod grid, including odd n and the +2 half-window. -/
theorem safePair_integer_clearance (n r:ℕ) [NeZero n]
    (x y:Grid n) (hs:safePair n r x y=true) :
    (∃ j:Fin 4, r≤min ((y-x) j).val (n-((y-x) j).val)) ∧
    (∀ j:Fin 4, min ((y-x) j).val (n-((y-x) j).val)+r≤n/2):=by
  classical
  have hb : (y-x) ∉ badDifferences n r := by
    simpa [safePair] using hs
  have hn : (y-x) ∉ allCoord n (cyclicNear n r) := by
    intro h
    exact hb (Finset.mem_union.mpr (Or.inl h))
  have hall : ¬ ∀ j:Fin 4,(y-x) j∈cyclicNear n r:=by
    intro h
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨j,hj⟩:=not_forall.mp hall
  have hlow : r≤((y-x) j).val:=by
    by_contra! h
    apply hj
    apply Finset.mem_union.mpr
    exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_le _,h⟩)
  have hhigh : ((y-x) j).val<n-r:=by
    by_contra! h
    apply hj
    apply Finset.mem_union.mpr
    exact Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h,ZMod.val_lt _⟩)
  refine ⟨⟨j,le_min hlow (by omega)⟩,?_⟩
  intro i
  have hh : (y-x) i∉cyclicHalf n r:=by
    intro h
    apply hb
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have houtside : ¬ (n/2-r≤((y-x) i).val ∧ ((y-x) i).val<n/2+r+2):=by
    intro h
    exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hval := ZMod.val_lt ((y-x) i)
  omega
end
end XuGap.NativePairSafeGeometry947
#print axioms XuGap.NativePairSafeGeometry947.safePair_integer_clearance
