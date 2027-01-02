import OriginalActualGeneratedComponentIntegrated851

/-! Exact local selected original owner union while the
global chart/selector remains unchanged. No empty seed
substitution. For numerical local scalar use actual GLOBAL
owner indices, no recomputation of active/window masks. -/
namespace XuGap.NativeSchwartz
open scoped BigOperators
noncomputable section
variable {Y Seed Label Fr:Type}[PseudoMetricSpace Y][Fintype Y][Fintype Seed]
  [Fintype Label][DecidableEq Label][DecidableEq Fr]
variable (sites:Seed→Finset Y)(r:ℝ)
local instance : DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
variable (O:Finset (originalFullSeedComponent851 sites r))

abbrev ActualOldLocalSelectedSeed432:= {s:Seed // originalFullSeedOwner851 sites r s∈O}

def actualOldLocalSelectedSites432:ActualOldLocalSelectedSeed432 sites r O→Finset Y:=
  fun s=>sites s.val

theorem actualOldLocalSelectedMandatoryUnion432
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset Y):
    originalFullMandatoryAll851 (actualOldLocalSelectedSites432 sites r O) r kind anchors=
    O.biUnion (originalFullMandatoryQueries851 sites r kind anchors):=by
  classical
  ext l
  constructor
  · intro h
    obtain ⟨s,hs⟩:=Finset.mem_filter.mp h |>.2
    refine Finset.mem_biUnion.mpr ⟨originalFullSeedOwner851 sites r s.val,s.property,?_⟩
    exact (originalFullMandatoryQueryMem851 sites r kind anchors _ l).mpr ⟨s.val,rfl,hs⟩
  · intro h
    obtain ⟨c,hc,hl⟩:=Finset.mem_biUnion.mp h
    obtain ⟨s,hs,hnear⟩:=(originalFullMandatoryQueryMem851 sites r kind anchors c l).mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨s,hs.symm ▸ hc⟩,hnear⟩

/-- True local frozen roster is a union over complete
selected original owner indices, not an upstream selected
active-mask recomputation. -/
def actualOldLocalSelectedFrozen432(frozen:Finset Fr)(fsite:Fr→Y):Finset Fr:=
  O.biUnion (originalFullFrozenFor851 sites r frozen fsite)

theorem actualOldLocalSelectedFrozenHasSeed432(frozen:Finset Fr)(fsite:Fr→Y)
    (l:Fr)(hl:l∈actualOldLocalSelectedFrozen432 sites r O frozen fsite):
    ∃s:ActualOldLocalSelectedSeed432 sites r O,
      fsite l∈originalFullSeedHalo851 (actualOldLocalSelectedSites432 sites r O) r s:=by
  classical
  obtain ⟨c,hc,hlc⟩:=Finset.mem_biUnion.mp hl
  obtain ⟨_,s,hs,hhalo⟩:=Finset.mem_filter.mp hlc
  exact ⟨⟨s,hs.symm ▸ hc⟩,hhalo⟩

/-- No action of an omitted global owner. Query and frozen
unions each count the selected true physical occurrence once. -/
theorem actualOldLocalSelectedOwnerProduct432 {M:Type}[CommMonoid M]
    (hr:0≤r)(kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset Y)
    (hDiam:∀l x,x∈anchors l→∀y,y∈anchors l→dist x y≤8*r)
    (frozen:Finset Fr)(fsite:Fr→Y)(mandatory:Label→M)(frozenFactor:Fr→M):
    (∏c∈O, (∏l∈originalFullMandatoryQueries851 sites r kind anchors c,mandatory l)*
      (∏l∈originalFullFrozenFor851 sites r frozen fsite c,frozenFactor l))=
    (∏l∈originalFullMandatoryAll851 (actualOldLocalSelectedSites432 sites r O) r kind anchors,
      mandatory l)*
    (∏l∈actualOldLocalSelectedFrozen432 sites r O frozen fsite,frozenFactor l):=by
  classical
  rw [Finset.prod_mul_distrib,actualOldLocalSelectedMandatoryUnion432,
    actualOldLocalSelectedFrozen432]
  congr 1
  · symm
    apply Finset.prod_biUnion
    intro a ha b hb hab
    exact originalFullMandatoryQueriesDisjoint851 sites r hr kind anchors hDiam a b hab
  · symm
    apply Finset.prod_biUnion
    intro a ha b hb hab
    exact originalFullFrozenForDisjoint851 sites r frozen fsite a b hab

end
end XuGap.NativeSchwartz
#print axioms XuGap.NativeSchwartz.actualOldLocalSelectedMandatoryUnion432
#print axioms XuGap.NativeSchwartz.actualOldLocalSelectedFrozenHasSeed432
#print axioms XuGap.NativeSchwartz.actualOldLocalSelectedOwnerProduct432
