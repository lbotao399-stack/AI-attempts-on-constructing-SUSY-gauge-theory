import XuGap.OriginalShortMandatoryGenerator851
namespace XuGap.NativeSchwartz
noncomputable section
open XuGap
open scoped BigOperators
variable {X Seed:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed][DecidableEq X]
local instance (loc:Seed→X)(r:ℝ):DecidableEq (originalShortSeedComponent851 loc r):=Classical.decEq _
/-- Original frozen normalization factor s_g^-1 is indexed by the
actual inactive fine link, with its projected physical position in
the assigned seed component. This is separate from other numerical
halo-radius factors. Multiple fine links at a site remain distinct. -/
def originalShortFrozenFor851 {L:Type}
    (loc:Seed→X)(r:ℝ)(frozen:Finset L)(site:L→X)
    (c:originalShortSeedComponent851 loc r):Finset L:=by
  classical
  exact frozen.filter fun l=>∃ s,originalShortSeedOwner851 loc r s=c ∧
    site l∈originalShortSeedHalo851 loc r s
theorem originalShortFrozenForDisjoint851 {L:Type}
    (loc:Seed→X)(r:ℝ)(frozen:Finset L)(site:L→X)
    (c d:originalShortSeedComponent851 loc r)(h:c≠d):
    Disjoint (originalShortFrozenFor851 loc r frozen site c)
      (originalShortFrozenFor851 loc r frozen site d):=by
  classical
  rw [Finset.disjoint_left]
  intro l hc hd
  obtain ⟨_,s,hs,hxs⟩:=(Finset.mem_filter.mp (show l∈frozen.filter _ from hc))
  obtain ⟨_,t,ht,hxt⟩:=(Finset.mem_filter.mp (show l∈frozen.filter _ from hd))
  have he:originalShortSeedOwner851 loc r s=originalShortSeedOwner851 loc r t:=by
    by_cases hn:s=t
    · rw [hn]
    apply SimpleGraph.ConnectedComponent.eq.mpr
    have ha:(originalShortSeedGraph851 loc r).Adj s t:=
      ⟨hn,fun hd=>(Finset.disjoint_left.mp hd) hxs hxt⟩
    exact ha.reachable
  exact h (hs.symm.trans (he.trans ht))
/-- Every literal frozen link belongs to one true seed-component
halo by original sector geometry. Its deficit is extracted once. -/
theorem originalShortFrozenGeneratorUnion851 {L:Type}[DecidableEq L]
    (loc:Seed→X)(r:ℝ)(frozen:Finset L)(site:L→X)
    (hF:∀ l∈frozen,∃ s,site l∈originalShortSeedHalo851 loc r s):
    (Finset.univ.image (originalShortSeedOwner851 loc r)).biUnion
      (originalShortFrozenFor851 loc r frozen site)=frozen:=by
  classical
  ext l
  constructor
  · intro h
    obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp (show l∈frozen.filter _ from hc)).1
  · intro h
    obtain ⟨s,hs⟩:=hF l h
    apply Finset.mem_biUnion.mpr
    refine ⟨originalShortSeedOwner851 loc r s,Finset.mem_image.mpr ⟨s,Finset.mem_univ s,rfl⟩,?_⟩
    change l∈frozen.filter _
    exact Finset.mem_filter.mpr ⟨h,s,rfl,hs⟩
theorem originalShortFrozenGeneratorProduct851 {L M:Type}[DecidableEq L][CommMonoid M]
    (loc:Seed→X)(r:ℝ)(frozen:Finset L)(site:L→X)
    (hF:∀ l∈frozen,∃ s,site l∈originalShortSeedHalo851 loc r s)(F:L→M):
    (∏ c∈Finset.univ.image (originalShortSeedOwner851 loc r),
       ∏ l∈originalShortFrozenFor851 loc r frozen site c,F l)=∏ l∈frozen,F l:=by
  classical
  calc
    _=∏ l∈(Finset.univ.image (originalShortSeedOwner851 loc r)).biUnion
        (originalShortFrozenFor851 loc r frozen site),F l:=by
      symm
      apply Finset.prod_biUnion
      intro a ha b hb h
      exact originalShortFrozenForDisjoint851 loc r frozen site a b h
    _=_:=by rw [originalShortFrozenGeneratorUnion851 loc r frozen site hF]
#print axioms originalShortFrozenForDisjoint851
#print axioms originalShortFrozenGeneratorUnion851
#print axioms originalShortFrozenGeneratorProduct851
end
end XuGap.NativeSchwartz
