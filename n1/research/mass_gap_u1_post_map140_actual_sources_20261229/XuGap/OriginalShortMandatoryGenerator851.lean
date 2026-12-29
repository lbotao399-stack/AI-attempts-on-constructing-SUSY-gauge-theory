import XuGap.OriginalShortRawCoverage851
namespace XuGap.NativeSchwartz
noncomputable section
open XuGap
open scoped BigOperators
variable {X Seed Label:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed][Fintype Label]
abbrev originalShortSeedGraph851 (loc:Seed→X)(r:ℝ):SimpleGraph Seed:=
  mixedPackingGraph944 (originalShortSeedHalo851 loc r)
abbrev originalShortSeedComponent851 (loc:Seed→X)(r:ℝ):Type:=
  (originalShortSeedGraph851 loc r).ConnectedComponent
local instance (loc:Seed→X)(r:ℝ):DecidableEq (originalShortSeedComponent851 loc r):=Classical.decEq _
def originalShortSeedOwner851 (loc:Seed→X)(r:ℝ)(s:Seed):originalShortSeedComponent851 loc r:=
  (originalShortSeedGraph851 loc r).connectedComponentMk s
/-- True required label queries generated from actual typed seed
locations and the original radius of the physical kind. A suppressed
q query remains in this set. The selected labels have their single
physical identity, not an identity per seed. -/
def originalShortMandatoryQueries851
    (loc:Seed→X)(r:ℝ)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)(c:originalShortSeedComponent851 loc r):Finset Label:=by
  classical
  exact Finset.univ.filter fun l=>∃ s,originalShortSeedOwner851 loc r s=c ∧
    originalShortMandatoryNear851 loc r kind anchors l s
def originalShortMandatoryAll851
    (loc:Seed→X)(r:ℝ)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X):Finset Label:=by
  classical
  exact Finset.univ.filter fun l=>∃ s,originalShortMandatoryNear851 loc r kind anchors l s
theorem originalShortMandatoryQueryMem851
    (loc:Seed→X)(r:ℝ)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)(c:originalShortSeedComponent851 loc r)(l:Label):
    l∈originalShortMandatoryQueries851 loc r kind anchors c↔
      ∃ s,originalShortSeedOwner851 loc r s=c∧originalShortMandatoryNear851 loc r kind anchors l s:=by
  classical
  simp [originalShortMandatoryQueries851]
/-- Complete mandatory lists of distinct actual seed components are
disjoint. A label near two typed seeds is in their one merged seed
product, even at a boundary of the two halo lists. -/
theorem originalShortMandatoryQueriesDisjoint851
    (loc:Seed→X)(r:ℝ)(hr:0≤r)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)
    (hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (c d:originalShortSeedComponent851 loc r)(hcd:c≠d):
    Disjoint (originalShortMandatoryQueries851 loc r kind anchors c)
      (originalShortMandatoryQueries851 loc r kind anchors d):=by
  classical
  rw [Finset.disjoint_left]
  intro l hl hd
  obtain ⟨s,hs,hn⟩:=(originalShortMandatoryQueryMem851 loc r kind anchors c l).mp hl
  obtain ⟨t,ht,hn'⟩:=(originalShortMandatoryQueryMem851 loc r kind anchors d l).mp hd
  have he:originalShortSeedOwner851 loc r s=originalShortSeedOwner851 loc r t:=
    SimpleGraph.ConnectedComponent.eq.mpr
      (originalShortMandatoryOwnerJoin851 loc r hr kind anchors hDiam l s t hn hn')
  exact hcd (hs.symm.trans (he.trans ht))
variable [DecidableEq Label]
/-- Exhaust all compulsory queries by the true seed component roster. -/
theorem originalShortMandatoryGeneratorUnion851
    (loc:Seed→X)(r:ℝ)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X):
    (Finset.univ.image (originalShortSeedOwner851 loc r)).biUnion
       (originalShortMandatoryQueries851 loc r kind anchors)=
      originalShortMandatoryAll851 loc r kind anchors:=by
  classical
  ext l
  simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and,
    originalShortMandatoryQueryMem851,originalShortMandatoryAll851,Finset.mem_filter]
  constructor
  · rintro ⟨c,_,s,_,hs⟩
    exact ⟨s,hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨originalShortSeedOwner851 loc r s,⟨s,rfl⟩,s,rfl,hs⟩
/-- Mandatory product B uses the actual numerical factors of these
queries; a suppressed q has payload one, not a removed query. The
same product equals the global mandatory product without repetition. -/
theorem originalShortMandatoryGeneratorProduct851 {M:Type*}[CommMonoid M]
    (loc:Seed→X)(r:ℝ)(hr:0≤r)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)
    (hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (F:Label→M):
    (∏ c∈Finset.univ.image (originalShortSeedOwner851 loc r),
        ∏ l∈originalShortMandatoryQueries851 loc r kind anchors c,F l)=
      ∏ l∈originalShortMandatoryAll851 loc r kind anchors,F l:=by
  classical
  rw [←originalShortMandatoryGeneratorUnion851]
  symm
  apply Finset.prod_biUnion
  intro a ha b hb h
  exact originalShortMandatoryQueriesDisjoint851 loc r hr kind anchors hDiam a b h
#print axioms originalShortMandatoryQueryMem851
#print axioms originalShortMandatoryQueriesDisjoint851
#print axioms originalShortMandatoryGeneratorUnion851
#print axioms originalShortMandatoryGeneratorProduct851
end
end XuGap.NativeSchwartz
