import XuGap.OriginalShortMandatoryHalo851
import Mathlib.Data.Finset.Union

/-! Original (11.1) actual full incident endpoint halo, generalizing the
single-site proof. Fine plaquette seeds use ALL projected vertices,
noise bonds both endpoints; output flag singleton. Physical labels own
one true component, with each mandatory and frozen product once. -/
namespace XuGap.NativeSchwartz
noncomputable section
open XuGap
open scoped BigOperators
variable {X Seed Label L : Type} [PseudoMetricSpace X] [Fintype X]
    [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L]

def originalFullSeedHalo851 (sites:Seed→Finset X) (r:ℝ) (s:Seed):Finset X := by
  classical
  exact Finset.univ.filter fun x=>∃ y∈sites s, dist x y≤500*r

def originalFullMandatoryNear851 (sites:Seed→Finset X) (r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851) (anchors:Label→Finset X)
    (l:Label) (s:Seed) : Prop :=
  ∃ x∈anchors l,∃ y∈sites s,dist x y≤(kind l).radius*r

omit [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryReadInside851
    (sites:Seed→Finset X) (r:ℝ) (hr:0≤r) (kind:Label→OriginalShortMandatoryKind851)
    (anchors read:Label→Finset X)
    (hRead:∀ l x,x∈anchors l→∀ y,y∈read l→dist y x≤38*r)
    (l:Label)(s:Seed)(h:originalFullMandatoryNear851 sites r kind anchors l s):
    read l⊆originalFullSeedHalo851 sites r s:=by
  classical
  intro z hz
  obtain ⟨x,hx,y,hy,hxy⟩:=h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,y,hy,?_⟩
  have hk:=mul_le_mul_of_nonneg_right (originalShortMandatoryRadius851 (kind l)).2 hr
  linarith [dist_triangle z x y,hRead l x hx z hz]

omit [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryOwnerJoin851
    (sites:Seed→Finset X) (r:ℝ) (hr:0≤r) (kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)
    (hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (l:Label)(s t:Seed)
    (hs:originalFullMandatoryNear851 sites r kind anchors l s)
    (ht:originalFullMandatoryNear851 sites r kind anchors l t):
    (mixedPackingGraph944 (originalFullSeedHalo851 sites r)).Reachable s t:=by
  classical
  by_cases he:s=t
  · rw [he]
  obtain ⟨x,hx,y,hy,hxy⟩:=hs
  obtain ⟨u,hu,v,hv,huv⟩:=ht
  have hk:=mul_le_mul_of_nonneg_right (originalShortMandatoryRadius851 (kind l)).2 hr
  have h1:x∈originalFullSeedHalo851 sites r s := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,y,hy,by linarith⟩
  have h2:x∈originalFullSeedHalo851 sites r t := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,v,hv,by linarith [dist_triangle x u v,hDiam l x hx u hu]⟩
  have ha:(mixedPackingGraph944 (originalFullSeedHalo851 sites r)).Adj s t:=
    ⟨he,fun hd=>(Finset.disjoint_left.mp hd) h1 h2⟩
  exact ha.reachable

abbrev originalFullSeedComponent851 (sites:Seed→Finset X)(r:ℝ):Type:=
  (mixedPackingGraph944 (originalFullSeedHalo851 sites r)).ConnectedComponent
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
def originalFullSeedOwner851 (sites:Seed→Finset X)(r:ℝ)(s:Seed):originalFullSeedComponent851 sites r:=
  (mixedPackingGraph944 (originalFullSeedHalo851 sites r)).connectedComponentMk s

def originalFullMandatoryQueries851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)
    (c:originalFullSeedComponent851 sites r):Finset Label:=by
  classical
  exact Finset.univ.filter fun l=>∃ s,originalFullSeedOwner851 sites r s=c ∧
    originalFullMandatoryNear851 sites r kind anchors l s

def originalFullMandatoryAll851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X):Finset Label:=by
  classical
  exact Finset.univ.filter fun l=>∃ s,originalFullMandatoryNear851 sites r kind anchors l s

omit [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryQueryMem851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)
    (c:originalFullSeedComponent851 sites r)(l:Label):
    l∈originalFullMandatoryQueries851 sites r kind anchors c ↔
      ∃ s,originalFullSeedOwner851 sites r s=c ∧ originalFullMandatoryNear851 sites r kind anchors l s:=by
  classical
  simp [originalFullMandatoryQueries851]

omit [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryQueriesDisjoint851 (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)
    (hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (c d:originalFullSeedComponent851 sites r)(hcd:c≠d):
    Disjoint (originalFullMandatoryQueries851 sites r kind anchors c)
      (originalFullMandatoryQueries851 sites r kind anchors d):=by
  classical
  rw [Finset.disjoint_left]
  intro l hl hd
  obtain ⟨s,hs,hn⟩:=(originalFullMandatoryQueryMem851 sites r kind anchors c l).mp hl
  obtain ⟨t,ht,hn'⟩:=(originalFullMandatoryQueryMem851 sites r kind anchors d l).mp hd
  have he:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=
    SimpleGraph.ConnectedComponent.eq.mpr (originalFullMandatoryOwnerJoin851 sites r hr kind anchors hDiam l s t hn hn')
  exact hcd (hs.symm.trans (he.trans ht))

omit [DecidableEq L] in
 theorem originalFullMandatoryGeneratorUnion851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X):
    (Finset.univ.image (originalFullSeedOwner851 sites r)).biUnion
      (originalFullMandatoryQueries851 sites r kind anchors)=originalFullMandatoryAll851 sites r kind anchors:=by
  classical
  ext l
  simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and,
    originalFullMandatoryQueryMem851,originalFullMandatoryAll851,Finset.mem_filter]
  constructor
  · rintro ⟨c,_,s,_,hs⟩
    exact ⟨s,hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨originalFullSeedOwner851 sites r s,⟨s,rfl⟩,s,rfl,hs⟩

omit [DecidableEq L] in
 theorem originalFullMandatoryGeneratorProduct851 {M:Type*}[CommMonoid M]
    (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)(hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (F:Label→M):
    (∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),
      ∏ l∈originalFullMandatoryQueries851 sites r kind anchors c,F l)=
      ∏ l∈originalFullMandatoryAll851 sites r kind anchors,F l:=by
  classical
  rw [←originalFullMandatoryGeneratorUnion851 sites r kind anchors]
  symm
  apply Finset.prod_biUnion
  intro a ha b hb h
  exact originalFullMandatoryQueriesDisjoint851 sites r hr kind anchors hDiam a b h

/-- Original frozen normalization factor s_g^-1 is indexed by the
actual inactive fine link, with its projected physical position in
the assigned seed component. This is separate from other numerical
halo-radius factors. Multiple fine links at a site remain distinct. -/
def originalFullFrozenFor851 {L2:Type}
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (c:originalFullSeedComponent851 sites r):Finset L2:=by
  classical
  exact frozen.filter fun l=>∃ s,originalFullSeedOwner851 sites r s=c ∧
    site l∈originalFullSeedHalo851 sites r s
omit [Fintype Label] [DecidableEq Label] [DecidableEq L] in
theorem originalFullFrozenForDisjoint851 {L2:Type}
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (c d:originalFullSeedComponent851 sites r)(h:c≠d):
    Disjoint (originalFullFrozenFor851 sites r frozen site c)
      (originalFullFrozenFor851 sites r frozen site d):=by
  classical
  rw [Finset.disjoint_left]
  intro l hc hd
  obtain ⟨_,s,hs,hxs⟩:=(Finset.mem_filter.mp (show l∈frozen.filter _ from hc))
  obtain ⟨_,t,ht,hxt⟩:=(Finset.mem_filter.mp (show l∈frozen.filter _ from hd))
  have he:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=by
    by_cases hn:s=t
    · rw [hn]
    apply SimpleGraph.ConnectedComponent.eq.mpr
    have ha:(mixedPackingGraph944 (originalFullSeedHalo851 sites r)).Adj s t:=
      ⟨hn,fun hd=>(Finset.disjoint_left.mp hd) hxs hxt⟩
    exact ha.reachable
  exact h (hs.symm.trans (he.trans ht))
omit [Fintype Label] [DecidableEq Label] [DecidableEq L] in
/-- Every literal frozen link belongs to one true seed-component
halo by original sector geometry. Its deficit is extracted once. -/
theorem originalFullFrozenGeneratorUnion851 {L2:Type}[DecidableEq L2]
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (hF:∀ l∈frozen,∃ s,site l∈originalFullSeedHalo851 sites r s):
    (Finset.univ.image (originalFullSeedOwner851 sites r)).biUnion
      (originalFullFrozenFor851 sites r frozen site)=frozen:=by
  classical
  ext l
  constructor
  · intro h
    obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp (show l∈frozen.filter _ from hc)).1
  · intro h
    obtain ⟨s,hs⟩:=hF l h
    apply Finset.mem_biUnion.mpr
    refine ⟨originalFullSeedOwner851 sites r s,Finset.mem_image.mpr ⟨s,Finset.mem_univ s,rfl⟩,?_⟩
    change l∈frozen.filter _
    exact Finset.mem_filter.mpr ⟨h,s,rfl,hs⟩
omit [Fintype Label] [DecidableEq Label] [DecidableEq L] in
theorem originalFullFrozenGeneratorProduct851 {L2 M:Type}[DecidableEq L2][CommMonoid M]
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (hF:∀ l∈frozen,∃ s,site l∈originalFullSeedHalo851 sites r s)(F:L2→M):
    (∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),
       ∏ l∈originalFullFrozenFor851 sites r frozen site c,F l)=∏ l∈frozen,F l:=by
  classical
  calc
    _=∏ l∈(Finset.univ.image (originalFullSeedOwner851 sites r)).biUnion
        (originalFullFrozenFor851 sites r frozen site),F l:=by
      symm
      apply Finset.prod_biUnion
      intro a ha b hb h
      exact originalFullFrozenForDisjoint851 sites r frozen site a b h
    _=_:=by rw [originalFullFrozenGeneratorUnion851 sites r frozen site hF]

#print axioms originalFullFrozenGeneratorProduct851
#print axioms originalFullMandatoryReadInside851
#print axioms originalFullMandatoryOwnerJoin851
#print axioms originalFullMandatoryQueriesDisjoint851
#print axioms originalFullMandatoryGeneratorProduct851
end
end XuGap.NativeSchwartz
