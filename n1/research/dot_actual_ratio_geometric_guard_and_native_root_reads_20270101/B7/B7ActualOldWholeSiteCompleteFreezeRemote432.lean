import B7ActualOldWholeSiteRemoteGeometry432

/-! Literal complete 600r remoteness freeze-decision test.
Earlier required-nonTree noFrozen test remains necessary, but
can miss a tested boundary freeze with inducing seed outside
600r. Here all true two-endpoint frozen queries anchored in
the original 600r neighborhood are included, and every possible
10r seed-membership query of those decisions retained. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
noncomputable section
variable {N M:ℕ+}{Seed E:Type}[Fintype Seed][DecidableEq E]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (mult:E→ℕ)(L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
variable (tree:Link N.val→Bool)
variable (R:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult)
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Y"=>NativeSite M.val
local notation "H"=>actualOldWholeSiteRemote600Read432 L r R
local notation "parent"=>nativeCenteredParent (m:=M.val) L

def actualOldWholeSiteFreezeTestLinks432(c:Copy):Finset (Link N.val):=by
  classical
  exact Finset.univ.filter fun e=>
    parent e.1∈H c ∨ parent (advance e.1 e.2)∈H c

def actualOldWholeSiteFreezeSeedTests432(e:Link N.val):Finset Y:=by
  classical
  exact Finset.univ.filter fun y=>
    dist (parent e.1) y≤10*r ∨ dist (parent (advance e.1 e.2)) y≤10*r

/-- True nested query support of the literal frozen predicate
on every required positive/negative query. Not an output-only
flag halo or independent actual seed placement. -/
def actualOldWholeSiteCompleteRemoteQuery432(c:Copy):Finset Y:=
  (H c)∪(actualOldWholeSiteFreezeTestLinks432 L r R c).biUnion
    (actualOldWholeSiteFreezeSeedTests432 (N:=N)(M:=M) L r)

def actualOldWholeSiteCompleteRemote432(c:Copy):Bool:=by
  classical
  exact decide (Disjoint (H c) (actualOldWholeSiteActualSeedSites432 sites)∧
    ∀e∈actualOldWholeSiteFreezeTestLinks432 L r R c,
      actualFrozenLink sites L r tree e=false)

theorem actualOldWholeSiteRequiredNonTreeFreezeQueried432(c:Copy)(e:Link N.val)
    (he:e∈R.nonTree c)(hr:0≤r):
    e∈actualOldWholeSiteFreezeTestLinks432 L r R c:=by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Or.inl ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,parent e.1,?_,?_⟩
  · unfold actualOldWholeSiteRemoteTestCore432
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨e,he,rfl⟩
  · rw [dist_self]; linarith

theorem actualOldWholeSiteCompleteRemoteOldNecessary432(c:Copy)(hr:0≤r)
    (h:actualOldWholeSiteCompleteRemote432 L sites r tree R c=true):
    actualOldWholeSiteRemote432 L sites r tree R c=true:=by
  classical
  have h0:=of_decide_eq_true h
  apply decide_eq_true
  refine ⟨h0.1,?_⟩
  intro e he
  exact h0.2 e (actualOldWholeSiteRequiredNonTreeFreezeQueried432 L r R c e he hr)

/-- Actual frozen query gives a real typed seed in the nested
physical source query list, not necessarily inside the former
outer 600r test alone. -/
theorem actualOldWholeSiteFrozenNestedSeed432(c:Copy)(e:Link N.val)
    (he:e∈actualOldWholeSiteFreezeTestLinks432 L r R c)
    (hf:actualFrozenLink sites L r tree e=true):
    ∃s:Seed,∃y∈sites s,y∈actualOldWholeSiteCompleteRemoteQuery432 L r R c:=by
  classical
  have hf':tree e=false∧∃s:Seed,∃y∈sites s,
      dist (parent e.1) y≤10*r ∨ dist (parent (advance e.1 e.2)) y≤10*r:=by
    simpa only [actualFrozenLink,decide_eq_true_eq] using hf
  obtain ⟨s,y,hy,hd⟩:=hf'.2
  refine ⟨s,y,hy,Finset.mem_union_right _ ?_⟩
  exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩

theorem actualOldWholeSiteCompleteRemoteFailed432(c:Copy)
    (h:actualOldWholeSiteCompleteRemote432 L sites r tree R c=false):
    ∃s:Seed,∃y∈sites s,y∈actualOldWholeSiteCompleteRemoteQuery432 L r R c:=by
  classical
  by_contra hh
  have hn:actualOldWholeSiteCompleteRemote432 L sites r tree R c=true:=by
    apply decide_eq_true
    constructor
    · rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨s,hs,hys⟩:=Finset.mem_biUnion.mp hy'
      exact hh ⟨s,y,hys,Finset.mem_union_left _ hy⟩
    · intro e he
      cases hf:actualFrozenLink sites L r tree e
      · rfl
      · exact (hh (actualOldWholeSiteFrozenNestedSeed432 L sites r tree R c e he hf)).elim
  exact Bool.false_ne_true (h.symm.trans hn)

end
end Step17Source.Occupied.Marked
