import ActualOldNativeLocalH1OwnSite432
/-! Literal original mandatory query fibers and their background complement.
The same original 500r full owner graph forces unique ownership whenever
actual query anchors have diameter ≤8r and original query radius ≤304.
No replacement owner graph, no independent weights. -/
namespace XuGap.NativeSchwartz
open scoped BigOperators
noncomputable section
variable {X Seed Label : Type} [PseudoMetricSpace X] [Fintype X] [Fintype Seed] [Fintype Label]
variable (sites:Seed→Finset X)(r:ℝ)(kind:Label→OriginalShortMandatoryKind851)
  (anchors:Label→Finset X)
theorem actualOldNativeMandatoryOwnerUnique432
    (hr:0≤r)
    (hdiam:∀l x y,x∈anchors l→y∈anchors l→dist x y≤8*r)
    (l:Label)(a b:originalFullSeedComponent851 sites r)
    (ha:l∈originalFullMandatoryQueries851 sites r kind anchors a)
    (hb:l∈originalFullMandatoryQueries851 sites r kind anchors b):a=b:=by
  classical
  obtain ⟨s,hs,x,hx,u,hu,hd⟩:=(originalFullMandatoryQueryMem851 sites r kind anchors a l).mp ha
  obtain ⟨t,ht,y,hy,v,hv,he⟩:=(originalFullMandatoryQueryMem851 sites r kind anchors b l).mp hb
  have hx1:x∈originalFullSeedHalo851 sites r s:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ x,u,hu,?_⟩
    exact hd.trans (mul_le_mul_of_nonneg_right (le_trans (originalShortMandatoryRadius851 (kind l)).2 (by norm_num)) hr)
  have hx2:x∈originalFullSeedHalo851 sites r t:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ x,v,hv,?_⟩
    have hh:=hdiam l x y hx hy
    have hj:=mul_le_mul_of_nonneg_right (originalShortMandatoryRadius851 (kind l)).2 hr
    linarith [dist_triangle x y v]
  have hst:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=by
    by_cases h:s=t
    · rw [h]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      exact ⟨h,fun hdis=>(Finset.disjoint_left.mp hdis) hx1 hx2⟩
  exact hs.symm.trans (hst.trans ht)

def actualOldNativeMandatoryOwnerOf432(l:Label):Option (originalFullSeedComponent851 sites r):=by
  classical
  exact if h:∃o,l∈originalFullMandatoryQueries851 sites r kind anchors o then some (Classical.choose h) else none

def actualOldNativeMandatoryBackground432:Finset Label:=by
  classical
  exact Finset.univ.filter (fun l=>¬∃s, originalFullMandatoryNear851 sites r kind anchors l s)

theorem actualOldNativeMandatoryOwnerSome432
    (hr:0≤r)
    (hdiam:∀l x y,x∈anchors l→y∈anchors l→dist x y≤8*r)
    (l:Label)(o:originalFullSeedComponent851 sites r):
    actualOldNativeMandatoryOwnerOf432 sites r kind anchors l=some o ↔
      l∈originalFullMandatoryQueries851 sites r kind anchors o:=by
  classical
  unfold actualOldNativeMandatoryOwnerOf432
  split
  · rename_i h
    constructor
    · intro he
      have hh:Classical.choose h=o:=Option.some.inj he
      rw [←hh]
      exact Classical.choose_spec h
    · intro hl
      exact congrArg some (actualOldNativeMandatoryOwnerUnique432 sites r kind anchors hr hdiam l
        (Classical.choose h) o (Classical.choose_spec h) hl)
  · rename_i h
    constructor
    · simp
    · intro hl
      exact False.elim (h ⟨o,hl⟩)

theorem actualOldNativeMandatoryOwnerNone432(l:Label):
    actualOldNativeMandatoryOwnerOf432 sites r kind anchors l=none ↔
      l∈actualOldNativeMandatoryBackground432 sites r kind anchors:=by
  classical
  have h: (∃o,l∈originalFullMandatoryQueries851 sites r kind anchors o) ↔
      ∃s,originalFullMandatoryNear851 sites r kind anchors l s:=by
    constructor
    · rintro ⟨o,ho⟩
      obtain ⟨s,_,hs⟩:=(originalFullMandatoryQueryMem851 sites r kind anchors o l).mp ho
      exact ⟨s,hs⟩
    · rintro ⟨s,hs⟩
      exact ⟨originalFullSeedOwner851 sites r s,
        (originalFullMandatoryQueryMem851 sites r kind anchors _ l).mpr ⟨s,rfl,hs⟩⟩
  unfold actualOldNativeMandatoryOwnerOf432 actualOldNativeMandatoryBackground432
  split <;> simp_all
end
end XuGap.NativeSchwartz
#print axioms XuGap.NativeSchwartz.actualOldNativeMandatoryOwnerUnique432
#print axioms XuGap.NativeSchwartz.actualOldNativeMandatoryOwnerSome432
#print axioms XuGap.NativeSchwartz.actualOldNativeMandatoryOwnerNone432
