import ActualOldNativeMandatoryProfileAnchorDiameter432
/-! Literal original frozen-link factor ownership. The stored lower
parent fsite is within its original seed halo if either physical
endpoint is within the exact 10r frozen mask. A common halo point
forces the same full owner, including all actual frozen links. -/
namespace XuGap.NativeSchwartz
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4000000
variable {X Seed L2:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]
variable (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(fsite:L2→X)
local instance b1FrozenOwnerFin:Fintype (originalFullSeedComponent851 sites r):=Fintype.ofFinite _
local instance b1FrozenOwnerDecEq:DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
theorem actualOldNativeFrozenOwnerUnique432(l:L2)(a b:originalFullSeedComponent851 sites r)
    (ha:l∈originalFullFrozenFor851 sites r frozen fsite a)
    (hb:l∈originalFullFrozenFor851 sites r frozen fsite b):a=b:=by
  classical
  obtain ⟨_,s,hs,hx⟩:=Finset.mem_filter.mp ha
  obtain ⟨_,t,ht,hy⟩:=Finset.mem_filter.mp hb
  have hst:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=by
    by_cases he:s=t
    · rw [he]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      exact ⟨he,fun hd=>(Finset.disjoint_left.mp hd) hx hy⟩
  exact hs.symm.trans (hst.trans ht)

def actualOldNativeFrozenOwnerOf432(l:L2):Option (originalFullSeedComponent851 sites r):=by
  classical
  exact if h:∃o,l∈originalFullFrozenFor851 sites r frozen fsite o then some (Classical.choose h) else none

theorem actualOldNativeFrozenOwnerSome432(l:L2)(o:originalFullSeedComponent851 sites r):
    actualOldNativeFrozenOwnerOf432 sites r frozen fsite l=some o ↔
       l∈originalFullFrozenFor851 sites r frozen fsite o:=by
  classical
  unfold actualOldNativeFrozenOwnerOf432
  split
  · rename_i h
    constructor
    · intro he
      rw [←Option.some.inj he]
      exact Classical.choose_spec h
    · intro hl
      exact congrArg some (actualOldNativeFrozenOwnerUnique432 sites r frozen fsite l
        (Classical.choose h) o (Classical.choose_spec h) hl)
  · rename_i h
    constructor
    · simp
    · intro hl
      exact False.elim (h ⟨o,hl⟩)

theorem actualOldNativeFrozenOwnerProduct432
    (hCov:∀l∈frozen,∃o,l∈originalFullFrozenFor851 sites r frozen fsite o)(f:L2→ℂ):
    (∏l∈frozen,f l)=∏o:originalFullSeedComponent851 sites r,∏l∈originalFullFrozenFor851 sites r frozen fsite o,f l:=by
  classical
  let owner:=actualOldNativeFrozenOwnerOf432 sites r frozen fsite
  have hSome(o:originalFullSeedComponent851 sites r):
      frozen.filter (fun l=>owner l=some o)=originalFullFrozenFor851 sites r frozen fsite o:=by
    ext l
    rw [Finset.mem_filter]
    change (l∈frozen∧actualOldNativeFrozenOwnerOf432 sites r frozen fsite l=some o)↔_
    rw [actualOldNativeFrozenOwnerSome432]
    exact ⟨fun h=>h.2,fun h=>⟨(Finset.mem_filter.mp h).1,h⟩⟩
  have hNone:frozen.filter (fun l=>owner l=none)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hf,hN⟩:=Finset.mem_filter.mp hl
    obtain ⟨o,ho⟩:=hCov l hf
    have hs:= (actualOldNativeFrozenOwnerSome432 sites r frozen fsite l o).mpr ho
    change actualOldNativeFrozenOwnerOf432 sites r frozen fsite l=none at hN
    rw [hs] at hN
    cases hN
  have h:=Finset.prod_fiberwise frozen owner f
  rw [Fintype.prod_option,hNone,Finset.prod_empty,one_mul] at h
  simp_rw [hSome] at h
  exact h.symm
end
end XuGap.NativeSchwartz
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeFaceSelectorBall851 Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4000000
variable {n m:ℕ}[NeZero n][NeZero m]
local instance b1FrozenPhysMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)(tree:Link n→Bool)
local notation "frozen"=>(Finset.univ:Finset (Link n)).filter (fun e=>actualFrozenLink sites L r tree e=true)
local notation "fsite"=>fun e:Link n=>nativeCenteredParent (m:=m) L e.1
local instance b1FrozenPhysOwnerFin:Fintype (originalFullSeedComponent851 sites r):=Fintype.ofFinite _
local instance b1FrozenPhysOwnerEq:DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
theorem actualOldNativeFrozenPhysicalOwnerCover432
    (hn:n=L*m)(hr:1≤r)(e:Link n)(he:e∈frozen):
    ∃o:originalFullSeedComponent851 sites r,e∈originalFullFrozenFor851 sites r frozen fsite o:=by
  classical
  have hf:actualFrozenLink sites L r tree e=true:=(Finset.mem_filter.mp he).2
  unfold actualFrozenLink at hf
  simp only [decide_eq_true_eq] at hf
  obtain ⟨_,s,y,hy,hd⟩:=hf
  refine ⟨originalFullSeedOwner851 sites r s,?_⟩
  simp only [originalFullFrozenFor851,Finset.mem_filter]
  refine ⟨Finset.mem_filter.mp he,s,rfl,?_⟩
  simp only [originalFullSeedHalo851,Finset.mem_filter]
  refine ⟨Finset.mem_univ _,y,hy,?_⟩
  rcases hd with hd|hd
  · linarith
  · have h1:=actualOldNativeParentAdvanceDist432 L hn e.1 e.2
    linarith [dist_triangle (nativeCenteredParent (m:=m) L e.1)
      (nativeCenteredParent (m:=m) L (advance e.1 e.2)) y]
theorem actualOldNativeFrozenPhysicalOwnerProduct432
    (hn:n=L*m)(hr:1≤r)(sg:ℂ):
    (∏_e∈frozen,sg⁻¹)=∏o:originalFullSeedComponent851 sites r,
      ∏_e∈originalFullFrozenFor851 sites r frozen fsite o,sg⁻¹:=
  actualOldNativeFrozenOwnerProduct432 sites r frozen fsite
    (actualOldNativeFrozenPhysicalOwnerCover432 sites L r tree hn hr) (fun _=>sg⁻¹)
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.NativeSchwartz.actualOldNativeFrozenOwnerProduct432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeFrozenPhysicalOwnerCover432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeFrozenPhysicalOwnerProduct432
