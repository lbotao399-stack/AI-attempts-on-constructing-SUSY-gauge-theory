import OriginalActualSeedOwnerCardinality851
import Mathlib.Tactic

/-! Original actual (10.10)-(10.11) 20r incident seed components,
their H2 raw masks, and refinement of the exact #2078 joined
500r complete component. Count the actual chosen typed seeds,
never their weak-threshold superset. -/
namespace XuGap.ActualInnerOwnerRefinement851
open XuGap.MagneticGrid NativeSchwartz ActualSeedOwnerCardinality851
open scoped BigOperators
noncomputable section
variable {X Seed:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]

def actualTwentyGraph (sites:Seed→Finset X)(r:ℝ):SimpleGraph Seed where
  Adj s t:=s≠t ∧ ∃ x∈sites s,∃ y∈sites t,dist x y≤20*r
  symm:=⟨fun s t h=>by
    obtain ⟨hn,x,hx,y,hy,hd⟩:=h
    exact ⟨hn.symm,y,hy,x,hx,by rwa [dist_comm]⟩⟩
  loopless:=⟨fun s h=>h.1 rfl⟩

abbrev ActualInnerComponent (sites:Seed→Finset X)(r:ℝ):Type:=(actualTwentyGraph sites r).ConnectedComponent

local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (ActualInnerComponent sites r):=Classical.decEq _

def actualInnerOwner (sites:Seed→Finset X)(r:ℝ)(s:Seed):ActualInnerComponent sites r:=
  (actualTwentyGraph sites r).connectedComponentMk s

omit [Fintype Seed] in
theorem actualTwentyRefinesFull (sites:Seed→Finset X)(r:ℝ)(hr:0≤r):
    actualTwentyGraph sites r≤mixedPackingGraph944 (originalFullSeedHalo851 sites r):=by
  intro s t h
  obtain ⟨hn,x,hx,y,hy,hd⟩:=h
  have h1:x∈originalFullSeedHalo851 sites r s:=by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,x,hx,by simpa using (show 0≤500*r by positivity)⟩
  have h2:x∈originalFullSeedHalo851 sites r t:=by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,y,hy,by linarith⟩
  exact ⟨hn,fun hdis=>(Finset.disjoint_left.mp hdis) h1 h2⟩

omit [Fintype Seed] in
theorem actualInnerSameFull (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)(s t:Seed)
    (h:actualInnerOwner sites r s=actualInnerOwner sites r t):
    originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=
  SimpleGraph.ConnectedComponent.eq.mpr
    ((SimpleGraph.ConnectedComponent.eq.mp h).mono (actualTwentyRefinesFull sites r hr))

def actualInnerMask (sites:Seed→Finset X)(r:ℝ)(A:ActualInnerComponent sites r)(x:X):Bool:=by
  classical
  exact decide (∃ s,actualInnerOwner sites r s=A ∧ ∃ y∈sites s,dist x y≤2*r)

omit [Fintype X] in
theorem actualInnerMaskMem (sites:Seed→Finset X)(r:ℝ)(A:ActualInnerComponent sites r)(x:X):
    actualInnerMask sites r A x=true↔∃ s,actualInnerOwner sites r s=A ∧ ∃ y∈sites s,dist x y≤2*r:=by
  classical simp [actualInnerMask]

omit [Fintype X] in
theorem actualInnerMasksDisjoint (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)
    (A B:ActualInnerComponent sites r)(x:X)
    (hA:actualInnerMask sites r A x=true)(hB:actualInnerMask sites r B x=true):A=B:=by
  obtain ⟨s,hs,y,hy,hxy⟩:=(actualInnerMaskMem sites r A x).mp hA
  obtain ⟨t,ht,z,hz,hxz⟩:=(actualInnerMaskMem sites r B x).mp hB
  have he:actualInnerOwner sites r s=actualInnerOwner sites r t:=by
    by_cases h:s=t
    · rw [h]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      exact ⟨h,y,hy,z,hz,by linarith [dist_triangle y x z,dist_comm y x]⟩
  exact hs.symm.trans (he.trans ht)

def actualInnerSeeds (sites:Seed→Finset X)(r:ℝ)(A:ActualInnerComponent sites r):Finset Seed:=by
  classical exact Finset.univ.filter (fun s=>actualInnerOwner sites r s=A)

def actualInnerOwnersOfFull (sites:Seed→Finset X)(r:ℝ)(C:originalFullSeedComponent851 sites r):
    Finset (ActualInnerComponent sites r):=by
  classical exact (nativeOwnerSeeds sites r C).image (actualInnerOwner sites r)

theorem actualInnerFiberInFull (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)(C:originalFullSeedComponent851 sites r)
    (A:ActualInnerComponent sites r)(hA:A∈actualInnerOwnersOfFull sites r C):
    (nativeOwnerSeeds sites r C).filter (fun s=>actualInnerOwner sites r s=A)=actualInnerSeeds sites r A:=by
  classical
  obtain ⟨t,ht,htA⟩:=Finset.mem_image.mp hA
  ext s
  simp only [Finset.mem_filter,actualInnerSeeds,Finset.mem_univ,true_and]
  constructor
  · exact fun h=>h.2
  · intro hs
    refine ⟨?_,hs⟩
    apply (nativeOwnerMembership sites r C s).mpr
    exact (actualInnerSameFull sites r hr s t (hs.trans htA.symm)).trans ((nativeOwnerMembership sites r C t).mp ht)

theorem actualInnerCountPartition (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)(C:originalFullSeedComponent851 sites r):
    (∑ A∈actualInnerOwnersOfFull sites r C,(actualInnerSeeds sites r A).card)=nativeOwnerCount sites r C:=by
  classical
  have h:= (Finset.card_eq_sum_card_image (actualInnerOwner sites r) (nativeOwnerSeeds sites r C)).symm
  change (∑ A∈actualInnerOwnersOfFull sites r C,((nativeOwnerSeeds sites r C).filter (fun s=>actualInnerOwner sites r s=A)).card)=nativeOwnerCount sites r C at h
  calc
    _=∑ A∈actualInnerOwnersOfFull sites r C,((nativeOwnerSeeds sites r C).filter (fun s=>actualInnerOwner sites r s=A)).card:=by
      apply Finset.sum_congr rfl
      intro A hA
      rw [actualInnerFiberInFull sites r hr C A hA]
    _=_:=h

end
end XuGap.ActualInnerOwnerRefinement851
#print axioms XuGap.ActualInnerOwnerRefinement851.actualTwentyRefinesFull
#print axioms XuGap.ActualInnerOwnerRefinement851.actualInnerSameFull
#print axioms XuGap.ActualInnerOwnerRefinement851.actualInnerMaskMem
#print axioms XuGap.ActualInnerOwnerRefinement851.actualInnerMasksDisjoint
#print axioms XuGap.ActualInnerOwnerRefinement851.actualInnerFiberInFull
#print axioms XuGap.ActualInnerOwnerRefinement851.actualInnerCountPartition
