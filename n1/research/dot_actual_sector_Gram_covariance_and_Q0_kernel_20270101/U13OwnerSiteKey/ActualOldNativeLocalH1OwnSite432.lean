import ActualOldNativeInnerOwnerExactCore432
import XuGap.OriginalShortMandatoryHalo851
import ActualOldNativeRawReverseLikelihoodKeys432
/-! Exact original full mandatory likelihood roster and inner-to-full owner
site-key membership. The 500r halo, native site key and r likelihood
near-test are literal historical definitions. Dependency-safe port. -/
noncomputable section
namespace XuGap.NativeSchwartz
open XuGap
variable {X Seed Label : Type} [PseudoMetricSpace X] [Fintype X] [Fintype Seed] [Fintype Label]
def originalFullSeedHalo851 (sites:Seed→Finset X) (r:ℝ) (s:Seed):Finset X := by
  classical
  exact Finset.univ.filter fun x=>∃ y∈sites s, dist x y≤500*r

def originalFullMandatoryNear851 (sites:Seed→Finset X) (r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851) (anchors:Label→Finset X)
    (l:Label) (s:Seed) : Prop :=
  ∃ x∈anchors l,∃ y∈sites s,dist x y≤(kind l).radius*r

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

 theorem originalFullMandatoryQueryMem851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)
    (c:originalFullSeedComponent851 sites r)(l:Label):
    l∈originalFullMandatoryQueries851 sites r kind anchors c ↔
      ∃ s,originalFullSeedOwner851 sites r s=c ∧ originalFullMandatoryNear851 sites r kind anchors l s:=by
  classical
  simp [originalFullMandatoryQueries851]

end XuGap.NativeSchwartz

namespace XuGap.ActualSeedOwnerCardinality851
open XuGap.NativeSchwartz
variable {X Seed:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]
def nativeOwnerSeeds (sites:Seed→Finset X)(r:ℝ)(c:originalFullSeedComponent851 sites r):Finset Seed:=by
  classical exact Finset.univ.filter (fun s=>originalFullSeedOwner851 sites r s=c)

def nativeOwnerCount (sites:Seed→Finset X)(r:ℝ)(c:originalFullSeedComponent851 sites r):ℕ:=
  (nativeOwnerSeeds sites r c).card

theorem nativeOwnerMembership (sites:Seed→Finset X)(r:ℝ)(c:originalFullSeedComponent851 sites r)(s:Seed):
    s∈nativeOwnerSeeds sites r c ↔ originalFullSeedOwner851 sites r s=c:=by
  classical simp [nativeOwnerSeeds]

end XuGap.ActualSeedOwnerCardinality851

namespace XuGap.ActualInnerOwnerRefinement851
open XuGap.NativeSchwartz XuGap.ActualSeedOwnerCardinality851
variable {X Seed:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (ActualInnerComponent sites r):=Classical.decEq _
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

end XuGap.ActualInnerOwnerRefinement851

namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
variable {m:ℕ}[NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

def actualOldNativeReverseLikelihoodAnchors432(l:ActualOldNativeReverseLikelihoodKey432 m):Finset (NativeSite m):=
  match l.2 with
  | none=>{l.1}
  | some μ=>{l.1,toNativeSite (advance (fromNativeSite l.1) μ)}

def actualOldNativeGeneratedLikelihoodRows432 {Seed:Type}[Fintype Seed]
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(C:originalFullSeedComponent851 sites r):Finset (ActualOldNativeReverseLikelihoodKey432 m):=
  originalFullMandatoryQueries851 sites r (fun _=>.likelihood) actualOldNativeReverseLikelihoodAnchors432 C
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite m))(r:ℝ)(A:ActualInnerComponent sites r)
variable (C:originalFullSeedComponent851 sites r)

theorem actualOldNativeLocalH1OwnSite432(hr:0≤r)(hA:A∈actualInnerOwnersOfFull sites r C)
    (x:NativeSite m)(y:Site m)(hx:actualInnerMask sites r A x=true)
    (s:Seed)(z:NativeSite m)(hz:z∈sites s)(hy:dist (toNativeSite y) z≤r)
    (hxy:dist x (toNativeSite y)≤497*r):
    (toNativeSite y,none)∈actualOldNativeGeneratedLikelihoodRows432 sites r C:=by
  classical
  obtain ⟨v,hv,w,hw,hxw⟩:=(actualInnerMaskMem sites r A x).mp hx
  have hvC:originalFullSeedOwner851 sites r v=C:=by
    apply (nativeOwnerMembership sites r C v).mp
    have hm:v∈actualInnerSeeds sites r A:=by simp [actualInnerSeeds,hv]
    rw [←actualInnerFiberInFull sites r hr C A hA] at hm
    exact (Finset.mem_filter.mp hm).1
  have hd:dist w z≤500*r:=by
    linarith [dist_triangle w x z,dist_triangle x (toNativeSite y) z,dist_comm w x]
  have hjoin:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r v:=by
    by_cases he:s=v
    · rw [he]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      have h1:z∈originalFullSeedHalo851 sites r s:=by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,by simp;positivity⟩
      have h2:z∈originalFullSeedHalo851 sites r v:=by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,by rw [dist_comm];exact hd⟩
      exact ⟨he,fun h=>(Finset.disjoint_left.mp h) h1 h2⟩
  unfold actualOldNativeGeneratedLikelihoodRows432
  apply (originalFullMandatoryQueryMem851 sites r _ _ _ _).mpr
  exact ⟨s,hjoin.trans hvC,toNativeSite y,by simp [actualOldNativeReverseLikelihoodAnchors432],
    z,hz,by simpa [OriginalShortMandatoryKind851.radius] using hy⟩

end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeLocalH1OwnSite432
