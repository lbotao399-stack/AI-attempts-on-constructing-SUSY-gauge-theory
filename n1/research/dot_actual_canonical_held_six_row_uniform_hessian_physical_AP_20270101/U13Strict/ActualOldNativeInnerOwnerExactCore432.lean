import ActualOldNativeWeakPhysicalGeometry432
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Dependency-safe exact original inner-owner graph core from
OriginalActualInnerOwnerRefinement851. Names and declaration bodies
unchanged; do not coimport that full original module. Exact p117
geometric component membership follows from actual assigned radius2r
and affected input radius≤r inside the original 20r adjacency. -/
namespace XuGap.ActualInnerOwnerRefinement851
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

def actualInnerMask (sites:Seed→Finset X)(r:ℝ)(A:ActualInnerComponent sites r)(x:X):Bool:=by
  classical
  exact decide (∃ s,actualInnerOwner sites r s=A ∧ ∃ y∈sites s,dist x y≤2*r)

omit [Fintype X] in
theorem actualInnerMaskMem (sites:Seed→Finset X)(r:ℝ)(A:ActualInnerComponent sites r)(x:X):
    actualInnerMask sites r A x=true↔∃ s,actualInnerOwner sites r s=A ∧ ∃ y∈sites s,dist x y≤2*r:=by
  classical simp [actualInnerMask]

theorem actualOldNativeAffectedSeedSameInner432(sites:Seed→Finset X)(r ρ:ℝ)(hr:0≤r)(hρ:ρ≤r)
    (A:ActualInnerComponent sites r)(x:X)(hA:actualInnerMask sites r A x=true)
    (t:Seed)(z:X)(hz:z∈sites t)(hd:dist x z≤ρ):
    actualInnerOwner sites r t=A:=by
  obtain ⟨s,hs,y,hy,hxy⟩:=(actualInnerMaskMem sites r A x).1 hA
  have he:actualInnerOwner sites r t=actualInnerOwner sites r s:=by
    by_cases h:t=s
    · rw [h]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      exact ⟨h,z,hz,y,hy,by linarith [dist_triangle z x y,dist_comm z x]⟩
  exact he.trans hs

end
end XuGap.ActualInnerOwnerRefinement851

namespace XuGap.ActualGeneratedSeedGeometry851
open ActualNativeFaceSelectorBall851 Step17Source.Occupied.Marked
noncomputable section
variable {m:ℕ}[NeZero m]

theorem nativeSupSelf (x:NativeSite m):nativeSupDist x x=0:=by
  classical
  have h:nativeSupDist x x≤0:=by
    apply Nat.find_min' (existsRadius x x)
    refine ⟨fun _=>0,?_,?_⟩
    · funext i; simp [torusShift]
    · intro i; simp
  exact Nat.eq_zero_of_le_zero h

/-- Literal original native coarse metric: same body, using proved
same native sup symmetry and triangle. -/
@[reducible] def nativeCoarseMetric (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m) where
  dist x y:=nativeSupDist x y
  dist_self x:=by rw [nativeSupSelf]; norm_num
  dist_comm x y:=by exact_mod_cast actualOldNativeWeakSupSymm432 x y
  dist_triangle x y z:=by exact_mod_cast actualOldNativeWeakSupTriangle432 x y z

end
end XuGap.ActualGeneratedSeedGeometry851
#print axioms XuGap.ActualInnerOwnerRefinement851.actualOldNativeAffectedSeedSameInner432
#print axioms XuGap.ActualGeneratedSeedGeometry851.nativeCoarseMetric
