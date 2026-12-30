import ToVSHull

/-! The zero-order field bound suffices for both local totality and separability. -/
noncomputable section
open Set TopologicalSpace
open GoT GoT.Theory
namespace EuclideanTotal

theorem small : SmallClaim := by
  intro T r b t fin top
  obtain ⟨s,hs,g⟩ := SectorSeparable.labels fin top
  obtain ⟨_,d,hd,_,h⟩ := SectorSeparable.tests
  apply small_hull hs hd
  intro y
  have closed : IsClosed (hull T s d : Set T.H) := Submodule.isClosed_topologicalClosure _
  refine closure_minimal ?_ closed (t y)
  rintro _ ⟨v,hv,rfl⟩
  exact local_hull r b g h hv

theorem small_consequences : SmallConsequences := by
  intro T r b I E d a
  have t := from_bound r b E d a
  exact ⟨t,LocalCore.cyclic r t,small r b t⟩

#print axioms EuclideanTotal.small
#print axioms EuclideanTotal.small_consequences
end EuclideanTotal
