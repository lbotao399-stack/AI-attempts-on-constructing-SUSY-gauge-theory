import ToVPacket

/-! Norm totality from either version of the positive-time reconstruction input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues
namespace EuclideanTotal

theorem points_of_bound : WeakPointsClaim := by
  intro T r b B D j dense
  refine dense_total dense ?_
  rintro y (h | ⟨n,V,x,p,q⟩)
  · exact h.symm ▸ vacuum T
  exact point_mem r b j p q

theorem points : PointsClaim := by
  intro T r b
  exact points_of_bound r (reduce_bound b)

theorem from_bound : BoundClaim := by
  intro T r b I E dense q
  obtain ⟨B,D,a,h⟩ := q
  refine dense_total dense ?_
  rintro _ ⟨i,rfl⟩
  suffices Submodule.span ℂ (insert (T.Ω : T.H) {y | Packet B D y}) ≤ space T from this (h i)
  apply Submodule.span_le.mpr
  rintro y (e|v)
  · exact e.symm ▸ vacuum T
  exact packet_mem r b a v

theorem total : TotalClaim := by
  intro T r b
  exact from_bound r (reduce_bound b)

#print axioms EuclideanTotal.points_of_bound
#print axioms EuclideanTotal.points
#print axioms EuclideanTotal.from_bound
#print axioms EuclideanTotal.total
end EuclideanTotal
