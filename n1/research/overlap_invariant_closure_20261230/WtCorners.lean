import WtStmt
import VcEnd

/-!
# Every compressed polynomial is a supported intertwiner
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {E : T.H → T.U.smooth} {z y : T.H →L[ℂ] T.H}

theorem zero_corner (T : Theory) : Corner T 0 := by
  refine ⟨?_,?_,?_⟩
  · intro v x
    exact map_zero _
  · rw [map_zero]
    intro v x
    exact map_zero _
  · intro A p D r d v w hv hw
    simp

theorem add_corner (k : Corner T z) (l : Corner T y) : Corner T (z+y) := by
  refine ⟨?_,?_,?_⟩
  · intro v x
    rw [ContinuousLinearMap.add_apply,map_add,k.1 v,l.1 v]
  · intro v x
    rw [map_add,ContinuousLinearMap.add_apply,map_add,k.2.1 v,l.2.1 v]
  · intro A p D r d v w hv hw
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_right,
      inner_add_right,k.2.2 A p D r d v w hv hw,l.2.2 A p D r d v w hv hw]

theorem poly_corner (s : Seed T) (a : Graded T) (p : Projection T E) (h : Poly T E z) :
    Corner T z := by
  refine h (Corner T) (zero_corner T) ?_ (fun _ _ => add_corner) (fun c _ g => smul_corner g c)
    (fun _ _ => compose)
  rintro x ⟨A,r,f⟩
  obtain ⟨b,k,g⟩ := bounded_compression s a E p A r
  have e : x = b := ContinuousLinearMap.ext fun v => (f v).trans (g v).symm
  exact e.symm ▸ k

#print axioms InvariantClosure.zero_corner
#print axioms InvariantClosure.add_corner
#print axioms InvariantClosure.poly_corner
end InvariantClosure
