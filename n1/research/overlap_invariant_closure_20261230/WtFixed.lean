import WtOrbit
import WtCorners

/-!
# Every coordinate of the closed orbit is invariant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {n : ℕ}

theorem fixed_orbit (s : Seed T) (a : Graded T) (x v : Tuple T.H n)
    (m : v ∈ (orbit T (proj T) x).topologicalClosure) (i : Fin n) : Fixed T (v i) := by
  let K := orbit T (proj T) x
  let Z := {y : Tuple T.H n | project T (ev i y) = ev i y}
  have hz : IsClosed Z := isClosed_eq ((project T).continuous.comp (ev i).continuous)
    (ev i).continuous
  have h : (K : Set (Tuple T.H n)) ⊆ Z := by
    rintro _ ⟨A,r,rfl⟩
    exact self ((poly_corner s a (canonical T) r).1 (x i))
  have q : (proj T (v i) : T.H) = v i := closure_minimal h hz m
  exact q ▸ fixed_proj (T := T) (v i)

#print axioms InvariantClosure.fixed_orbit
end InvariantClosure
