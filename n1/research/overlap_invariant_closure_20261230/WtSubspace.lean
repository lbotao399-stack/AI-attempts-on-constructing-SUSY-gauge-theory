import WtResolution
import WtRange
import WtFixed

/-!
# The matrix entries of the orbit projection have invariant initial and final subspaces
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

theorem entries_supported (s : Seed T) (a : Graded T) (x : Tuple T.H n)
    [CompleteSpace (Tuple T.H n)] (K : Submodule ℂ (Tuple T.H n))
    [K.HasOrthogonalProjection] (p : K = (orbit T (proj T) x).topologicalClosure)
    (i j : Fin n) : Supported T (block (orth K) i j) := by
  have h (l m : Fin n) (v : T.H) : Fixed T (block (orth K) l m v) := by
    rw [block_apply]
    apply fixed_orbit s a x
    rw [← p]
    exact orth_mem _ _
  exact ⟨h i j,by rw [block_star,orth_star]; exact h j i⟩

#print axioms InvariantClosure.entries_supported
end InvariantClosure
