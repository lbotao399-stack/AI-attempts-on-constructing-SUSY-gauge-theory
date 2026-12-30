import WtBlock
import WtAction
import WtSubspace

/-!
# Each matrix entry intertwines every compression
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

theorem entries (s : Seed T) (a : Graded T) (x : Tuple T.H n)
    [CompleteSpace (Tuple T.H n)] [(cyc T x).HasOrthogonalProjection]
    (i j : Fin n) : Corner T (block (orth (cyc T x)) i j) := by
  refine (generators s _ (canonical T) _).mpr
    ⟨entries_supported s a x (cyc T x) rfl i j,?_⟩
  intro A p v
  obtain ⟨D,_,d⟩ := dual s p
  have c : Gen T (proj T) (compOp d) := ⟨A,p,comp_apply d⟩
  exact to_block (reduce_gen s x c) i j v

#print axioms InvariantClosure.entries
end InvariantClosure
