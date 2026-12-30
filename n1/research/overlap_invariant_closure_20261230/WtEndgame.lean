import WtComplete
import WtAction
import WtBlock

/-!
# The supported bicommutant lies in the closed finite orbit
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
variable {n : ℕ}

theorem in_orbit (s : Seed T) (a : Graded T) (k : Corner T z)
    (x : Tuple T.H n) [CompleteSpace (Tuple T.H n)] [(cyc T x).HasOrthogonalProjection]
    (h : ∀ i j, Corner T (block (orth (cyc T x)) i j)) :
    diag n z x ∈ cyc T x := by
  have c := of_block (F := orth (cyc T x)) (A := z)
    (fun i j => ((maximal s a z).mp k).2 _ (h i j)) (diag n (project T) x)
  rw [orth_fixes (cyc T x) (unit_mem T x),cut_unit k] at c
  exact c.symm ▸ orth_mem (cyc T x) (diag n z x)

theorem has_projection (T : Theory) {n : ℕ} (x : Tuple T.H n) :
    (cyc T x).HasOrthogonalProjection := by
  letI := tuple_complete T.H n
  letI : CompleteSpace (cyc T x) :=
    (orbit T (proj T) x).isClosed_topologicalClosure.completeSpace_coe
  infer_instance

#print axioms InvariantClosure.in_orbit
#print axioms InvariantClosure.has_projection
end InvariantClosure
