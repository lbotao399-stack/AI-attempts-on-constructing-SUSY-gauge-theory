import WtIdentity
import WtOrbit
import WtReduce

/-!
# Commutation of the finite orbit projection with each generator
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

def cyc (T : Theory) (x : Tuple T.H n) : Submodule ℂ (Tuple T.H n) :=
  (orbit T (proj T) x).topologicalClosure

theorem reduce_gen (s : Seed T) (x : Tuple T.H n) [(cyc T x).HasOrthogonalProjection]
    (k : Gen T (proj T) z) (v : Tuple T.H n) :
    orth (cyc T x) (diag n z v) = diag n z (orth (cyc T x) v) :=
  reduce_diag (cyc T x) z (stable (of_gen k) x) (stable (of_gen (gen_star s k)) x) v

theorem unit_mem (T : Theory) (x : Tuple T.H n) : diag n (project T) x ∈ cyc T x :=
  (orbit T (proj T) x).le_topologicalClosure ⟨_,poly_unit T,rfl⟩

theorem cut_unit (k : Corner T z) (x : Tuple T.H n) :
    diag n z (diag n (project T) x) = diag n z x :=
  PiLp.ext fun i => trim k (x i)

#print axioms InvariantClosure.cyc
#print axioms InvariantClosure.reduce_gen
#print axioms InvariantClosure.unit_mem
#print axioms InvariantClosure.cut_unit
end InvariantClosure
