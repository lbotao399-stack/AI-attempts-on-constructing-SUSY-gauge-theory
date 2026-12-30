import WtRange
import WtAmp

/-!
# An invariant closed subspace for a generator and its adjoint reduces its diagonal action
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n : ℕ}

theorem reduce_diag (K : Submodule ℂ (Tuple H n)) [K.HasOrthogonalProjection]
    (A : H →L[ℂ] H) (h : ∀ v ∈ K, diag n A v ∈ K)
    (k : ∀ v ∈ K, diag n A.adjoint v ∈ K) (x : Tuple H n) :
    orth K (diag n A x) = diag n A (orth K x) := by
  apply orth_eq K (orth_mem _ _) (h _ (orth_mem _ _))
  intro v hv
  rw [orth_pair K hv,diag_adj,diag_adj,orth_pair K (k v hv)]

#print axioms InvariantClosure.reduce_diag
end InvariantClosure
