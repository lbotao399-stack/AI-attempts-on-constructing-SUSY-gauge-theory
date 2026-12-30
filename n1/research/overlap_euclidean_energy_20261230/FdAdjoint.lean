import FdClaim
import GoT.Lib.Deriv
import QlAdjoint

/-!
# The closed Hilbert adjoint contains the closure of its formal partner
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem closed_adjoint (F : LinearPMap ℂ H H) (d : Dense (F.domain : Set H)) :
    F.adjoint.IsClosed := by
  change IsClosed (F.adjoint.graph : Set (H × H))
  apply isClosed_of_closure_subset
  intro p h
  refine (ChargeLift.adj_graph F d p).mpr ?_
  intro q m
  have a : IsClosed {z : H × H | ⟪z.2,q.1⟫_ℂ = ⟪z.1,q.2⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (s := (F.adjoint.graph : Set (H × H)))
    (fun z k => (ChargeLift.adj_graph F d z).mp k q m) a h

theorem inclusion {A B : LinearPMap ℂ H H} (d : Dense (A.domain : Set H))
    (e : A.IsFormalAdjoint B) : B.IsClosable ∧ B.closure ≤ A.adjoint := by
  have c := closed_adjoint A d
  have r : B ≤ A.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint d e
  have t := c.isClosable.leIsClosable r
  refine ⟨t,LinearPMap.le_of_le_graph ?_⟩
  rw [← t.graph_closure_eq_closure_graph]
  exact B.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le r) c

theorem formal (a : Adjoints T) (V : T.L) {f g : Test} (k : ∀ x, g x = conj (f x)) :
    (op T V f).IsFormalAdjoint (op T (T.star V) g) := by
  apply LinearPMap.IsFormalAdjoint.symm
  intro w v
  exact (a V f g k v w).symm

theorem closable (d : Dense (T.U.smooth : Set T.H)) (a : Adjoints T) (V : T.L) (f : Test) :
    (op T V f).IsClosable :=
  (inclusion d (formal a V (Deriv.cj_apply f)).symm).1

#print axioms FieldReconstruction.closed_adjoint
#print axioms FieldReconstruction.inclusion
#print axioms FieldReconstruction.formal
#print axioms FieldReconstruction.closable
end FieldReconstruction
