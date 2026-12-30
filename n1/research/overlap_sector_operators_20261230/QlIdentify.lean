import QlAdjoint
import QlBasic
import QlRows

/-!
# The adjoint graph contains the closure of the formal adjoint graph
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A C : Module.End ℂ T.U.smooth}

theorem adj_of_graph (s : Seed T) (e : Dual T A C) :
    (op T C).graph.topologicalClosure ≤ (op T A).adjoint.graph := by
  intro p h
  refine (adj_graph _ (op_dense s A) p).mpr ?_
  intro q m
  obtain ⟨v,rfl⟩ := op_cases q m
  have k : IsClosed {z : T.H × T.H | ⟪z.2,(v : T.H)⟫_ℂ = ⟪z.1,(A v : T.H)⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := ((op T C).graph : Set (T.H × T.H))) ?_ k h
  intro z b
  obtain ⟨w,rfl⟩ := op_cases z b
  exact (e v w).symm

#print axioms ChargeLift.adj_of_graph
end ChargeLift
