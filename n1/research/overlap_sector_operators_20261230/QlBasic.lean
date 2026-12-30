import QlDomain
import VcEnd

/-!
# Graph tests and the dense domain of a smooth operator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A : Module.End ℂ T.U.smooth}

theorem op_mem (A : Module.End ℂ T.U.smooth) (v : T.U.smooth) :
    ((v : T.H),(A v : T.H)) ∈ (op T A).graph := (op T A).mem_graph v

theorem op_cases (p : T.H × T.H) (e : p ∈ (op T A).graph) :
    ∃ v : T.U.smooth, ((v : T.H),(A v : T.H)) = p := (op T A).mem_graph_iff'.mp e

theorem op_dense (s : Seed T) (A : Module.End ℂ T.U.smooth) :
    Dense ((op T A).domain : Set T.H) := by
  apply Dense.mono _ s.total
  rintro _ ⟨v,_,rfl⟩
  exact v.2

#print axioms ChargeLift.op_mem
#print axioms ChargeLift.op_cases
#print axioms ChargeLift.op_dense
end ChargeLift
