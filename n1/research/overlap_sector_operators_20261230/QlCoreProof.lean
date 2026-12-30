import QlLocal
import QlQuotient
import QlAnnihilator
import QlDomains

/-!
# The compact span is a graph core by duality and smoothing
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A C : Module.End ℂ T.U.smooth}

theorem core (s : Seed T) (r : Row T A) (k : Row T C) (e : Dual T A C) :
    (op T A).closure.HasCore (spanIn T) := by
  let F := (op T A).closure
  let G := F.domRestrict (spanIn T)
  have c : F.IsClosed := (closable s k e.symm).closure_isClosed
  have g : G.IsClosable := c.isClosable.leIsClosable LinearPMap.domRestrict_le
  refine ⟨span_le A,LinearPMap.eq_of_eq_graph ?_⟩
  rw [← g.graph_closure_eq_closure_graph]
  refine le_antisymm
    (G.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) c) ?_
  rw [← (closable s k e.symm).graph_closure_eq_closure_graph]
  apply Submodule.topologicalClosure_minimal _ _ G.graph.isClosed_topologicalClosure
  intro p t
  obtain ⟨v,rfl⟩ := op_cases p t
  by_contra h
  obtain ⟨u,w,j,b⟩ := detect _ G.graph.isClosed_topologicalClosure h
  exact b (annihilate s r e u w
    (fun x m => j _ (G.graph.le_topologicalClosure (local_graph A m))) v)

#print axioms ChargeLift.core
end ChargeLift
