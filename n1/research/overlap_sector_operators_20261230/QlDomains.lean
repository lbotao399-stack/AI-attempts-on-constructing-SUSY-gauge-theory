import QlApprox

/-!
# Mutual Hilbert adjointness after taking both graph closures
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A C : Module.End ℂ T.U.smooth}

theorem closable (s : Seed T) (r : Row T A) (e : Dual T A C) :
    (op T C).IsClosable := ⟨_,graph_eq s r e⟩

theorem adjoint (s : Seed T) (r : Row T A) (a : Row T C) (e : Dual T A C) :
    (op T A).closure.adjoint = (op T C).closure := by
  rw [adj_closure _ (op_dense s A) (closable s a e.symm)]
  apply LinearPMap.eq_of_eq_graph
  rw [← (closable s r e).graph_closure_eq_closure_graph,graph_eq s r e]

theorem domains : DomainClaim := by
  intro T s d a
  have e := dual_row d a
  have j := direct d a
  have k := (dotted d a).neg
  have p := closable s k e.symm
  have q := closable s j e
  exact ⟨p,q,p.closure_isClosed,q.closure_isClosed,
    adjoint s j k e,adjoint s k j e.symm⟩

#print axioms ChargeLift.closable
#print axioms ChargeLift.adjoint
#print axioms ChargeLift.domains
end ChargeLift
