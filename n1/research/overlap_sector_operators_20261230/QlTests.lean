import QlApprox
import QlCriterion

/-!
# The full graph can be tested against compact local vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A C : Module.End ℂ T.U.smooth}

theorem test_iff (s : Seed T) (r : Row T A) (e : Dual T A C) (p : T.H × T.H) :
    p ∈ (op T A).adjoint.graph ↔ WeakPair T A p := by
  refine ⟨pair_of_mem s,fun h => ?_⟩
  rw [← graph_eq s r e]
  exact pair_mem s r e h

theorem test : TestClaim := by
  intro T s d a _ u w
  have e := dual_row d a
  have j := direct d a
  have k := (dotted d a).neg
  have p : (op T (T.Q a)).IsClosable := ⟨_,graph_eq s k e.symm⟩
  rw [adj_closure _ (op_dense s _) p,← p.graph_closure_eq_closure_graph,
    graph_eq s k e.symm,test_iff s k e.symm,test_iff s j e]
  simp only [WeakPair,LinearMap.neg_apply,Submodule.coe_neg,inner_neg_left,and_self]

#print axioms ChargeLift.test_iff
#print axioms ChargeLift.test
end ChargeLift
