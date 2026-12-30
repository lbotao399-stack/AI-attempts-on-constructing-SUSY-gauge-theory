import QlPair
import QlIdentify

/-!
# Close the smoothed pair using one common approximate identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A C : Module.End ℂ T.U.smooth}

theorem pair_mem (s : Seed T) (r : Row T A) (e : Dual T A C) {p : T.H × T.H}
    (h : WeakPair T A p) : p ∈ (op T C).graph.topologicalClosure := by
  refine Metric.mem_closure_iff.mpr fun ε k => ?_
  let z : Bool → T.H := fun i => if i then p.1 else p.2
  obtain ⟨f,m⟩ := LocalCore.simultaneous T.U z ε k
  let v : T.U.smooth := ⟨_,Band.smear_mem_smooth T.U f p.1⟩
  refine ⟨_,op_mem C v,?_⟩
  have b : (C v : T.H) = Band.smear T.U f p.2 := smooth_pair s r e p h f
  rw [Prod.dist_eq,max_lt_iff]
  change dist p.1 (Band.smear T.U f p.1) < ε ∧ dist p.2 (C v : T.H) < ε
  rw [b]
  exact ⟨(dist_pi_lt_iff k).mp m true,(dist_pi_lt_iff k).mp m false⟩

theorem pair_of_mem (s : Seed T) {p : T.H × T.H} (m : p ∈ (op T A).adjoint.graph) :
    WeakPair T A p := by
  intro v _
  have h := (adj_graph _ (op_dense s A) p).mp m _ (op_mem A v)
  change ⟪p.2,(v : T.H)⟫_ℂ = ⟪p.1,(A v : T.H)⟫_ℂ at h
  simpa only [inner_conj_symm] using congrArg conj h

theorem graph_eq (s : Seed T) (r : Row T A) (e : Dual T A C) :
    (op T C).graph.topologicalClosure = (op T A).adjoint.graph :=
  le_antisymm (adj_of_graph s e) (fun _ m => pair_mem s r e (pair_of_mem s m))

#print axioms ChargeLift.pair_mem
#print axioms ChargeLift.pair_of_mem
#print axioms ChargeLift.graph_eq
end ChargeLift
