import CoreBump
import CoreGraph

/-!
# One local vector for an arbitrary finite family of momentum polynomials
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

theorem joint : Joint := by
  intro H _ _ _ U W s d ι _ A a v ε hε
  let K := W.map (evaluate U A)
  have c : evaluate U A v ∈ K.topologicalClosure := by
    have j : evaluate U A v ∈ closure (K.topologicalClosure : Set (ι → H)) := by
      refine Metric.mem_closure_iff.mpr fun r hr => ?_
      obtain ⟨f,e⟩ := simultaneous U (evaluate U A v) r hr
      exact ⟨_,smoothed U W s d A a v f,e⟩
    rwa [(K.isClosed_topologicalClosure).closure_eq] at j
  change evaluate U A v ∈ closure (K : Set (ι → H)) at c
  obtain ⟨_,⟨w,hw,rfl⟩,e⟩ := Metric.mem_closure_iff.mp c ε hε
  refine ⟨w,hw,fun i => ?_⟩
  rw [dist_eq_norm,← map_sub] at e
  exact (pi_norm_lt_iff hε).mp e i

#print axioms LocalCore.joint
end LocalCore
