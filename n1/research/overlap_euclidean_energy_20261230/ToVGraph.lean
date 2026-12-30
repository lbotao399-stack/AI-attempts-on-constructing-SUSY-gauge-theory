import CoreEnergy

/-! A stable space approximates every smooth vector in its own norm closure
in the graph norms of arbitrary finitely many momentum polynomials. -/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Filter Topology MeasureTheory
open GoT GoT.Theory LocalCore
namespace EuclideanTotal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

open Band

theorem smeared (U : PoincareRep H) (W : Submodule ℂ U.smooth) (s : Stable U W)
    (A : ι → Module.End ℂ U.smooth) (a : ∀ i, A i ∈ Algebra.adjoin ℂ (Set.range U.P))
    (v : U.smooth) (hv : (v : H) ∈ (W.map U.smooth.subtype).topologicalClosure) (f : Test) :
    (fun i => smear U f (A i v)) ∈ (W.map (evaluate U A)).topologicalClosure := by
  choose g e using fun i => push U (A i) (a i) f
  let S := fun y : H => fun i => smear U (g i) y
  have c : Continuous S := continuous_pi fun i => (smear U (g i)).continuous
  have q (w : U.smooth) : S w = fun i => smear U f (A i w) := funext fun i => (e i w).symm
  rw [← q v]
  apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage c) hv
  rintro _ ⟨w,hw,rfl⟩
  change S (w : H) ∈ (W.map (evaluate U A)).topologicalClosure
  rw [q]
  exact LocalCore.orbit U W s A a w hw f

theorem relative (U : PoincareRep H) (W : Submodule ℂ U.smooth) (s : Stable U W)
    (A : ι → Module.End ℂ U.smooth) (a : ∀ i, A i ∈ Algebra.adjoin ℂ (Set.range U.P))
    (v : U.smooth) (hv : (v : H) ∈ (W.map U.smooth.subtype).topologicalClosure)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w ∈ W, ∀ i, ‖(A i (v-w) : H)‖ < ε := by
  let K := W.map (evaluate U A)
  have c : evaluate U A v ∈ K.topologicalClosure := by
    have j : evaluate U A v ∈ closure (K.topologicalClosure : Set (ι → H)) := by
      refine Metric.mem_closure_iff.mpr fun r hr => ?_
      obtain ⟨f,e⟩ := simultaneous U (evaluate U A v) r hr
      exact ⟨_,smeared U W s A a v hv f,e⟩
    rwa [K.isClosed_topologicalClosure.closure_eq] at j
  change evaluate U A v ∈ closure (K : Set (ι → H)) at c
  obtain ⟨_,⟨w,hw,rfl⟩,e⟩ := Metric.mem_closure_iff.mp c ε hε
  refine ⟨w,hw,fun i => ?_⟩
  rw [dist_eq_norm,← map_sub] at e
  exact (pi_norm_lt_iff hε).mp e i

#print axioms EuclideanTotal.smeared
#print axioms EuclideanTotal.relative
end EuclideanTotal
