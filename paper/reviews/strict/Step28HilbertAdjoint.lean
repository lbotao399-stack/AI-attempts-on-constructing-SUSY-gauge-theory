import Step28ChargeUniqueness
import Mathlib.Analysis.InnerProductSpace.LinearPMap

namespace Paper
open Filter
open scoped Topology InnerProductSpace
noncomputable section
set_option simprocs false

/-- The actual Q/Qstar are restrictions of the true Hilbert adjoints,
with the maximal adjoints closed. They need not equal the maximal
adjoints on the initially chosen domain. -/
theorem actual_supercharge_hilbertAdjoint {T : QuantumTheory}
    (h : IsWightman T) (S : Supersymmetry T) (α : Fin 2) :
    let D : T.H →ₗ.[ℂ] T.H := ⟨T.domain,S.Q α⟩
    let E : T.H →ₗ.[ℂ] T.H := ⟨T.domain,S.Qstar α⟩
    D ≤ E.adjoint ∧ E ≤ D.adjoint ∧ D.adjoint.IsClosed ∧ E.adjoint.IsClosed := by
  intro D E
  have hd : Dense (D.domain : Set T.H) := actual_domain_dense h
  have he : Dense (E.domain : Set T.H) := actual_domain_dense h
  have adj : E.IsFormalAdjoint D := S.adjoint α
  exact ⟨adj.le_adjoint he,adj.symm.le_adjoint hd,
    LinearPMap.adjoint_isClosed hd, LinearPMap.adjoint_isClosed he⟩

/-- The actual closed symmetric directional momentum is included in
its Hilbert adjoint. This is not essential self-adjointness. -/
theorem actual_closed_momentum_hilbertAdjoint {T : QuantumTheory}
    (h : IsWightman T) (b : Space) :
    let D : T.H →ₗ.[ℂ] T.H := ⟨T.domain,directionalMomentumLinear h b⟩
    ∃ C : T.H →ₗ.[ℂ] T.H, D ≤ C ∧
      C.graph = D.graph.topologicalClosure ∧ C.IsClosed ∧
      C ≤ C.adjoint ∧ C.adjoint.IsClosed := by
  intro D
  obtain ⟨C,hDC,hg,hc,hs⟩ := actual_closed_momentum_symmetric h b
  have hd : Dense (D.domain : Set T.H) := actual_domain_dense h
  have hsub : (D.domain : Set T.H) ⊆ (C.domain : Set T.H) := hDC.1
  have hC : Dense (C.domain : Set T.H) := hd.mono hsub
  have adj : C.IsFormalAdjoint C := hs
  exact ⟨C,hDC,hg,hc,adj.le_adjoint hC,LinearPMap.adjoint_isClosed hC⟩

end
end Paper
#print axioms Paper.actual_supercharge_hilbertAdjoint
#print axioms Paper.actual_closed_momentum_hilbertAdjoint
