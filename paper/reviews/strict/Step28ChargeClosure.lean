import Step20ClosedAdjoint

namespace Paper
open Filter
open scoped InnerProductSpace Topology
noncomputable section
set_option simprocs false

/-- A densely defined actual operator with an adjoint defined on the
same dense domain satisfies the sequential zero-graph criterion. -/
theorem actual_adj_pair_zero_seq {T : QuantumTheory} (h : IsWightman T)
    (A B : T.domain →ₗ[ℂ] T.H)
    (adj : ∀ x y : T.domain, ⟪A x,(y:T.H)⟫_ℂ = ⟪(x:T.H),B y⟫_ℂ)
    (f : ℕ → T.domain) (v : T.H)
    (hf : Tendsto (fun n => (f n:T.H)) atTop (𝓝 0))
    (hg : Tendsto (fun n => A (f n)) atTop (𝓝 v)) : v = 0 := by
  have hor (χ : T.domain) : ⟪v,(χ:T.H)⟫_ℂ = 0 := by
    have h1 : Tendsto (fun n => ⟪A (f n),(χ:T.H)⟫_ℂ)
        atTop (𝓝 ⟪v,(χ:T.H)⟫_ℂ) := hg.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ⟪(f n:T.H),B χ⟫_ℂ) atTop (𝓝 0) := by
      simpa only [inner_zero_left] using hf.inner (tendsto_const_nhds (x := B χ))
    rw [funext (fun n => adj (f n) χ)] at h1
    exact tendsto_nhds_unique h1 h2
  let S : Set T.H := {χ | ⟪v,χ⟫_ℂ = 0}
  have hs : IsClosed S := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have sub : (T.domain : Set T.H) ⊆ S := fun χ hχ => hor ⟨χ,hχ⟩
  have full := closure_minimal sub hs
  rw [(actual_domain_dense h).closure_eq] at full
  exact inner_self_eq_zero.mp (full (Set.mem_univ v))

/-- The literal supercharge and its displayed adjoint both admit exact
closed graph extensions. Their adjoint relation persists between the
closed domains. This does not assume or prove equality to the maximal
Hilbert adjoint. -/
theorem actual_supercharges_closed {T : QuantumTheory} (h : IsWightman T)
    (S : Supersymmetry T) (α : Fin 2) :
    let D : T.H →ₗ.[ℂ] T.H := ⟨T.domain,S.Q α⟩
    let E : T.H →ₗ.[ℂ] T.H := ⟨T.domain,S.Qstar α⟩
    ∃ C F : T.H →ₗ.[ℂ] T.H, D ≤ C ∧ E ≤ F ∧
      C.graph = D.graph.topologicalClosure ∧ F.graph = E.graph.topologicalClosure ∧
      IsClosed (C.graph : Set (T.H × T.H)) ∧ IsClosed (F.graph : Set (T.H × T.H)) ∧
      ∀ x : F.domain, ∀ y : C.domain,
        ⟪F x,(y:T.H)⟫_ℂ = ⟪(x:T.H),C y⟫_ℂ := by
  intro D E
  have a (x y : T.domain) : ⟪S.Q α x,(y:T.H)⟫_ℂ = ⟪(x:T.H),S.Qstar α y⟫_ℂ := by
    have e := congrArg star (S.adjoint α y x)
    change (starRingEnd ℂ) ⟪S.Qstar α y,(x:T.H)⟫_ℂ =
      (starRingEnd ℂ) ⟪(y:T.H),S.Q α x⟫_ℂ at e
    rw [inner_conj_symm,inner_conj_symm] at e
    exact e.symm
  obtain ⟨C,hC,gC,cC⟩ := closedGraph_of_zero_seq D (actual_adj_pair_zero_seq h (S.Q α) (S.Qstar α) a)
  obtain ⟨F,hF,gF,cF⟩ := closedGraph_of_zero_seq E (actual_adj_pair_zero_seq h (S.Qstar α) (S.Q α) (S.adjoint α))
  refine ⟨C,F,hC,hF,gC,gF,cC,cF,?_⟩
  intro x y
  have hx := F.mem_graph x
  have hy := C.mem_graph y
  rw [gF] at hx
  rw [gC] at hy
  exact adjoint_closed_graphs E D (S.adjoint α) hx hy

end
end Paper
#print axioms Paper.actual_adj_pair_zero_seq
#print axioms Paper.actual_supercharges_closed
