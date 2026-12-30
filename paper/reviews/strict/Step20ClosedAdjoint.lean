import Step20ClosedGraph

namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
set_option simprocs false

/-- The weak adjoint relation extends to the closures of both graphs.
The proof uses separate actual graph sequences and joint inner
continuity; it does not assert that the closed adjoint is the full
unbounded Hilbert-space adjoint. -/
theorem adjoint_closed_graphs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (D E : H →ₗ.[ℂ] H)
    (adj : ∀ (x : D.domain) (y : E.domain), ⟪D x,(y:H)⟫_ℂ = ⟪(x:H),E y⟫_ℂ)
    {x x' y y' : H}
    (hx : (x,x') ∈ D.graph.topologicalClosure)
    (hy : (y,y') ∈ E.graph.topologicalClosure) :
    ⟪x',y⟫_ℂ = ⟪x,y'⟫_ℂ := by
  have hxc : (x,x') ∈ closure (D.graph : Set (H × H)) := hx
  have hyc : (y,y') ∈ closure (E.graph : Set (H × H)) := hy
  obtain ⟨u,hu,ut⟩ := mem_closure_iff_seq_limit.mp hxc
  obtain ⟨v,hv,vt⟩ := mem_closure_iff_seq_limit.mp hyc
  have hm (n : ℕ) := D.mem_graph_iff.mp (hu n)
  have hn (n : ℕ) := E.mem_graph_iff.mp (hv n)
  choose a ha ha' using hm
  choose b hb hb' using hn
  have he (n : ℕ) : ⟪(u n).2,(v n).1⟫_ℂ = ⟪(u n).1,(v n).2⟫_ℂ := by
    simpa only [ha,ha',hb,hb'] using adj (a n) (b n)
  have uf : Tendsto (fun n => (u n).1) atTop (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.comp ut
  have us : Tendsto (fun n => (u n).2) atTop (𝓝 x') :=
    continuous_snd.continuousAt.tendsto.comp ut
  have vf : Tendsto (fun n => (v n).1) atTop (𝓝 y) :=
    continuous_fst.continuousAt.tendsto.comp vt
  have vs : Tendsto (fun n => (v n).2) atTop (𝓝 y') :=
    continuous_snd.continuousAt.tendsto.comp vt
  have e : Tendsto (fun n => ⟪(u n).2,(v n).1⟫_ℂ) atTop (𝓝 ⟪x',y⟫_ℂ) := us.inner vf
  rw [funext he] at e
  have e' : Tendsto (fun n => ⟪(u n).1,(v n).2⟫_ℂ) atTop (𝓝 ⟪x,y'⟫_ℂ) := uf.inner vs
  exact tendsto_nhds_unique e e'

/-- The actual closed momentum graph remains symmetric. -/
theorem actual_closed_momentum_symmetric {T : QuantumTheory} (h : IsWightman T)
    (b : Space) :
    let D : T.H →ₗ.[ℂ] T.H := ⟨T.domain,directionalMomentumLinear h b⟩
    ∃ C : T.H →ₗ.[ℂ] T.H, D ≤ C ∧ C.graph = D.graph.topologicalClosure ∧
      IsClosed (C.graph : Set (T.H × T.H)) ∧
      ∀ x y : C.domain, ⟪C x,(y:T.H)⟫_ℂ = ⟪(x:T.H),C y⟫_ℂ := by
  intro D
  obtain ⟨C,hDC,hg,hc⟩ := actual_momentum_closedGraph h b
  refine ⟨C,hDC,hg,hc,?_⟩
  intro x y
  have hx := C.mem_graph x
  have hy := C.mem_graph y
  rw [hg] at hx hy
  exact adjoint_closed_graphs D D (actual_directionalMomentum_symmetric h b) hx hy

end
end Paper
#print axioms Paper.adjoint_closed_graphs
#print axioms Paper.actual_closed_momentum_symmetric
