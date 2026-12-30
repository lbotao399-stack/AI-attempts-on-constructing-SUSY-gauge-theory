import Step19MomentumClosable
import Step20PolynomialAdjoint
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Topology.Sequences

namespace Paper
open Filter
open scoped Topology
noncomputable section
set_option simprocs false

/-- The norm-topological closure of a partial linear graph is again
the graph of a closed partial linear operator if the sequential
zero-graph condition holds. The extension and graph equality are exact. -/
theorem closedGraph_of_zero_seq {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (D : H →ₗ.[ℂ] H)
    (h : ∀ (f : ℕ → D.domain) (v : H),
      Tendsto (fun n => (f n:H)) atTop (𝓝 0) →
      Tendsto (fun n => D (f n)) atTop (𝓝 v) → v = 0) :
    ∃ C : H →ₗ.[ℂ] H, D ≤ C ∧
      C.graph = D.graph.topologicalClosure ∧ IsClosed (C.graph : Set (H × H)) := by
  let G := D.graph.topologicalClosure
  have hz (x : H × H) (hx : x ∈ G) (hx0 : x.1 = 0) : x.2 = 0 := by
    have hx' : x ∈ closure (D.graph : Set (H × H)) := hx
    obtain ⟨s,hs,st⟩ := mem_closure_iff_seq_limit.mp hx'
    have hm (n : ℕ) := (D.mem_graph_iff).mp (hs n)
    choose f hf hg using hm
    have sf : Tendsto (fun n => (s n).1) atTop (𝓝 x.1) :=
      continuous_fst.continuousAt.tendsto.comp st
    have sg : Tendsto (fun n => (s n).2) atTop (𝓝 x.2) :=
      continuous_snd.continuousAt.tendsto.comp st
    have h1 : Tendsto (fun n => (f n:H)) atTop (𝓝 0) := by
      simpa only [hf,hx0] using sf
    have h2 : Tendsto (fun n => D (f n)) atTop (𝓝 x.2) := by
      simpa only [hg] using sg
    exact h f x.2 h1 h2
  let C := G.toLinearPMap
  have e : C.graph = G := Submodule.toLinearPMap_graph_eq G hz
  refine ⟨C, LinearPMap.le_of_le_graph ?_, e, ?_⟩
  · rw [e]
    exact D.graph.le_topologicalClosure
  · rw [e]
    exact D.graph.isClosed_topologicalClosure

/-- The actual author's real directional momentum admits a closed
extension whose graph is exactly the closed graph of its restriction to
the literal common domain. No essential self-adjointness claim. -/
theorem actual_momentum_closedGraph {T : QuantumTheory} (h : IsWightman T) (b : Space) :
    let D : T.H →ₗ.[ℂ] T.H := ⟨T.domain,directionalMomentumLinear h b⟩
    ∃ C : T.H →ₗ.[ℂ] T.H, D ≤ C ∧
      C.graph = D.graph.topologicalClosure ∧ IsClosed (C.graph : Set (T.H × T.H)) := by
  intro D
  apply closedGraph_of_zero_seq D
  intro f v hf hg
  exact actual_directionalMomentum_closable h b f v hf hg

/-- Every actual finite field polynomial has a closed extension whose
graph is exactly the norm-topological closure of the literal polynomial
graph. This is a statement about the whole algebraic field carrier. -/
theorem actual_polynomial_closedGraph {T : QuantumTheory} (h : IsWightman T)
    {n : ℕ} (w : Fin n → FieldWord) (a : Fin n → ℂ) :
    let D : T.H →ₗ.[ℂ] T.H :=
      ⟨T.domain,T.domain.subtype.comp (wordPolynomialLinear T w a)⟩
    ∃ C : T.H →ₗ.[ℂ] T.H, D ≤ C ∧
      C.graph = D.graph.topologicalClosure ∧ IsClosed (C.graph : Set (T.H × T.H)) := by
  intro D
  apply closedGraph_of_zero_seq D
  intro f v hf hg
  have r : (fun n => D (f n)) = fun n => (wordPolynomial T w a (f n):T.H) := by
    funext n
    change ((wordPolynomialLinear T w a (f n):T.domain):T.H) = _
    rw [wordPolynomialLinear_apply]
  rw [r] at hg
  exact actual_polynomial_closable h w a f v hf hg

end
end Paper
#print axioms Paper.closedGraph_of_zero_seq
#print axioms Paper.actual_momentum_closedGraph
#print axioms Paper.actual_polynomial_closedGraph
