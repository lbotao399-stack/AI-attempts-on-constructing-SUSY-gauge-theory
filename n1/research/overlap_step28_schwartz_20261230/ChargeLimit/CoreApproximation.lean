import ChargeLimit.CoreGraph

/-! Transfer a relative graph bound from words to a
generator domain. Only convergence in the graph norm
of the controlling operator is used. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}

namespace Linked

theorem approximate (h : Linked C A u v) :
    ∃ f : ℕ → D, Tendsto (fun n => C.eval (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => C.eval (A (f n))) atTop (𝓝 v) := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp
    (show (u,v) ∈ closure ((C.op A).graph : Set (C.H × C.H)) from h)
  choose z hz using fun n => (C.op A).mem_graph_iff'.mp (hs n)
  refine ⟨fun n => C.lift (z n),ht.fst_nhds.congr' ?_,ht.snd_nhds.congr' ?_⟩
  · exact Eventually.of_forall fun n => (congrArg Prod.fst (hz n)).symm.trans
      (C.eval_back (z n)).symm
  · exact Eventually.of_forall fun n => (congrArg Prod.snd (hz n)).symm

theorem of_limit (f : ℕ → D) (h : Paired G S A B) (w : ShiftLaw G S)
    (hu : Tendsto (fun n => C.eval (f n)) atTop (𝓝 u))
    (hv : Tendsto (fun n => C.eval (A (f n))) atTop (𝓝 v)) : Linked C A u v := by
  apply (C.op A).graph.isClosed_topologicalClosure.mem_of_tendsto (hu.prodMk_nhds hv)
  refine Eventually.of_forall fun n => (C.op A).graph.le_topologicalClosure ?_
  rw [← h.field w C]
  exact (C.op A).mem_graph (C.vector (f n))

theorem extend (ht : Linked C T u w)
    (h : Paired G S A B) (s : ShiftLaw G S)
    (hr : ∀ x, ‖C.eval (A x)‖ ≤ ‖C.eval x‖ + ‖C.eval (T x)‖) :
    ∃ v, Linked C A u v ∧ ‖v‖ ≤ ‖u‖ + ‖w‖ := by
  obtain ⟨f,hf,hg⟩ := ht.approximate
  have hc : CauchySeq (fun n => C.eval (A (f n))) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨j,hj⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq (ε/2) (half_pos he)
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq (ε/2) (half_pos he)
    refine ⟨max j k,fun n hn m hm => ?_⟩
    have hu := hj n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)
    have hv := hk n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
    have hi := hr (f n - f m)
    simp only [map_sub,← dist_eq_norm] at hi
    exact hi.trans_lt ((add_lt_add hu hv).trans_eq (add_halves ε))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨v,of_limit f h s hf hv,
    le_of_tendsto_of_tendsto' hv.norm (hf.norm.add hg.norm) fun n => hr (f n)⟩

end Linked
end ChargeLimit.Heat
