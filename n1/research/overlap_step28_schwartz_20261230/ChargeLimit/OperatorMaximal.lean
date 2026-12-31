import ChargeLimit.OperatorHeat

/-! At positive heat the second coordinate of a closed
graph is fixed by the weak pairing. Strong recovery then
proves equality with the maximal adjoint. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}

namespace Paired
variable (h : Paired G S A B) (w : ShiftLaw G S) (C : Carrier G)
include h w C

lemma graph (e : Regularized G S A) {u v : C.H}
    (hv : ∀ x : D, ⟪C.eval (B x),u⟫_ℂ = ⟪C.eval x,v⟫_ℂ) :
    (u,v) ∈ (C.op A).graph.topologicalClosure := by
  apply (C.op A).graph.isClosed_topologicalClosure.mem_of_tendsto
    ((w.recovery C u).prodMk_nhds (w.recovery C v))
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  obtain ⟨z,hz⟩ := h.smooth_graph w C e ht u
  have he : z = w.step C t 0 v := by
    apply C.words.total.eq_of_inner_right ℂ
    intro x
    have hp := ChargeLimit.Flow.formal_on_closure (h.adjoint w C) hz (C.vector x)
    rw [(h.swap w C).field w C,C.vector_val] at hp
    exact hp.symm.trans (h.dual w C ht hv x)
  exact he ▸ hz

theorem maximal (e : Regularized G S A) : (C.op A).closure = (C.op B).adjoint := by
  have hi := (ChargeLimit.closable C.total (h.adjoint w C)).1
  apply LinearPMap.eq_of_eq_graph
  rw [← (h.closable w C).graph_closure_eq_closure_graph]
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hi)
      (LinearPMap.adjoint_isClosed (T := C.op B) C.total)
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (T := C.op B) C.total]
  rintro ⟨x,y⟩ hp
  rw [Submodule.mem_adjoint_iff] at hp
  apply h.graph w C e
  intro z
  rw [← (h.swap w C).field w C z]
  exact sub_eq_zero.mp (hp _ _ ((C.op B).mem_graph (C.vector z)))

theorem closed_adjoint (e : Regularized G S A) :
    (C.op B).closure.adjoint = (C.op A).closure :=
  (adjoint_closure _ C.total ((h.swap w C).closable w C)).trans (h.maximal w C e).symm

omit h in
theorem selfadjoint (p : Paired G S A A) (e : Regularized G S A) :
    IsSelfAdjoint (C.op A).closure := p.closed_adjoint w C e

end Paired
end ChargeLimit.Heat
