import ChargeLimit.OperatorDomain

/-! Regularization by positive heat maps the whole Hilbert
space into the domain of the graph closure. Only one member
of the pair needs a norm estimate at this stage. -/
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

theorem on_graph (ht : 0 < t) (x : D) :
    (w.step C t 0 (C.eval x),w.step C t 0 (C.eval (A x))) ∈ (C.op A).graph := by
  rw [w.action C ht,w.action C ht,← h.commutes w C ht,← h.field w C]
  exact (C.op A).mem_graph (C.vector (S t 0 x))

theorem smooth_graph (e : Regularized G S A) (ht : 0 < t) (v : C.H) :
    ∃ u, (w.step C t 0 v,u) ∈ (C.op A).graph.topologicalClosure := by
  obtain ⟨M,hm⟩ := e t ht
  let R := (w.step C t 0).toLinearMap.comp (C.eval.comp A)
  have hb (x : D) : ‖R x‖ ≤ M * ‖C.eval x‖ := by
    change ‖w.step C t 0 (C.eval (A x))‖ ≤ _
    rw [w.action C ht,C.length,C.length]
    exact hm x
  obtain ⟨L,hL⟩ := C.words.extend R hb
  refine ⟨L v,C.words.total.induction_on
    (p := fun z => (w.step C t 0 z,L z) ∈ (C.op A).graph.topologicalClosure) v
    ((C.op A).graph.isClosed_topologicalClosure.preimage
      ((w.step C t 0).continuous.prodMk L.continuous)) ?_⟩
  intro x
  rw [hL]
  exact (C.op A).graph.le_topologicalClosure (h.on_graph w C ht x)

omit h in
lemma reflected (ht : 0 < t) (x : D) (v : C.H) :
    ⟪C.eval x,w.step C t 0 v⟫_ℂ = ⟪C.eval (S t 0 x),v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    w.adjoint C ht,neg_zero,w.action C ht]

theorem dual (ht : 0 < t) {u v : C.H}
    (hv : ∀ x : D, ⟪C.eval (B x),u⟫_ℂ = ⟪C.eval x,v⟫_ℂ) (x : D) :
    ⟪C.eval (B x),w.step C t 0 u⟫_ℂ = ⟪C.eval x,w.step C t 0 v⟫_ℂ := by
  rw [reflected w C ht,reflected w C ht,← (h.swap w C).commutes w C ht]
  exact hv _

end Paired
end ChargeLimit.Heat
