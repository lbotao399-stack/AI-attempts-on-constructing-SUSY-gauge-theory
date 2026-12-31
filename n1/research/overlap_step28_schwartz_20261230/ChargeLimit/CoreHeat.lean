import ChargeLimit.CoreCentral

/-! Positive heat regularizes a whole polynomial. If the
polynomial commutes with a momentum on smooth vectors, its
bounded regularization respects the maximal momentum graph. -/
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

theorem Linked.maps (h : Linked C A u v) (L M : C.H →L[ℂ] C.H)
    (he : ∀ x, Linked C T (L (C.eval x)) (M (C.eval (A x)))) : Linked C T (L u) (M v) := by
  obtain ⟨f,hf,hg⟩ := h.approximate
  apply (C.op T).graph.isClosed_topologicalClosure.mem_of_tendsto
    (((L.continuous.tendsto u).comp hf).prodMk_nhds ((M.continuous.tendsto v).comp hg))
  exact Eventually.of_forall fun n => he (f n)

namespace Gaps.Expression
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
variable (a : Expression q A B) (c : Expression q T U)
include b p a

theorem commute_words (he : Commute (a.act b p C) (c.act b p C)) (x : D) :
    C.eval (A (T x)) = C.eval (T (A x)) := by
  let y : C.smooth (q.lower 3) := ⟨C.eval x,(lower b.built 3).word_smooth b p C x⟩
  have eq : (a.act b p C * c.act b p C) y = (c.act b p C * a.act b p C) y :=
    DFunLike.congr_fun he.eq y
  have e (F J : Module.End ℂ D) (d : Expression q F J) :
      (d.act b p C y:C.H) = C.eval (F x) :=
    d.linked_unique b p (d.value b p y) (d.linked_word b p C x)
  have h1 := e _ _ (a.mul c)
  have h2 := e _ _ (c.mul a)
  rw [a.act_mul b p c,eq] at h1
  rw [c.act_mul b p a] at h2
  exact h1.symm.trans h2

theorem heated (C : Carrier G) (ht : 0 < t) :
    ∃ L : C.H →L[ℂ] C.H, (∀ x, L (C.eval x) = b.shifts.step C t 0 (C.eval (A x))) ∧
      ∀ u, Linked C A (b.shifts.step C t 0 u) (L u) := by
  obtain ⟨M,hm⟩ := a.regular b p t ht
  let K := b.shifts.step C t 0
  let R := K.toLinearMap.comp (C.eval.comp A)
  have hb (x : D) : ‖R x‖ ≤ M * ‖C.eval x‖ := by
    change ‖b.shifts.step C t 0 (C.eval (A x))‖ ≤ _
    rw [b.shifts.action C ht,C.length,C.length]
    exact hm x
  obtain ⟨L,hL⟩ := C.words.extend R hb
  refine ⟨L,hL,fun u => C.words.total.induction_on
    (p := fun z => Linked C A (K z) (L z)) u
    ((C.op A).graph.isClosed_topologicalClosure.preimage (K.continuous.prodMk L.continuous)) ?_⟩
  intro x
  rw [hL]
  exact (C.op A).graph.le_topologicalClosure ((a.paired b p).on_graph b.shifts C ht x)

omit a p in
lemma heat_value {L : C.H →L[ℂ] C.H}
    (hL : ∀ x, L (C.eval x) = b.shifts.step C t 0 (C.eval (A x))) (h : Linked C A u v) :
    L u = b.shifts.step C t 0 v := by
  obtain ⟨f,hf,hg⟩ := h.approximate
  exact tendsto_nhds_unique_of_eventuallyEq ((L.continuous.tendsto u).comp hf)
    (((b.shifts.step C t 0).continuous.tendsto v).comp hg) (Eventually.of_forall fun n => hL (f n))

theorem heat_maps {L : C.H →L[ℂ] C.H} (ht : 0 < t)
    (hL : ∀ x, L (C.eval x) = b.shifts.step C t 0 (C.eval (A x)))
    (he : Commute (a.act b p C) (c.act b p C)) (h : Linked C T u v) :
    Linked C T (L u) (L v) := by
  apply h.maps L L
  intro x
  rw [hL,hL,a.commute_words b p c he]
  exact (C.op T).graph.le_topologicalClosure ((c.paired b p).on_graph b.shifts C ht _)

end Gaps.Expression
end ChargeLimit.Heat
