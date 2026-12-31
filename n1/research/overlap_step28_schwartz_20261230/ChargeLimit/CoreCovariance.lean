import ChargeLimit.CoreHeat
import ChargeLimit.CoreIntertwine

/-! From the infinitesimal identity on a core to invariance of
the whole closed graph. Time translations need no homogeneous
bracket. General translations use only one chirality. -/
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
namespace Evolution
variable (V : Evolution C S) (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
variable {μ : Fin 4}
include V b p

open Gaps

theorem axis_graph (a : Expression q A B)
    (he : Commute (a.act b p C) (b.P p C μ)) (r : ℝ) (h : Linked C A u v) :
    Linked C A (V.orbit μ u r) (V.orbit μ v r) := by
  let R := V.full.rep.op (r • basis μ)
  apply (C.op A).graph.isClosed_topologicalClosure.mem_of_tendsto
    ((b.shifts.recovery C (V.orbit μ u r)).prodMk_nhds
      ((R.continuous.tendsto v).comp (b.shifts.recovery C v)))
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  obtain ⟨L,hL,hg⟩ := a.heated b p C ht
  have hm := V.bounded_axis b p μ L (fun _ _ =>
    a.heat_maps b p (Expression.lower b.built μ) ht hL he) r u
  have hz := hg (V.orbit μ u r)
  rw [hm,Expression.heat_value b hL h] at hz
  exact hz

theorem time_graph (a : Expression q A B) (r : ℝ) (h : Linked C A u v) :
    Linked C A (V.orbit 3 u r) (V.orbit 3 v r) :=
  V.axis_graph b p a (a.commute_time b p C) r h

theorem translation_graph (k : NoChiralFlux G q) (a : Expression q A B)
    (x : X) (h : Linked C A u v) : Linked C A (V.full.edge x u) (V.full.edge x v) := by
  suffices ∀ u v, Linked C A u v → Linked C A (V.full.edge x u) (V.full.edge x v) from this u v h
  refine all_axes (pred := fun y => ∀ u v, Linked C A u v →
    Linked C A (V.full.edge y u) (V.full.edge y v)) ?_ ?_ ?_ x
  · simpa only [V.full.zero] using (fun (u v : C.H) (g : Linked C A u v) => g)
  · intro x y hx hy u v hv
    rw [V.full.add,V.full.add]
    exact hx _ _ (hy _ _ hv)
  · exact fun μ r _ _ => V.axis_graph b p a (b.polynomial_central p C k a μ) r

theorem translation_iff (k : NoChiralFlux G q) (a : Expression q A B) (x : X) :
    Linked C A (V.full.edge x u) (V.full.edge x v) ↔ Linked C A u v := by
  refine ⟨fun h => ?_,V.translation_graph b p k a x⟩
  simpa only [← V.full.add,neg_add_cancel,V.full.zero] using V.translation_graph b p k a (-x) h

theorem covariant (k : NoChiralFlux G q) (a : Expression q A B) (x : X)
    (u v : C.smooth (q.lower 3)) (hv : V.full.edge x u = v) :
    V.full.edge x (a.act b p C u) = a.act b p C v := by
  have hm := V.translation_graph b p k a x (a.value b p u)
  rw [hv] at hm
  exact a.linked_unique b p hm (a.value b p v)

end Evolution
end ChargeLimit.Heat
