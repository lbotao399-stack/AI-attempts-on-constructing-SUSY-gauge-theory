import ChargeLimit.FormLimit
import ChargeLimit.CoreDifferentiable

/-! Conservation of the full form norm follows from
heat alone, before using any same-chirality identities. -/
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
open Gaps
include V b

lemma heat_edge (ht : 0 < t) (x : X) (v : C.H) :
    b.shifts.step C t 0 (V.full.edge x v) = V.full.edge x (b.shifts.step C t 0 v) := by
  have he : b.shifts.step C t 0 = V.flow.act (tick t) := by
    rw [← V.matches_step b.shifts t ht,Flow.spatial,locate_zero,add_zero]
  have hm := V.full.product ht 0 x v
  rw [Flow.move_zero,zero_add,V.full.realizes.front ht,mul_apply_eq_comp] at hm
  rw [he]
  exact hm

lemma cost_motion (ht : 0 < t) (x : X) (v : C.H) :
    heatCost b.shifts C (V.full.edge x v) t = heatCost b.shifts C v t := by
  have he (u : C.H) : ‖V.full.edge x u‖ = ‖u‖ := (V.full.unitary x).norm_map u
  rw [heatCost,heatCost,he,V.heat_edge b ht,he]

include p
variable {f g : Bool → Fin 2 → C.H}

theorem form_invariant (h : Joint C q u f) (x : X) :
    ∃ g, Joint C q (V.full.edge x u) g := by
  apply (b.form_domain p _).mp
  obtain ⟨M,hm⟩ := (b.form_domain p _).mpr ⟨f,h⟩
  refine ⟨M,?_⟩
  exact (hm.and_eventually eventually_mem_nhdsWithin).mono fun t ht => by
    rw [V.cost_motion b ht.2]; exact ht.1

theorem form_norm (h : Joint C q u f) (x : X) (k : Joint C q (V.full.edge x u) g) :
    quadratic g = quadratic f := by
  apply tendsto_nhds_unique_of_eventuallyEq (b.slope p k) (b.slope p h)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [V.cost_motion b ht]

end Evolution
end ChargeLimit.Heat
